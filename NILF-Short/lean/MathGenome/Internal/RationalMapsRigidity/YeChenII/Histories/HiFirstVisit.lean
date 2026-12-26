import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiIntermediate
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.Levels
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiFirstVisit
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.TrEntry
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiTestChoices
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.Samehistory
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiTwoDefs
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.SphereMetric
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.TrEntry
open Filter Set
open scoped ENNReal Topology
open D12Complex (SphereCoordinate sphereCoordinate)

namespace YeChenII

open HiFirstVisitSpec LimitSpec HiTwoDefsSpec HiTestsSpec HistorySpec
open HiLevelSequenceSpec HiTargetDefsSpec
open private sphericalDist_comm from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.SphereMetric
open private sphericalSpace sphericalSpace_dist from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Normal
open private active_finite max_radius_tendsto ofReal_lt_critical_distance test_size_pos
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiTestChoices

private theorem chart_coordinate_distance (k : SphereCoordinate) (phase : DiskSpec.UnitPhase)
    {c : S} (hc : c ∈ (sphereCoordinate k).source) {r : ℝ} (hr : 0 < r) (z : ℂ) :
    criticalCoordinateDistance c (A k phase c r z) = ENNReal.ofReal (r * ‖z‖) := by
  change HiTwoDefsSpec.criticalCoordinateDistance c (A k phase c r z) = _
  rw [HiTwoDefsSpec.criticalCoordinateDistance, sphericalDist_comm,
    physicalChart_dist k phase c hc r hr z, ite_eq_right (Real.arctan_lt_pi_div_two _).ne,
    Real.tan_arctan]

private theorem chart_coordinate_of_le (k : SphereCoordinate) (phase : DiskSpec.UnitPhase)
    {c y : S} (hc : c ∈ (sphereCoordinate k).source) {r T : ℝ} (hr : 0 < r)
    (hT : 0 ≤ T) (hy : criticalCoordinateDistance c y ≤ ENNReal.ofReal (r * T)) :
    ∃ z : ℂ, A k phase c r z = y ∧ ‖z‖ ≤ T := by
  have hne : sphericalDist y c ≠ Real.pi / 2 := by
    intro he
    change HiTwoDefsSpec.criticalCoordinateDistance c y ≤ _ at hy
    rw [HiTwoDefsSpec.criticalCoordinateDistance, ite_eq_left he] at hy
    exact ENNReal.ofReal_ne_top (top_le_iff.mp hy)
  have hlt : sphericalDist c y < Real.pi / 2 := by
    change DiskSpec.sphericalDist c y < Real.pi / 2
    rw [sphericalDist_comm]
    exact lt_of_le_of_ne (Real.arcsin_le_pi_div_two _) hne
  have hnonneg : 0 ≤ sphericalDist c y :=
    Real.arcsin_nonneg.mpr (D12Complex.Chordal.chordal_nonneg _ _)
  obtain ⟨t, hdt, ht⟩ := exists_between hlt
  have hmem : y ∈ DiskSpec.sphericalDisk c t := hdt
  rw [← physicalChart_disk k phase c hc r hr t (hnonneg.trans hdt.le) ht] at hmem
  obtain ⟨z, _, hz⟩ := hmem
  refine ⟨z, hz, (mul_le_mul_iff_of_pos_left hr).mp ?_⟩
  rw [← hz, chart_coordinate_distance k phase hc hr] at hy
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hr.le hT)).mp hy

private theorem coordinate_clearance (B : ℝ) (hB : 0 < B) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (s : ℝ), 0 ≤ s → s ≤ B → ∀ c y : S,
      ENNReal.ofReal s < criticalCoordinateDistance c y → κ * s ≤ sphericalDist y c := by
  let t : ℝ := Real.pi / 4
  have ht : 0 < t := by positivity
  have ht' : t < Real.pi / 2 := by dsimp [t]; linarith [Real.pi_pos]
  have hcos : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], ht'⟩
  refine ⟨min (Real.cos t) (t / B), lt_min hcos (div_pos ht hB), ?_⟩
  intro s hs hsB c y hy
  by_cases h : t ≤ sphericalDist y c
  · calc
      min (Real.cos t) (t / B) * s ≤ (t / B) * s :=
        mul_le_mul_of_nonneg_right (min_le_right ..) hs
      _ ≤ (t / B) * B := mul_le_mul_of_nonneg_left hsB (div_nonneg ht.le hB.le)
      _ = t := div_mul_cancel₀ _ hB.ne'
      _ ≤ sphericalDist y c := h
  let d := sphericalDist y c
  have hdt : d < t := lt_of_not_ge h
  have hd : 0 ≤ d := Real.arcsin_nonneg.mpr (D12Complex.Chordal.chordal_nonneg _ _)
  have hdh : d < Real.pi / 2 := hdt.trans ht'
  have hcd : Real.cos t ≤ Real.cos d :=
    Real.cos_le_cos_of_nonneg_of_le_pi hd (ht'.le.trans (by linarith [Real.pi_pos])) hdt.le
  have hdc : 0 < Real.cos d := hcos.trans_le hcd
  change ENNReal.ofReal s < HiTwoDefsSpec.criticalCoordinateDistance c y at hy
  rw [HiTwoDefsSpec.criticalCoordinateDistance, ite_eq_right hdh.ne] at hy
  have hst : s < Real.tan d := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hs).mp hy
  rw [Real.tan_eq_sin_div_cos, lt_div_iff₀ hdc] at hst
  calc
    min (Real.cos t) (t / B) * s ≤ Real.cos t * s :=
      mul_le_mul_of_nonneg_right (min_le_left ..) hs
    _ ≤ Real.cos d * s := mul_le_mul_of_nonneg_right hcd hs
    _ ≤ Real.sin d := by linarith
    _ ≤ d := by rcases hd.eq_or_lt with hzero | hp
                · simp [← hzero]
                · exact (Real.sin_lt hp).le

private theorem bounded_coordinate_limit (u : FreeUltrafilter) (T : ℝ) {z : ℕ → ℂ}
    (hz : ∀ᶠ n in freeFilter u, ‖z n‖ ≤ T) :
    ∃ ζ : ℂ, ‖ζ‖ ≤ T ∧ Tendsto z (freeFilter u) (𝓝 ζ) := by
  have hm : Metric.closedBall (0 : ℂ) T ∈ u.val.map z := by
    change ∀ᶠ n in freeFilter u, z n ∈ Metric.closedBall (0 : ℂ) T
    simpa only [Metric.mem_closedBall, dist_zero_right] using hz
  obtain ⟨ζ, hζ, hlim⟩ := (isCompact_closedBall (0 : ℂ) T).ultrafilter_le_nhds' (u.val.map z) hm
  exact ⟨ζ, by simpa only [Metric.mem_closedBall, dist_zero_right] using hζ, hlim⟩


open private levelRadius_pos_and_bounded from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.Levels

section
open DiskSpec RatdefsSpec DynSpec DegreeDefsSpec CoefficientSpec FieldsSpec MarkSpec
open HiActiveDefsSpec HiIntermediateSpec TrDefWitnessSpec

set_option maxHeartbeats 1000000 in
private theorem entryAtLevel
    (entry : TrEntrySpec.historyEntryWitness_type)
    {d : ℕ} (hd : 2 ≤ d) {f : Rat d} {x : S} {H : Fin 2 → Set S}
    (u : FreeUltrafilter) {b : ℕ → ℕ} {μ : SphereCoefficient univ}
    {σ aStar R : ℝ} {kStar : SphereCoordinate} {aμ : ℂ}
    (setup : IsFirstEntrySetup f x H b σ aStar R)
    (hμ : NormalizedJuliaField hd f μ) (hx : x ∈ juliaSet f)
    (havoid : ∀ j, ratIterate f j x ∉ criticalSet univ f.val)
    (hLeb : coefficientLebesgueValue kStar μ x aμ) (haμ : ‖aμ‖ = 1)
    (lam : ℝ) (t : S → ℝ) (D : ℕ → ℕ)
    {p : S} (hpP : p ∈ activeCriticalSet f x)
    (k : SphereCoordinate) (v : UnitPhase) (hkp : p ∈ (sphereCoordinate k).source)
    {δ β : ℝ} (hδ : 0 < δ) (hβ : 0 < β) (hβα : β < min aStar (lam * t p))
    (h J : ℕ → ℕ) (hh : ∀ n, h n ≤ firstEntryCutoff f x H u b n (D n) lam t p)
    (hJ : ∀ n, 1 ≤ J n)
    (he : ∀ᶠ n in freeFilter u,
      HiTwoDefsSpec.criticalCoordinateDistance p (RatdefsSpec.ratIterate f (J n) x) ≤
        ENNReal.ofReal (β * HiTwoDefsSpec.maxLevelRadius f H (b n + h n) p) ∧
      ∀ j < J n, ∀ c ∈ activeCriticalSet f x,
        ENNReal.ofReal (δ * intermediateUnits f x H u b n (D n) lam t R p (h n) c) <
          HiTwoDefsSpec.criticalCoordinateDistance c (RatdefsSpec.ratIterate f j x)) :
    ∃ B : ℝ, 8 ≤ B ∧ ∀ᶠ n in freeFilter u, ∃ I,
      StrongWitness f x p (HiTwoDefsSpec.maxLevelRadius f H (b n + h n) p)
        (intermediateUnits f x H u b n (D n) lam t R p (h n)) B (J n) I := by
  classical
  have tests (n : ℕ) (c : S) (hc : c ∈ criticalSet univ f.val) := firstEntryUnitTests f x H u b σ aStar R n (D n) lam t setup c hc
  obtain ⟨hH, hb, hsep, _, hR, hupper, C, hC, hsafe⟩ := setup
  let α := min aStar (lam * t p)
  have hα : 0 < α := hβ.trans hβα
  have hαstar : α ≤ aStar := min_le_left ..
  have hαlam : α ≤ lam * t p := min_le_right ..
  have hpc := hpP.2
  obtain ⟨_, _, hJulia, ε, hε, hsepOrbit, _⟩ := orbitAvoid hd f x hx
    (disjoint_left.2 (by rintro _ ⟨j, rfl⟩ hj; exact havoid j hj))
  have hpJ : p ∈ juliaSet f := hJulia hpP.1
  obtain ⟨rpos, ranti, _, _⟩ := maxLevelRadius_properties f x H hH
  obtain ⟨thick, _, decay, _⟩ := samehistory_uniform f x H hH
  let M := fun n => firstEntryCutoff f x H u b n (D n) lam t p
  let cut := fun n => firstEntryCutoff f x H u b n (D n) lam t
  let s := fun n => HiTestsSpec.firstEntryUnit f x H u b n (D n) lam t R
  let r := fun n h => HiTwoDefsSpec.maxLevelRadius f H (b n + h) p
  let units := fun n h => intermediateUnits f x H u b n (D n) lam t R p h
  have hr (n h : ℕ) : 0 < r n h := rpos p _
  have hrR (n h : ℕ) : r n h ≤ R := max_le (hupper 0 _ _) (hupper 1 _ _)
  have hrmono (n : ℕ) : Antitone (r n) := fun _ _ h => ranti p (Nat.add_le_add_left h _)
  have hsp (n : ℕ) : s n p = r n (M n) := by
    dsimp [s, r, M]
    unfold HiTestsSpec.firstEntryUnit
    rw [ite_eq_left (show p ∈ HiActiveDefsSpec.activeCriticalSet f x from hpP)]
  have hUnits (n h : ℕ) (c : S) (hc : c ∈ criticalSet univ f.val) :
      0 < units n h c ∧ units n h c ≤ R := by
    by_cases heq : c = p
    · subst c
      simpa [units, intermediateUnits, r] using And.intro (hr n h) (hrR n h)
    · have hu := (tests n c hc).1
      simpa only [units, intermediateUnits, ite_eq_right heq] using And.intro hu.1 hu.2.1
  have hleUnits (n h : ℕ) (hh : h ≤ M n) (c : S) : s n c ≤ units n h c := by
    by_cases he : c = p
    · subst c
      simpa [units, intermediateUnits, hsp, r] using hrmono n hh
    · simp [units, intermediateUnits, he, s]
  have hbase : Tendsto b (freeFilter u) atTop := hb.mono_left u.property
  let j := fun n => b n + h n
  choose i hi using fun n => hsep.2 p (j n)
  let hist : ℕ → LevelHistory f := fun n =>
    { seed := H (i n)
      admissible := (hH.2 (i n)).1
      base := j n
      length := J n
      length_pos := hJ n
      source := x
      source_mem_julia := hx
      source_mem_level := by
        change RatdefsSpec.ratIterate f (j n + J n) x ∉ H (i n)
        exact fun hm => disjoint_left.mp ((hH.2 (i n)).2 x (mem_insert _ _) )
          hm (mem_range_self _) }
  let data : LevelHistorySequence f u :=
    { history := hist
      base_tendsto := tendsto_atTop.2 fun N =>
        (tendsto_atTop.1 hbase N).mono fun n hn => hn.trans (Nat.le_add_right _ _)
      uniform_thickness := by
        have hs : (range fun v : ℕ × ℕ => levelDomain f (H (i v.1)) v.2) ⊆
            range fun v : Fin 2 × ℕ => twoLevelDomain f H v.1 v.2 := by
          rintro U ⟨v, rfl⟩
          exact ⟨(i v.1, v.2), rfl⟩
        obtain ⟨⟨τ, hτ, htτ⟩, l, w, hl, hw, hcomp⟩ := thick
        exact ⟨⟨τ, hτ, fun U hU => htτ U (hs hU)⟩, l, w, hl, hw,
          fun U hU => hcomp U (hs hU)⟩
      uniform_decay := fun ε hε => by
        obtain ⟨N, hN⟩ := decay ε hε
        exact ⟨N, fun n j hj => hN (i n) j hj⟩ }
  let m : ℕ → HistoryCutoffs f := fun n c => (cut n c.val : ℕ∞)
  let us : ℕ → HistoryUnits f := fun n c => ⟨units n (h n) c.val,
    (hUnits n (h n) c.val c.property).1⟩
  have late : HasTransferCutoffs data m us := by
    refine ⟨R, hR, Eventually.of_forall fun n => ⟨fun c => (hUnits n (h n) c.val c.property).2, ?_⟩⟩
    intro c l hl
    have he : l = cut n c.val := (WithTop.coe_injective hl).symm
    subst l
    have hbnd := (tests n c.val c.property).1.2.2 (i n)
    exact ((levelRadius_decay f (H (i n)) (hH.2 (i n)).1).1 c.val
      (show b n + cut n c.val ≤ j n + cut n c.val by dsimp [j]; omega)).trans
        (hbnd.trans (hleUnits n _ (hh n) _))
  have target : HasTransferTarget data k v p (fun n => r n (h n)) α := by
    have hCp : 0 < C := by linarith
    refine ⟨1 / C, C, Eventually.of_forall fun n => ?_⟩
    have hs := hsafe k v p hkp (i n) (j n) (hi n)
    have hs' (y : S) (hy : y ∈ A k v p (r n (h n)) ''
        Metric.closedBall 0 (4 * α)) := by
      apply hs y
      obtain ⟨w, hw, rfl⟩ := hy
      exact ⟨w, Metric.closedBall_subset_closedBall (by linarith) hw, rfl⟩
    have hpDisk : p ∈ A k v p (r n (h n)) '' Metric.closedBall 0 (4 * α) := by
      refine ⟨0, Metric.mem_closedBall_self (by positivity), ?_⟩
      simpa only [DiskSpec.A, mul_zero] using rotationAt_center k v p hkp
    obtain ⟨_, hl, hu, _⟩ := hs' p hpDisk
    have cmp (y : S) (hy : y ∈ A k v p (r n (h n)) ''
        Metric.closedBall 0 (4 * α)) := hs' y hy
    refine ⟨hpc, hpJ, hkp, hr n _, hα, by positivity, hCp, ?_, hu, ?_, ?_⟩
    · change (1 / C) * r n (h n) ≤ HiTwoDefsSpec.twoLevelRadius f H (i n) (j n) p
      simpa only [one_div, div_eq_inv_mul, mul_one] using hl
    · exact fun y hy => (cmp y hy).1
    · intro y hy
      obtain ⟨_, hl', hu', _⟩ := cmp y hy
      refine ⟨?_, hu'⟩
      change (1 / C) * r n (h n) ≤ HiTwoDefsSpec.twoLevelRadius f H (i n) (j n) y
      simpa only [one_div, div_eq_inv_mul, mul_one] using hl'
  have early : HasEarlyCriticalDiskExclusion u m (fun n => A k v p (r n (h n))) α := by
    refine Eventually.of_forall fun n c l hl hlt => ?_
    have hc := (firstEntry_avoidance f x H u b n (D n) lam t
      c.val c.property l hl (WithTop.coe_lt_coe.mp hlt) p hpP)
    rintro ⟨w, hw, he⟩
    rw [← he] at hc
    have hchart : HiTwoDefsSpec.criticalCoordinateDistance p
        (A k v p (r n (h n)) w) = _ :=
      chart_coordinate_distance k v hkp (hr n _) w
    dsimp only at hc
    rw [hchart] at hc
    have hw' : ‖w‖ < α := by simpa [DiskSpec.disk] using hw
    apply hc.not_ge
    apply ENNReal.ofReal_le_ofReal
    calc
      r n (h n) * ‖w‖ ≤ r n (h n) * α :=
        mul_le_mul_of_nonneg_left hw'.le (hr n _).le
      _ ≤ r n 0 * α := mul_le_mul_of_nonneg_right (hrmono n (Nat.zero_le _)) hα.le
      _ ≤ lam * t p * HiTwoDefsSpec.maxLevelRadius f H (b n) p := by
        simpa [r, mul_comm] using mul_le_mul_of_nonneg_left hαlam (hr n 0).le
  have lands : ∀ᶠ n in freeFilter u, ∃ w : ℂ,
      A k v p (r n (h n)) w = (data.history n).mark 0 ∧ ‖w‖ ≤ β := by
    filter_upwards [he] with n hn
    have hland := hn.1
    rw [mul_comm β] at hland
    exact chart_coordinate_of_le k v hkp (hr n _) hβ.le hland
  let w : ℕ → ℂ := fun n => if h : ∃ w : ℂ,
      A k v p (r n (h n)) w = (data.history n).mark 0 ∧ ‖w‖ ≤ β
    then Classical.choose h else 0
  have hw : ∀ᶠ n in freeFilter u,
      A k v p (r n (h n)) (w n) = (data.history n).mark 0 ∧ ‖w n‖ ≤ β :=
    lands.mono fun n hn => by simpa only [w, dite_eq_left hn] using Classical.choose_spec hn
  obtain ⟨ζ, hζ, hwlim⟩ := bounded_coordinate_limit u β (hw.mono fun _ hn => hn.2)
  have hζdisk : ζ ∈ disk 0 α := by
    simpa only [DiskSpec.disk, Metric.mem_ball, dist_zero_right] using hζ.trans_lt hβα
  have source : ScaleIsBigO (freeFilter u)
      (fun n => DiskSpec.sphericalDist (data.history n).source x)
      (fun n => (data.history n).radius (Fin.last (data.history n).length)) := by
    constructor
    · refine Eventually.of_forall fun n => ?_
      have hpRadius := (levelRadius_pos_and_bounded f (H (i n)) (hH.2 (i n)).1).1
        _ _ (hist n).source_mem_level
      change 0 < CoverdefsSpec.coveringRadius
        (historyLevel f (H (i n)) (j n) (J n))
        (RatdefsSpec.ratIterate f (J n - J n) x)
      rw [Nat.sub_self]
      exact hpRadius
    · have he : DiskSpec.sphericalDist x x = 0 := by
        let : MetricSpace S := sphericalSpace
        change sphericalDist x x = 0
        rw [← sphericalSpace_dist, dist_self]
      simpa [data, hist, he] using
        (Asymptotics.isBigO_zero (l := freeFilter u)
          (g := fun n => (data.history n).radius (Fin.last (data.history n).length))
          (E' := ℝ))
  obtain ⟨κ, hκ, hclear⟩ := coordinate_clearance (δ * R) (mul_pos hδ hR)
  let γ := min (κ * δ) (ε / R)
  have hγ : 0 < γ := lt_min (mul_pos hκ hδ) (div_pos hε hR)
  have earlier : ∀ᶠ n in freeFilter u, ∀ l : Fin ((data.history n).length + 1),
      1 ≤ l.val → ∀ c : HistoryCriticalPoint f,
        γ * (us n c).val ≤ DiskSpec.sphericalDist ((data.history n).mark l) c.val := by
    filter_upwards [he] with n hn i hi c
    let j := J n - i.val
    have hj : j < J n := Nat.sub_lt (hJ n) hi
    obtain ⟨hs, hu⟩ := hUnits n (h n) c.val c.property
    change γ * units n (h n) c.val ≤ DiskSpec.sphericalDist (RatdefsSpec.ratIterate f j x) c.val
    by_cases hc : c.val ∈ HiActiveDefsSpec.activeCriticalSet f x
    · calc
        _ ≤ (κ * δ) * units n (h n) c.val :=
          mul_le_mul_of_nonneg_right (min_le_left ..) hs.le
        _ ≤ _ := by
          rw [mul_assoc]
          exact hclear _ (mul_nonneg hδ.le hs.le)
            (mul_le_mul_of_nonneg_left hu hδ.le) _ _ (hn.2 j hj c.val hc)
    · calc
        _ ≤ (ε / R) * R := mul_le_mul (min_le_right _ _) hu hs.le (by positivity)
        _ = ε := div_mul_cancel₀ _ hR.ne'
        _ ≤ _ := hsepOrbit j c.val ⟨c.property, hc⟩
  obtain ⟨_, _, B, hB, hW⟩ := entry hd data μ kStar k v x p aμ
    (fun n => r n (h n)) α m us w ζ hμ hLeb haμ late target early
    (hw.mono fun _ hn => hn.1) hwlim hζdisk source γ hγ earlier
  refine ⟨B, hB, hW.mono ?_⟩
  rintro n ⟨I, hI⟩
  refine ⟨I, hI.1, ?_, ?_⟩
  · intro c hc
    exact (hUnits n (h n) c hc).1
  · intro l hl c hc
    simpa only [dite_eq_left hc] using hI.2.2 l hl c hc

end

section
open DiskSpec RatdefsSpec DynSpec DegreeDefsSpec CoefficientSpec FieldsSpec MarkSpec
open HiActiveDefsSpec

open private active_subset_julia from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiTestChoices

private theorem clearAtZero {d : ℕ} (hd : 2 ≤ d) {f : Rat d} {x : S} {H : Fin 2 → Set S}
    (u : FreeUltrafilter) {b : ℕ → ℕ} (hH : IsTwoLevelSystem f x H)
    (hb : Tendsto b atTop atTop) (hx : x ∈ juliaSet f)
    (havoid : ∀ j, ratIterate f j x ∉ criticalSet univ f.val)
    {p : S} (hp : p ∈ activeCriticalSet f x) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in freeFilter u, ∀ h : ℕ,
      ENNReal.ofReal (δ * maxLevelRadius f H (b n + h) p) <
        criticalCoordinateDistance p (ratIterate f 0 x) := by
  have hne : ratIterate f 0 x ≠ p := by
    intro he
    apply havoid 0
    rw [he]
    exact hp.2
  have hdpos : 0 < sphericalDist (ratIterate f 0 x) p := by
    let : MetricSpace S := sphericalSpace
    rw [← sphericalSpace_dist]
    exact dist_pos.mpr hne
  have hs : Tendsto (fun n => δ * maxLevelRadius f H (b n) p) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (max_radius_tendsto hH (active_subset_julia hd f x hx havoid hp) hb).const_mul δ
  have hanti := (maxLevelRadius_properties f x H hH).2.1
  filter_upwards [((tendsto_order.mp hs).2 _ hdpos).filter_mono u.property] with n hn h
  exact ofReal_lt_critical_distance hne
    ((mul_le_mul_of_nonneg_left (hanti p (Nat.le_add_right (b n) h)) hδ.le).trans_lt hn)

set_option maxHeartbeats 1200000 in
private theorem landingAtActive (entry : TrEntrySpec.historyEntryWitness_type)
    {d : ℕ} (hd : 2 ≤ d) (f : Rat d) (x : S) (H : Fin 2 → Set S)
    (u : FreeUltrafilter) (b : ℕ → ℕ) (μ : SphereCoefficient univ)
    (k : S → SphereCoordinate) (phase : S → UnitPhase) (σ aStar R a δ lam : ℝ)
    (t : S → ℝ) (D : ℕ → ℕ) (hsetup : IsFirstEntrySetup f x H b σ aStar R)
    (hx : x ∈ juliaSet f) (havoid : ∀ j, ratIterate f j x ∉ criticalSet univ f.val)
    (ht : IsFirstEntryTestSizes f x H u b μ k phase aStar t)
    (hret : aStar / 2 < lam)
    (hslack : IsFirstEntrySlack f x aStar a δ t)
    (hD : ∀ n, IsFirstEntryDepth f x H u b a n (D n))
    {kStar : SphereCoordinate} {vStar : ℂ} (hμ : NormalizedJuliaField hd f μ)
    (hleb : coefficientLebesgueValue kStar μ x vStar) (hv : ‖vStar‖ = 1) :
    ∃ (p q : S) (L : ℕ → ℕ) (z : ℕ → ℂ) (ϖ : ℂ) (γ : ℝ),
      p ∈ firstEntryGood f x H u b ∧ q ∈ activeCriticalSet f x ∧
      Tendsto z (freeFilter u) (𝓝 ϖ) ∧ ‖ϖ‖ ≤ lam * t q ∧ 0 < γ ∧
      ∀ᶠ n in freeFilter u,
        let M := firstEntryCutoff f x H u b n (D n) lam t p
        1 ≤ L n ∧ (L n : WithTop ℕ) < badFirstVisit f x H u b a n ∧
        criticalCoordinateDistance p (ratIterate f (L n) x) ≤
          ENNReal.ofReal (δ * firstEntryUnit f x H u b n (D n) lam t R p) ∧
        (∀ j < L n, ∀ c ∈ firstEntryGood f x H u b,
          ENNReal.ofReal (δ * firstEntryUnit f x H u b n (D n) lam t R c) <
            criticalCoordinateDistance c (ratIterate f j x)) ∧
        1 ≤ M ∧ M < D n ∧ firstEntryHit f x H (b n) lam t p = (M : WithTop ℕ) ∧
        A (k q) (phase q) q (maxLevelRadius f H (b n) q) (z n) = ratIterate f M p ∧
        ‖z n‖ ≤ lam * t q ∧
        ∀ j, 1 ≤ j → j < M → ∀ c ∈ activeCriticalSet f x,
          γ * maxLevelRadius f H (b n) c ≤ sphericalDist (ratIterate f j p) c := by
  classical
  let : NeBot (freeFilter u) := inferInstanceAs (NeBot u.val.toFilter)
  let good := firstEntryGood f x H u b
  let active := activeCriticalSet f x
  let r (n : ℕ) (c : S) := maxLevelRadius f H (b n) c
  let m (n : ℕ) (c : S) := firstEntryCutoff f x H u b n (D n) lam t c
  let s (n : ℕ) (c : S) := firstEntryUnit f x H u b n (D n) lam t R c
  let Q (n : ℕ) := (HiTestsSpec.badFirstVisit f x H u b a n).untopD 0
  let goodHit (n j : ℕ) (c : S) :=
    criticalCoordinateDistance c (ratIterate f j x) ≤ ENNReal.ofReal (δ * s n c)
  have hH := hsetup.1
  have hb := hsetup.2.1
  have haStar := hsetup.2.2.2.1
  have hR := hsetup.2.2.2.2.1
  have hRbound := hsetup.2.2.2.2.2.1
  have hδ := hslack.2.2.1
  have hδ1 := hslack.2.2.2.1
  have hlam : 0 < lam := (half_pos haStar).trans hret
  have hfactive : active.Finite := active_finite hd f x
  have hfgood : good.Finite := hfactive.subset fun _ hc => hc.1
  obtain ⟨hrpos, _, _, _⟩ := maxLevelRadius_properties f x H hH
  have hbound (n : ℕ) (c : S) : r n c ≤ R :=
    max_le (hRbound 0 _ _) (hRbound 1 _ _)
  have hunits (n : ℕ) (c : S) (hc : c ∈ criticalSet univ f.val) :
      (0 < s n c ∧ s n c ≤ R ∧ ∀ i, twoLevelRadius f H i (b n + m n c) c ≤ s n c) ∧
      ∀ j : ℕ, 1 ≤ j → j < m n c → ∀ q ∈ active,
        ENNReal.ofReal (lam * t q * r n q) < criticalCoordinateDistance q (ratIterate f j c) :=
    firstEntryUnitTests f x H u b σ aStar R n (D n) lam t hsetup c hc
  have hgoodUnit (n : ℕ) {c : S} (hc : c ∈ good) :
      s n c = maxLevelRadius f H (b n + m n c) c := by
    change HiTestsSpec.firstEntryUnit f x H u b n (D n) lam t R c = _
    rw [HiTestsSpec.firstEntryUnit, ite_eq_left hc.1]
    rfl
  have hQ (n : ℕ) : HiTestsSpec.badFirstVisit f x H u b a n = (Q n : WithTop ℕ) := by
    obtain ⟨j, hj⟩ := WithTop.ne_top_iff_exists.mp (hD n).2.1
    change HiTestsSpec.badFirstVisit f x H u b a n =
      ((HiTestsSpec.badFirstVisit f x H u b a n).untopD 0 : ℕ)
    rw [← hj]
    rfl

  let bad := firstEntryBad f x H u b
  have ha := hslack.1
  have ha' := hslack.2.1
  have hδa := hslack.2.2.2.2.1
  have hfbad : bad.Finite := hfactive.subset sdiff_subset
  have hbadUnit (n : ℕ) {c : S} (hc : c ∈ bad) : s n c = r n c := by
    change HiTestsSpec.firstEntryUnit f x H u b n (D n) lam t R c = _
    rw [HiTestsSpec.firstEntryUnit, ite_eq_left hc.1, HiTestsSpec.firstEntryCutoff, ite_eq_right hc.2,
      Nat.add_zero]
    rfl
  have hQfirst (n : ℕ) :=
    (firstVisitTime_eq_coe (fun j => ∃ q ∈ bad,
      criticalCoordinateDistance q (ratIterate f j x) ≤ ENNReal.ofReal (a * r n q))
      (Q n)).mp (hQ n)
  -- If no good label is visited before the first bad one, transfer at the bad landing.
  have hegood : ∀ᶠ n in freeFilter u, ∃ j < Q n, ∃ p ∈ good, goodHit n j p := by
    by_contra h
    have hnone : ∀ᶠ n in freeFilter u, ¬ ∃ j < Q n, ∃ p ∈ good, goodHit n j p :=
      Ultrafilter.eventually_not.mpr h
    obtain ⟨q, hq, hvisit⟩ := (Ultrafilter.eventually_exists_mem_iff (f := u.val) hfbad).mp
      (Eventually.of_forall fun n => (hQfirst n).1)
    let J := fun n => max 1 (Q n)
    have haα : a < min aStar (lam * t q) := by
      rw [ht.2.2 q hq, mul_one]
      exact lt_min (by linarith) (by linarith [hret])
    obtain ⟨B, _, hW⟩ := entryAtLevel entry hd u hsetup hμ hx havoid hleb hv
      lam t D hq.1 (k q) (phase q) (ht.1 q hq.1) hδ ha haα
      (fun _ => 0) J (fun _ => Nat.zero_le _) (fun _ => le_max_left ..) (by
        filter_upwards [hvisit, hnone, clearAtZero hd u hH hb hx havoid hq.1 ha] with n hn hno hz
        have hpos : 1 ≤ Q n := by
          apply Nat.one_le_iff_ne_zero.mpr
          intro he
          rw [he] at hn
          exact (hz 0).not_ge hn
        have hJ : J n = Q n := max_eq_right hpos
        rw [hJ]
        refine ⟨hn, ?_⟩
        intro j hj c hc
        have he : HiIntermediateSpec.intermediateUnits f x H u b n (D n) lam t R q 0 c =
            s n c := by
          by_cases h : c = q
          · subst c
            rw [hbadUnit n hq]
            rw [HiIntermediateSpec.intermediateUnits, ite_eq_left (show q = q from rfl), Nat.add_zero]; rfl
          · simp [HiIntermediateSpec.intermediateUnits, h, s]
        rw [he]
        by_cases hg : c ∈ good
        · exact lt_of_not_ge (fun h => hno ⟨j, hj, c, hg, h⟩)
        · have hbc : c ∈ bad := ⟨hc, hg⟩
          rw [hbadUnit n hbc]
          exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
            hδa.le (hrpos c (b n)).le)).trans_lt
              (lt_of_not_ge fun h => (hQfirst n).2 j hj ⟨c, hbc, h⟩))
    exact hq.2 ⟨hq.1, B, hW.mono fun n ⟨I, hI⟩ => ⟨J n, I, hI.1⟩⟩
  -- Select fixed labels and retain the first good time at each index.
  let L (n : ℕ) := (firstVisitTime (fun j => ∃ p ∈ good, goodHit n j p)).untopD 0
  have hL : ∀ᶠ n in freeFilter u,
      (∃ p ∈ good, goodHit n (L n) p) ∧ L n < Q n ∧
        ∀ j < L n, ∀ c ∈ good, ¬ goodHit n j c := by
    filter_upwards [hegood] with n ⟨j, hj, hvisit⟩
    let hit (j : ℕ) := ∃ p ∈ good, goodHit n j p
    have hfin : firstVisitTime hit ≠ ⊤ := fun he =>
      (firstVisitTime_eq_top hit).mp he j hvisit
    obtain ⟨l, hl⟩ := WithTop.ne_top_iff_exists.mp hfin
    have hLl : L n = l := by
      change (firstVisitTime hit).untopD 0 = l
      rw [← hl]
      rfl
    obtain ⟨hv, hfirst⟩ := (firstVisitTime_eq_coe hit l).mp hl.symm
    rw [hLl]
    exact ⟨hv, (le_of_not_gt fun hh => hfirst j hh hvisit).trans_lt hj,
      fun j' hj' c hc hh => hfirst j' hj' ⟨c, hc, hh⟩⟩
  obtain ⟨p, hp, hpvisit⟩ := (Ultrafilter.eventually_exists_mem_iff (f := u.val) hfgood).mp
    (hL.mono fun _ hn => hn.1)
  have hLpos : ∀ᶠ n in freeFilter u, 1 ≤ L n := by
    filter_upwards [hpvisit, clearAtZero hd u hH hb hx havoid hp.1 hδ] with n hn hz
    apply Nat.one_le_iff_ne_zero.mpr
    intro he
    change criticalCoordinateDistance p (ratIterate f (L n) x) ≤ ENNReal.ofReal (δ * s n p) at hn
    rw [he, hgoodUnit n hp] at hn
    exact (hz (m n p)).not_ge hn
  have hOrbit : ∀ᶠ n in freeFilter u,
      1 ≤ m n p ∧ m n p < D n ∧
      firstEntryHit f x H (b n) lam t p = (m n p : WithTop ℕ) ∧
      ∃ q ∈ active, criticalCoordinateDistance q (ratIterate f (m n p) p) ≤
        ENNReal.ofReal (lam * t q * r n q) := by
    filter_upwards [hL, hpvisit] with n hl hvp
    have hcut (h : m n p = D n) : False := by
      have hstrict := (hD n).2.2 p hp (L n) (by rw [hQ n]; exact WithTop.coe_le_coe.mpr hl.2.1.le)
      change criticalCoordinateDistance p (ratIterate f (L n) x) ≤ ENNReal.ofReal (δ * s n p) at hvp
      rw [hgoodUnit n hp, h] at hvp
      exact (not_le_of_gt hstrict) (hvp.trans (ENNReal.ofReal_le_ofReal
        (mul_le_of_le_one_left (hrpos p _).le hδ1.le)))
    have hmin : m n p = min ((firstEntryHit f x H (b n) lam t p).untopD (D n)) (D n) := by
      change HiTestsSpec.firstEntryCutoff f x H u b n (D n) lam t p = _
      rw [HiTestsSpec.firstEntryCutoff, ite_eq_left hp]
    have hmD : m n p < D n := lt_of_le_of_ne (by rw [hmin]; exact min_le_right ..) hcut
    let J := firstEntryHit f x H (b n) lam t p
    have hJfin : J ≠ ⊤ := by
      intro he
      apply hcut
      simpa [J, he] using hmin
    obtain ⟨j, hj⟩ := WithTop.ne_top_iff_exists.mp hJfin
    have hmm : m n p = j := by
      change m n p = min (J.untopD (D n)) (D n) at hmin
      rw [← hj, WithTop.untopD_coe] at hmin
      have hjD : j ≤ D n := by by_contra! h; exact hcut (hmin.trans (min_eq_right h.le))
      exact hmin.trans (min_eq_left hjD)
    rw [hmm]
    have hh := ((firstVisitTime_eq_coe _ j).mp hj.symm).1
    exact ⟨hh.1, hmm ▸ hmD, hj.symm, hh.2⟩
  obtain ⟨q, hq, hqvisit⟩ := (Ultrafilter.eventually_exists_mem_iff (f := u.val) hfactive).mp
    (hOrbit.mono fun _ hn => hn.2.2.2)
  have htq := test_size_pos ht hq
  have hcoord : ∀ᶠ n in freeFilter u, ∃ z : ℂ,
      A (k q) (phase q) q (r n q) z = ratIterate f (m n p) p ∧ ‖z‖ ≤ lam * t q :=
    hqvisit.mono fun n hn => chart_coordinate_of_le (k q) (phase q) (ht.1 q hq)
      (hrpos q _) (mul_nonneg hlam.le htq.le) (by simpa only [mul_comm] using hn)
  let z (n : ℕ) : ℂ := if hz : ∃ w : ℂ,
      A (k q) (phase q) q (r n q) w = ratIterate f (m n p) p ∧ ‖w‖ ≤ lam * t q
    then hz.choose else 0
  have hz : ∀ᶠ n in freeFilter u,
      A (k q) (phase q) q (r n q) (z n) = ratIterate f (m n p) p ∧ ‖z n‖ ≤ lam * t q :=
    hcoord.mono fun n hn => by simpa only [z, dite_eq_left hn] using hn.choose_spec
  obtain ⟨ϖ, hϖ, hlim⟩ := bounded_coordinate_limit u _ (hz.mono fun _ hn => hn.2)
  have hθevent : ∀ᶠ θ : ℝ in 𝓝[>] (0 : ℝ), ∀ c ∈ active, θ < lam * t c :=
    (eventually_all_finite hfactive).2 fun c hc =>
      eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (mul_pos hlam (test_size_pos ht hc)))
  obtain ⟨θ, hθ, hθbound⟩ := ((show ∀ᶠ θ : ℝ in 𝓝[>] (0 : ℝ), 0 < θ from
    self_mem_nhdsWithin).and hθevent).exists
  obtain ⟨κ, hκ, hclear⟩ := coordinate_clearance (θ * R) (mul_pos hθ hR)
  refine ⟨p, q, L, z, ϖ, κ * θ, hp, hq, hlim, hϖ, mul_pos hκ hθ, ?_⟩
  filter_upwards [hL, hpvisit, hLpos, hOrbit, hz] with n hl hpv hLp ho hz'
  refine ⟨hLp, ?_, hpv, fun j hj c hc => lt_of_not_ge (hl.2.2 j hj c hc),
    ho.1, ho.2.1, ho.2.2.1, hz'.1, hz'.2, ?_⟩
  · change (L n : WithTop ℕ) < HiTestsSpec.badFirstVisit f x H u b a n
    rw [hQ n]
    exact WithTop.coe_lt_coe.mpr hl.2.1
  · intro j hj hjm c hc
    rw [mul_assoc]
    apply hclear _ (mul_nonneg hθ.le (hrpos c _).le)
      (mul_le_mul_of_nonneg_left (hbound n c) hθ.le)
    exact (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (hθbound c hc).le (hrpos c _).le)).trans_lt
      ((hunits n p hp.1.2).2 j hj hjm c hc)

end

set_option maxHeartbeats 1200000 in
theorem firstEntryFirstVisit_conditional :
    TrEntrySpec.historyEntryWitness_type → firstEntryFirstVisit_type := by
  intro entry d hd f x H u b μ k phase σ aStar R kStar vStar a δ lam t D
    hsetup hμ hx havoid hleb hv _ ht hret hslack hD
  exact landingAtActive entry hd f x H u b μ k phase σ aStar R a δ lam t D
    hsetup hx havoid ht hret.1 hslack hD hμ hleb hv

end YeChenII

theorem _root_.«YeChenII».«firstEntryFirstVisit» : _root_.«YeChenII».«HiFirstVisitSpec».«firstEntryFirstVisit_type» :=
  @_root_.«YeChenII».«firstEntryFirstVisit_conditional» (@_root_.«YeChenII».«historyEntryWitness»)

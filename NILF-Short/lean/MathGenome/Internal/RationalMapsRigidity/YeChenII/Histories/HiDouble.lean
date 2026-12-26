import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiDouble
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.TrFlight
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiTestChoices
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.Samehistory
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.TrGlue
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiWitnessScale
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiOnCircle
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.TrFlight
open Filter Set MeasureTheory
open scoped Topology ENNReal ENat
open D12Complex (SphereCoordinate sphereCoordinate)

noncomputable section

namespace YeChenII

open DiskSpec RatdefsSpec DynSpec DegreeDefsSpec CoefficientSpec FieldsSpec LimitSpec MarkSpec
open HiActiveDefsSpec HiTwoDefsSpec HiTestsSpec TrDefWitnessSpec HiDoubleSpec HiFlightDataSpec
open HiLevelSequenceSpec HiTargetDefsSpec HistorySpec CoverdefsSpec LeveldefsSpec AngularSpec

open private active_finite test_size_pos max_radius_tendsto from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiTestChoices
open private twoLevelRadius_le_max from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.Samehistory
open private regularLimit_excludes_angular flightLebesguePoint_of_value from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiOnCircle

open private chart_coordinate_distance landing_of_early_good from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiFirstVisit
open private prefixAtActive from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiIntermediate

private theorem retainedTests_same_label {d : ℕ} (hd : 2 ≤ d) {f : Rat d}
    {x : S} {H : Fin 2 → Set S} {u : FreeUltrafilter} {b : ℕ → ℕ}
    {μ : SphereCoefficient univ} {k : S → SphereCoordinate} {phase : S → UnitPhase}
    {aStar : ℝ} {t : S → ℝ} (ha : 0 < aStar)
    (ht : IsFirstEntryTestSizes f x H u b μ k phase aStar t) :
    let T := {lam : ℝ // IsRetainedFirstEntryTest f x H u b μ k phase aStar t lam}
    ∀ (p : T → S), (∀ lam, p lam ∈ firstEntryGood f x H u b) →
      ∃ lam₁ lam₂ : T, lam₁.val < lam₂.val ∧ p lam₁ = p lam₂ := by
  classical
  dsimp only
  intro p hp
  obtain ⟨hcount, _⟩ := firstEntryRetainedTests hd f x H u b μ k phase aStar t ha ht
  let T := {lam : ℝ | IsRetainedFirstEntryTest f x H u b μ k phase aStar t lam}
  have hT : T.Infinite := by
    intro hfin
    have hsub : Ioo (aStar / 2) (3 * aStar / 4) ⊆
        T ∪ {lam ∈ Ioo (aStar / 2) (3 * aStar / 4) |
          ¬ IsRetainedFirstEntryTest f x H u b μ k phase aStar t lam} := by
      intro lam hlam
      by_cases hh : lam ∈ T
      · exact Or.inl hh
      · exact Or.inr ⟨hlam, hh⟩
    have hz := ((hfin.countable.union hcount).mono hsub).measure_zero volume
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hz
    linarith
  by_contra! h
  have hinj : Function.Injective p := by
    intro lam₁ lam₂ he
    apply Subtype.ext
    exact le_antisymm (le_of_not_gt (fun hlt => h lam₂ lam₁ hlt he.symm))
      (le_of_not_gt (fun hlt => h lam₁ lam₂ hlt he))
  let := (active_finite hd f x).to_subtype
  have hfin : Finite T := Finite.of_injective
    (fun lam => (⟨p lam, (hp lam).1⟩ : activeCriticalSet f x))
    (fun _ _ he => hinj (congrArg Subtype.val he))
  exact hT (Set.finite_coe_iff.mp hfin)

set_option maxHeartbeats 1200000 in
private theorem noBad_of_landings
    (pick : ∀ {d : ℕ} (hd : 2 ≤ d) (f : Rat d) (x : S) (H : Fin 2 → Set S)
      (u : FreeUltrafilter) (b : ℕ → ℕ) (μ : SphereCoefficient univ)
      (k : S → SphereCoordinate) (phase : S → UnitPhase) (σ aStar R : ℝ)
      (kStar : SphereCoordinate) (vStar : ℂ) (a δ lam : ℝ) (t : S → ℝ) (D : ℕ → ℕ),
      IsFirstEntrySetup f x H b σ aStar R → NormalizedJuliaField hd f μ →
      x ∈ juliaSet f → (∀ j, ratIterate f j x ∉ criticalSet univ f.val) →
      coefficientLebesgueValue kStar μ x vStar → ‖vStar‖ = 1 →
      (firstEntryBad f x H u b).Nonempty →
      IsFirstEntryTestSizes f x H u b μ k phase aStar t →
      IsRetainedFirstEntryTest f x H u b μ k phase aStar t lam →
      IsFirstEntrySlack f x aStar a δ t →
      (∀ n, IsFirstEntryDepth f x H u b a n (D n)) →
      ∃ p ∈ firstEntryGood f x H u b,
        (∃ (q : S) (z : ℕ → ℂ) (w : ℂ) (γ : ℝ),
          q ∈ activeCriticalSet f x ∧ Tendsto z (freeFilter u) (𝓝 w) ∧
          ‖w‖ ≤ lam * t q ∧ 0 < γ ∧
          ∀ᶠ n in freeFilter u,
            let M := firstEntryCutoff f x H u b n (D n) lam t p
            1 ≤ M ∧
            A (k q) (phase q) q (maxLevelRadius f H (b n) q) (z n) = ratIterate f M p ∧
            ‖z n‖ ≤ lam * t q ∧
            ∀ j, 1 ≤ j → j < M → ∀ c ∈ activeCriticalSet f x,
              γ * maxLevelRadius f H (b n) c ≤ sphericalDist (ratIterate f j p) c) ∧
        (∃ B : ℝ, 8 ≤ B ∧ ∀ᶠ n in freeFilter u,
          ∀ v : ℝ, firstEntryUnit f x H u b n (D n) lam t R p ≤ v →
            v ≤ maxLevelRadius f H (b n) p →
            ∃ (J : ℕ) (I : S → S), WeakWitness f x p v B J I) ∧
        ∃ (L : ℕ → ℕ) (B : ℝ), 8 ≤ B ∧ ∀ᶠ n in freeFilter u,
          let s := firstEntryUnit f x H u b n (D n) lam t R
          ∃ I : S → S, StrongWitness f x p (s p) s B (L n) I)
    (transfer : TrFlightSpec.criticalFlightTransfer_type) :
    firstEntryNoBad_type := by
  classical
  intro d hd f x H u b μ k phase σ aStar R kStar vStar a δ t D setup hμ hx havoid hleb hv
    ht hslack hdepth
  let l := freeFilter u
  let : l.NeBot := u.val.neBot
  by_contra hne
  have hbad := Set.nonempty_iff_ne_empty.mpr hne
  let T := {lam : ℝ // IsRetainedFirstEntryTest f x H u b μ k phase aStar t lam}
  have hsel (lam : T) := pick hd f x H u b μ k phase σ aStar R kStar vStar a δ lam.val t D
    setup hμ hx havoid hleb hv hbad ht lam.property hslack hdepth
  choose selected hpicked using hsel
  obtain ⟨lamMinus, lamFar, hfar, hsameFar⟩ :=
    retainedTests_same_label hd setup.2.2.2.1 ht selected
      (fun lam => (hpicked lam).1)
  have hp := (hpicked lamMinus).1
  obtain ⟨q, z, varpi, γm, hq, hzlim, hw, hγm, hm⟩ := (hpicked lamMinus).2.1
  let p := selected lamMinus
  let lamPlus : T :=
    if ‖varpi‖ = lamMinus.val * t q then lamFar else lamMinus
  have hlam : lamMinus.val ≤ lamPlus.val := by
    dsimp [lamPlus]
    split_ifs
    · exact hfar.le
    · exact le_rfl
  have hsame : p = selected lamPlus := by
    dsimp [lamPlus, p]
    split_ifs
    · exact hsameFar
    · rfl
  have hpact : p ∈ activeCriticalSet f x := hp.1
  have hpc : p ∈ criticalSet univ f.val := hpact.2
  let r (n : ℕ) (c : S) := maxLevelRadius f H (b n) c
  let cut (lam : T) (n : ℕ) (c : S) := firstEntryCutoff f x H u b n (D n) lam.val t c
  let units (lam : T) (n : ℕ) := firstEntryUnit f x H u b n (D n) lam.val t R
  let M (n : ℕ) := max 1 (cut lamMinus n p)
  have hall : Disjoint (forwardOrbit f x) (criticalSet univ f.val) := by
    rw [Set.disjoint_left]
    rintro _ ⟨j, rfl⟩
    exact havoid j
  obtain ⟨_, _, hjulia, η, hη, _, hinactive⟩ := orbitAvoid hd f x hx hall
  have hpJ := hjulia hpact.1
  have hqJ := hjulia hq.1
  obtain ⟨hpos, hanti, _, _⟩ := maxLevelRadius_properties f x H setup.1
  have rpos (n : ℕ) (c : S) : 0 < r n c := hpos c (b n)
  have rbound (n : ℕ) (c : S) : r n c ≤ R :=
    max_le (setup.2.2.2.2.2.1 0 (b n) c) (setup.2.2.2.2.2.1 1 (b n) c)
  have htq := test_size_pos ht hq
  have htq' : t q ≤ 1 := by
    by_cases hh : q ∈ firstEntryGood f x H u b
    · exact (ht.2.1 q hh).2.1
    · rw [ht.2.2 q ⟨hq, hh⟩]
  have haStar := setup.2.2.2.1
  let α := lamPlus.val * t q
  have hwα : ‖varpi‖ < α := by
    by_cases he : ‖varpi‖ = lamMinus.val * t q
    · rw [he]
      simpa only [α, lamPlus, ite_eq_left he] using mul_lt_mul_of_pos_right hfar htq
    · simpa only [α, lamPlus, ite_eq_right he] using lt_of_le_of_ne hw he
  have hαpos : 0 < α := (norm_nonneg _).trans_lt hwα
  have hαm : lamMinus.val * t q ≤ α :=
    mul_le_mul_of_nonneg_right hlam htq.le
  have hαmax : α < aStar := by
    have hl : 0 < lamPlus.val := by linarith [lamPlus.property.1]
    have hle : α ≤ lamPlus.val := by
      simpa [α] using mul_le_mul_of_nonneg_left htq' hl.le
    linarith [lamPlus.property.2.1]
  choose i hi using fun n => setup.2.2.1.2 q (b n)
  let hist (n : ℕ) : LevelHistory f :=
    ⟨H (i n), (setup.1.2 (i n)).1, b n, M n, by dsimp [M]; omega, p, hpJ, by
      have hdis := (setup.1.2 (i n)).2 p (mem_insert_of_mem _ hpc)
      exact fun hmem => Set.disjoint_left.mp hdis hmem ⟨b n + M n, rfl⟩⟩
  obtain ⟨hthick, _, hdecay, _⟩ := samehistory_uniform f x H setup.1
  have hsub : (range fun a : ℕ × ℕ => levelDomain f (hist a.1).seed a.2) ⊆
      range (fun a : Fin 2 × ℕ => twoLevelDomain f H a.1 a.2) := by
    rintro _ ⟨⟨n, j⟩, rfl⟩
    exact ⟨(i n, j), rfl⟩
  let levels : LevelHistorySequence f u :=
    ⟨hist, setup.2.1.mono_left u.property, by
      obtain ⟨⟨ρ, hρ, hs⟩, lo, hi, hlo, hhi, hc⟩ := hthick
      exact ⟨⟨ρ, hρ, fun U hU => hs U (hsub hU)⟩, lo, hi, hlo, hhi,
        fun U hU => hc U (hsub hU)⟩,
      fun ε hε => by
        obtain ⟨N, hN⟩ := hdecay ε hε
        exact ⟨N, fun n j hj c hc => hN (i n) j hj c hc⟩⟩
  let segment : CriticalFlightSegment f u :=
    ⟨levels, ⟨p, hpc⟩, ⟨q, hq.2⟩, hpJ, hqJ, Eventually.of_forall fun _ => rfl⟩
  let s := segment.sourceRadius
  let sm (n : ℕ) := units lamMinus n p
  let sp (n : ℕ) := units lamPlus n p
  have hsm (n : ℕ) : sm n = maxLevelRadius f H (b n + cut lamMinus n p) p := by
    change (if p ∈ activeCriticalSet f x then
      maxLevelRadius f H (b n + cut lamMinus n p) p else R) = _
    exact ite_eq_left hpact
  have hsp (n : ℕ) : sp n = maxLevelRadius f H (b n + cut lamPlus n p) p := by
    change (if p ∈ activeCriticalSet f x then
      maxLevelRadius f H (b n + cut lamPlus n p) p else R) = _
    exact ite_eq_left hpact
  have hlanding : ∀ᶠ n in l, A (k q) (phase q) q (r n q) (z n) = segment.landing n ∧
      ‖z n‖ ≤ lamMinus.val * t q := by
    filter_upwards [hm] with n hn
    obtain ⟨hM, hz, hnorm, _⟩ := hn
    have hlen : M n = cut lamMinus n p := max_eq_right hM
    exact ⟨by change _ = ratIterate f (M n) p; rw [hlen]; exact hz, hnorm⟩
  have horder : ∀ᶠ n in l, sm n ≤ sp n ∧ sp n ≤ r n p := by
    filter_upwards [hm] with n hn
    have hle : cut lamPlus n p ≤ cut lamMinus n p := by
      by_contra! hlt
      have he := firstEntry_avoidance f x H u b n (D n) lamPlus.val t p hpc
        (cut lamMinus n p) hn.1 hlt q hq
      change ENNReal.ofReal (lamPlus.val * t q * r n q) <
        criticalCoordinateDistance q (ratIterate f (cut lamMinus n p) p) at he
      rw [← hn.2.1, chart_coordinate_distance (k q) (phase q) (ht.1 q hq) (rpos n q) (z n)] at he
      apply he.not_ge
      apply ENNReal.ofReal_le_ofReal
      rw [mul_comm (r n q)]
      exact mul_le_mul_of_nonneg_right (hn.2.2.1.trans hαm) (rpos n q).le
    rw [hsm, hsp]
    exact ⟨hanti p (Nat.add_le_add_left hle _), hanti p (Nat.le_add_right _ _)⟩
  obtain ⟨C, hC, compare⟩ := (ind_two f x H σ setup.1 setup.2.2.1).1
  obtain ⟨Cq, hCq, htargetDisk⟩ := setup.2.2.2.2.2.2
  have hcq : 0 < Cq := by linarith
  -- The minus landing fixes the same level system for every suffix.
  have hcomp : ∀ᶠ n in l, C * sm n ≤ s n ∧ s n ≤ sm n := by
    filter_upwards [hm, hlanding] with n hn hl
    have hi' : IsLevelSeparated f H σ (i n) (b n + M n) p := by
      have hball : z n ∈ Metric.closedBall (0 : ℂ) (4 * aStar) := by
        rw [Metric.mem_closedBall, dist_zero_right]
        linarith [hl.2]
      have hs := (htargetDisk (k q) (phase q) q (ht.1 q hq) _ _ (hi n) _
        ⟨z n, hball, hl.1⟩).2.2.2
      change σ ≤ sphericalDistToSet (ratIterate f (b n + M n) p) (H (i n))
      rw [show ratIterate f (b n + M n) p =
        ratIterate f (b n) (segment.landing n) from Function.iterate_add_apply _ _ _ _]
      exact hs
    have hc := compare p (b n + M n) (i n) hi'
    have hlen : M n = cut lamMinus n p := max_eq_right hn.1
    change C * sm n ≤ twoLevelRadius f H (i n) (b n + M n) p ∧
      twoLevelRadius f H (i n) (b n + M n) p ≤ sm n
    rw [hsm, ← hlen]
    exact hc
  have htarget : HasTransferTarget levels (k q) (phase q) q (fun n => r n q) α := by
    refine ⟨Cq⁻¹, Cq, Eventually.of_forall fun n => ?_⟩
    have hdis (w : S) (hw : w ∈ A (k q) (phase q) q (r n q) ''
          Metric.closedBall 0 (4 * α)) := by
      apply htargetDisk (k q) (phase q) q (ht.1 q hq) (i n) (b n) (hi n) w
      exact image_mono (Metric.closedBall_subset_closedBall (by linarith)) hw
    have hcenter : q ∈ A (k q) (phase q) q (r n q) '' Metric.closedBall 0 (4 * α) :=
      ⟨0, Metric.mem_closedBall_self (by positivity), by simpa only [DiskSpec.A, mul_zero] using rotationAt_center (k q) (phase q) q (ht.1 q hq)⟩
    refine ⟨hq.2, hqJ, ht.1 q hq, rpos n q, hαpos, inv_pos.mpr hcq, hcq, ?_, ?_, ?_, ?_⟩
    · change Cq⁻¹ * r n q ≤ twoLevelRadius f H (i n) (b n) q
      have h := (hdis q hcenter).2.1
      rw [div_eq_inv_mul] at h
      exact h
    · exact (hdis q hcenter).2.2.1
    · exact fun w hw => (hdis w hw).1
    · intro w hw
      refine ⟨?_, (hdis w hw).2.2.1⟩
      change Cq⁻¹ * r n q ≤ twoLevelRadius f H (i n) (b n) w
      have h := (hdis w hw).2.1
      rw [div_eq_inv_mul] at h
      exact h
  have hclear : ∀ᶠ n in l, ∀ j, 1 ≤ j → j < segment.length n →
      ∀ c ∈ activeCriticalSet f x, γm * r n c ≤ sphericalDist (ratIterate f j p) c := by
    filter_upwards [hm] with n hn j hj hjM c hc
    obtain ⟨hM, _, _, hclr⟩ := hn
    change j < M n at hjM
    rw [show M n = cut lamMinus n p from max_eq_right hM] at hjM
    exact hclr j hj hjM c hc
  have conclude (m : ℕ → HistoryCutoffs f) (U : ℕ → HistoryUnits f)
      (pref : Option FlightWitnessPrefix)
      (hedge : pref = none → ‖varpi‖ = lamMinus.val * t q)
      (hlate : HasTransferCutoffs levels m U)
      (hearly : HasEarlyCriticalDiskExclusion u m
        (fun n => A (k q) (phase q) q (r n q)) α)
      (hunit : ∀ n (c : HistoryCriticalPoint f),
        (U n c).val ≤ if c.val ∈ activeCriticalSet f x then r n c.val else R)
      (hsource : match pref with
        | none => ∃ ω : UnitPhase, CoefficientTendstoLocallyL1 l (fun _ => univ)
            (fun n => planeSphereBeltramiPull (A (k p) (phase p) p (s n)) μ)
            univ (fun _ => (ω : ℂ))
        | some a => 8 ≤ a.bound ∧
            (∀ᶠ n in l, StrongWitness f x p (s n) (flightUnitsOnSphere (U n))
              a.bound (a.time n) (a.inverse n)) ∧
            ScaleIsBigO l (fun n => (U n segment.p).val) s) : False := by
    let data : CriticalFlightData f u :=
      { toCriticalFlightSegment := segment
        degree_ge_two := hd
        μ := μ
        normalized := hμ
        xStar := x
        xStar_lebesgue := flightLebesguePoint_of_value hμ.2 hleb hv
        pCoord := k p
        pPhase := phase p
        p_in_chart := ht.1 p hpact
        qCoord := k q
        qPhase := phase q
        r := fun n => r n q
        α₀ := α
        cutoffs := m
        units := U
        target := htarget
        late := hlate
        early := hearly
        landingCoords := z
        varpi := varpi
        varpi_mem := by
          change varpi ∈ Metric.ball 0 α
          simpa only [Metric.mem_ball, dist_zero_right] using hwα
        landing_eq := hlanding.mono fun _ hn => hn.1
        landing_tendsto := hzlim
        intermediate_clearance := by
          refine ⟨min γm (η / R), lt_min hγm (div_pos hη setup.2.2.2.2.1), ?_⟩
          filter_upwards [hclear] with n hn j hj hjM c
          have hc := hunit n c
          by_cases hca : c.val ∈ activeCriticalSet f x
          · rw [ite_eq_left hca] at hc
            calc
              min γm (η / R) * (U n c).val ≤ γm * (U n c).val :=
                mul_le_mul_of_nonneg_right (min_le_left ..) (U n c).property.le
              _ ≤ γm * r n c.val := mul_le_mul_of_nonneg_left hc hγm.le
              _ ≤ _ := hn j hj hjM _ hca
          · rw [ite_eq_right hca] at hc
            calc
              min γm (η / R) * (U n c).val ≤ (η / R) * (U n c).val :=
                mul_le_mul_of_nonneg_right (min_le_right ..) (U n c).property.le
              _ ≤ (η / R) * R :=
                mul_le_mul_of_nonneg_left hc (div_nonneg hη.le setup.2.2.2.2.1.le)
              _ = η := div_mul_cancel₀ _ setup.2.2.2.2.1.ne'
              _ ≤ _ := hinactive p hpact j c.val ⟨c.property, hca⟩
        witnessPrefix := pref
        source_case := by cases pref <;> exact hsource }
    have hresult := transfer data
    by_cases he : ‖varpi‖ = lamMinus.val * t q
    · exact lamMinus.property.2.2 q hq varpi he hresult.2.1
    obtain ⟨incoming, hi⟩ : ∃ a, pref = some a := by
      cases h : pref with
      | none => exact (he (hedge h)).elim
      | some a => exact ⟨a, rfl⟩
    obtain ⟨B', _, hW⟩ := hresult.2.2.2 incoming hi
    have hgood : q ∈ firstEntryGood f x H u b :=
      ⟨hq, B', hW.mono fun n ⟨I, hI⟩ => ⟨data.totalLength n, I, hI.1⟩⟩
    obtain ⟨θ, hθ, hreg⟩ := (ht.2.1 q hgood).2.2
    have hwθ : varpi ∈ DiskSpec.disk 0 θ := by
      change dist varpi 0 < θ
      rw [dist_zero_right]
      exact (hw.trans (mul_le_mul_of_nonneg_right
        (by linarith [lamMinus.property.2.1] : lamMinus.val ≤ aStar) htq.le)).trans_lt hθ
    exact regularLimit_excludes_angular (l := freeFilter u) (k := k q)
      (phase := phase q) (q := q) (r := fun n => r n q)
      (μ := μ) hreg hwθ hresult.2.1
  have hspos : ∀ᶠ n in l, 0 < s n := by
    filter_upwards [hcomp] with n hn
    exact (mul_pos hC (by rw [hsm]; exact hpos _ _)).trans_le hn.1
  have hrtend : Tendsto (fun n => r n p) l (𝓝 0) :=
    (max_radius_tendsto setup.1 hpJ setup.2.1).mono_left u.property
  have hspPos (n : ℕ) : 0 < sp n := by rw [hsp]; exact hpos _ _
  let ratio := fun n => sm n / sp n
  by_cases hsmall : Tendsto ratio l (𝓝 0)
  · let U (n : ℕ) (c : HistoryCriticalPoint f) : {s : ℝ // 0 < s} :=
      ⟨if c.val ∈ activeCriticalSet f x then r n c.val else R, by
        split_ifs
        · exact rpos n c.val
        · exact setup.2.2.2.2.1⟩
    have hl : HasTransferCutoffs levels (fun _ _ => 0) U := by
      refine ⟨R, setup.2.2.2.2.1, Eventually.of_forall fun n => ⟨?_, ?_⟩⟩
      · intro c
        change (if c.val ∈ activeCriticalSet f x then r n c.val else R) ≤ R
        split_ifs
        · exact rbound n c.val
        · exact le_rfl
      · intro c j hj
        have hj0 : j = 0 := ENat.natCast_inj.mp hj.symm
        subst j
        change twoLevelRadius f H (i n) (b n + 0) c.val ≤
          (if c.val ∈ activeCriticalSet f x then r n c.val else R)
        rw [Nat.add_zero]
        split_ifs
        · exact twoLevelRadius_le_max f H (i n) (b n) c.val
        · exact setup.2.2.2.2.2.1 _ _ _
    have hedge : ‖varpi‖ = lamMinus.val * t q := by
      by_contra hn
      have heq : lamPlus = lamMinus := by simp only [lamPlus, ite_eq_right hn]
      obtain ⟨n, hn'⟩ := (hsmall.eventually_lt_const zero_lt_one).exists
      have hsame' : sm n = sp n := by simp only [sm, sp, heq]
      change sm n / sp n < 1 at hn'
      rw [hsame', div_self (hspPos n).ne'] at hn'
      exact (lt_irrefl _ hn')
    apply conclude (fun _ _ => 0) U none (fun _ => hedge) hl
      (Eventually.of_forall fun _ _ _ _ hlt => (not_lt_of_ge zero_le hlt).elim) (fun _ _ => le_rfl)
    -- Rescale the lower-endpoint witness on the comparable scales below it.
    obtain ⟨Bm, hBm, hmWeak⟩ := (hpicked lamMinus).2.2.1
    let K := max 1 C⁻¹
    have hK : 1 ≤ K := le_max_left ..
    let B := Bm * K
    have hB : 8 ≤ B := by
      calc
        8 ≤ Bm := hBm
        _ = Bm * 1 := by rw [mul_one]
        _ ≤ B := mul_le_mul_of_nonneg_left hK (by linarith)
    obtain ⟨θ, _, regular⟩ := weakWitnessRegularLimit B hB
    have hregular (v : ℕ → ℝ)
        (hv : ∀ᶠ n in l, s n ≤ v n ∧ v n ≤ r n p) :
        NormalizedRegularLimit l (k p) (phase p) p v μ θ := by
      have hvt : Tendsto v l (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrtend
          ((hspos.and hv).mono fun _ hn => hn.1.le.trans hn.2.1) (hv.mono fun _ hn => hn.2)
      apply (regular f μ hμ u x p v kStar (k p) (phase p) vStar hleb ‹‖vStar‖ = 1›
        (ht.1 p hpact) hvt ?_).2
      filter_upwards [hv, hmWeak, hcomp, hspos, horder] with n hn witness hcn hs hnorder
      let w := max (v n) (sm n)
      have hw : 0 < w := hs.trans_le (hn.1.trans (le_max_left _ _))
      obtain ⟨J, I, hI⟩ := witness w (le_max_right _ _) (max_le hn.2 (hnorder.1.trans hnorder.2))
      have hvpos := hs.trans_le hn.1
      have hbound : max (w / v n) (v n / w) ≤ K := by
        apply max_le
        · apply (div_le_iff₀ hvpos).2
          apply max_le
          · simpa using mul_le_mul_of_nonneg_right hK hvpos.le
          · have hh : sm n ≤ C⁻¹ * v n := by
              rw [← div_eq_inv_mul]
              exact (le_div_iff₀ hC).2 (by simpa [mul_comm] using hcn.1.trans hn.1)
            exact hh.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hvpos.le)
        · exact ((div_le_one hw).2 (le_max_left _ _)).trans hK
      exact ⟨J, I, weakWitnessMono (weakWitnessRescale hI hvpos)
        (mul_le_mul_of_nonneg_left hbound (by linarith))⟩
    have hinterval : ∀ᶠ n in l, 0 < s n ∧ s n ≤ r n p :=
      (hspos.and (hcomp.and horder)).mono fun _ hn =>
        ⟨hn.1, hn.2.1.2.trans (hn.2.2.1.trans hn.2.2.2)⟩
    have hratio : Tendsto (fun n => s n / r n p) l (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsmall
        (hspos.mono fun n hn => div_nonneg hn.le (rpos n p).le)
        ((hcomp.and horder).mono fun n hn =>
          (div_le_div_of_nonneg_right hn.1.2 (rpos n p).le).trans
            (div_le_div_of_nonneg_left (by rw [hsm]; exact (hpos _ _).le)
              (hspPos n) hn.2.2))
    exact trGlue (ι := ℕ) l (k p) (phase p) p μ θ s (fun n => r n p) hinterval hrtend
      hregular s (hinterval.mono fun _ hn => ⟨le_rfl, hn.2⟩) hratio
  · -- The ultrafilter supplies a positive lower bound for the ratio in this case.
    have hex : ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in l, ε ≤ ratio n := by
      by_contra! h
      apply hsmall
      refine tendsto_order.2 ⟨?_, ?_⟩
      · intro ε hε
        exact Eventually.of_forall fun n =>
          hε.trans_le (div_nonneg (by rw [hsm]; exact (hpos _ _).le) (hspPos n).le)
      · intro ε hε
        exact (Ultrafilter.eventually_not (f := u.val)).mpr (h ε hε) |>.mono fun _ hn => Classical.not_not.mp hn
    obtain ⟨ε, hε, hlarge⟩ := hex
    let K := max 1 (C * ε)⁻¹
    have hK : 1 ≤ K := le_max_left ..
    have hps : ∀ᶠ n in l, sp n ≤ K * s n ∧ s n ≤ sp n := by
      filter_upwards [hlarge, hcomp, horder] with n hn hcn hon
      have he : ε * sp n ≤ sm n := (le_div_iff₀ (hspPos n)).1 hn
      have hh : (C * ε) * sp n ≤ s n := by
        rw [mul_assoc]
        exact (mul_le_mul_of_nonneg_left he hC.le).trans hcn.1
      have hh' : sp n ≤ (C * ε)⁻¹ * s n := by
        rw [← div_eq_inv_mul]
        exact (le_div_iff₀ (mul_pos hC hε)).2 (by rwa [mul_comm])
      exact ⟨hh'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
        ((mul_pos hC (by rw [hsm]; exact hpos _ _)).le.trans hcn.1)), hcn.2.trans hon.1⟩
    have htests := fun n c hc => firstEntryUnitTests f x H u b σ aStar R n (D n) lamPlus.val t setup c hc
    let U (n : ℕ) (c : HistoryCriticalPoint f) : {s : ℝ // 0 < s} :=
      ⟨units lamPlus n c.val, (htests n c.val c.property).1.1⟩
    let m (n : ℕ) (c : HistoryCriticalPoint f) : ℕ∞ := cut lamPlus n c.val
    have hl : HasTransferCutoffs levels m U := by
      refine ⟨R, setup.2.2.2.2.1, Eventually.of_forall fun n => ⟨?_, ?_⟩⟩
      · exact fun c => (htests n c.val c.property).1.2.1
      · intro c j hj
        have hj' : cut lamPlus n c.val = j := ENat.natCast_inj.mp hj
        subst j
        exact (htests n c.val c.property).1.2.2 (i n)
    have hu (n : ℕ) (c : HistoryCriticalPoint f) :
        (U n c).val ≤ if c.val ∈ activeCriticalSet f x then r n c.val else R := by
      change (if c.val ∈ activeCriticalSet f x then
        maxLevelRadius f H (b n + cut lamPlus n c.val) c.val else R) ≤ _
      split_ifs
      · exact hanti c.val (Nat.le_add_right (b n) (cut lamPlus n c.val))
      · exact le_rfl
    have hearly : HasEarlyCriticalDiskExclusion u m (fun n => A (k q) (phase q) q (r n q)) α := by
      refine Eventually.of_forall fun n c j hj hjm ⟨w, hw, heq⟩ => ?_
      have hh : j < cut lamPlus n c.val := ENat.natCast_lt_natCast.mp hjm
      have ha : ENNReal.ofReal (lamPlus.val * t q * r n q) <
          criticalCoordinateDistance q (ratIterate f j c.val) :=
        (htests n c.val c.property).2 j hj hh q hq
      have hw' : ‖w‖ < α := by
        change dist w 0 < α at hw
        rwa [dist_zero_right] at hw
      change A (k q) (phase q) q (r n q) w = ratIterate f j c.val at heq
      rw [← heq, show A (k q) (phase q) q (r n q) w =
        A (k q) (phase q) q 1 ((r n q : ℂ) * w) by simp only [DiskSpec.A, Complex.ofReal_one, one_mul]] at ha
      change _ < HiTwoDefsSpec.criticalCoordinateDistance q
        (DiskSpec.A (k q) (phase q) q 1 ((r n q : ℂ) * w)) at ha
      have hrotation : HiTwoDefsSpec.criticalCoordinateDistance q
          (DiskSpec.A (k q) (phase q) q 1 ((r n q : ℂ) * w)) =
          ENNReal.ofReal ‖(r n q : ℂ) * w‖ :=
        criticalCoordinateDistance_rotation (k q) (phase q) q (ht.1 q hq) _
      rw [hrotation, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (rpos n q)] at ha
      exact (not_lt_of_ge (ENNReal.ofReal_le_ofReal (by
        rw [mul_comm (r n q)]
        exact mul_le_mul_of_nonneg_right hw'.le (rpos n q).le))) ha
    obtain ⟨Lp, Bp, hBp, hpdata⟩ := (hpicked lamPlus).2.2.2
    rw [← hsame] at hpdata
    let B := Bp * K
    have hB : 8 ≤ B := by
      calc
        8 ≤ Bp := hBp
        _ = Bp * 1 := by rw [mul_one]
        _ ≤ B := mul_le_mul_of_nonneg_left hK (by linarith)
    have hprefix : ∀ᶠ n in l, ∃ I : S → S, StrongWitness f x p (s n)
        (flightUnitsOnSphere (U n)) B (Lp n) I := by
      filter_upwards [hpdata, hps, hspos] with n hn hb hs
      obtain ⟨I, hI⟩ := hn
      have hspPos := hs.trans_le hb.2
      have hbound : max (sp n / s n) (s n / sp n) ≤ K :=
        max_le ((div_le_iff₀ hs).2 hb.1) (((div_le_one hspPos).2 hb.2).trans hK)
      have hstrong := strongWitnessMono (strongWitnessRescale hI hs)
        (mul_le_mul_of_nonneg_left hbound (by linarith))
      refine ⟨I, hstrong.1, ?_, ?_⟩
      · intro c hc
        simpa [HiFlightDataSpec.flightUnitsOnSphere, hc, U] using hstrong.2.1 c hc
      · intro j hj c hc
        simpa [HiFlightDataSpec.flightUnitsOnSphere, hc, U] using hstrong.2.2 j hj c hc
    let I (n : ℕ) : S → S := if h : ∃ I : S → S, StrongWitness f x p (s n)
        (flightUnitsOnSphere (U n)) B (Lp n) I then Classical.choose h else id
    refine conclude m U (some ⟨B, Lp, I⟩) (by simp) hl hearly hu ⟨hB, ?_, hspos, ?_⟩
    · exact hprefix.mono fun n hn => by simpa only [I, dite_eq_left hn] using Classical.choose_spec hn
    · apply Asymptotics.IsBigO.of_bound K
      filter_upwards [hps, hspos] with n hn hs
      change ‖sp n‖ ≤ K * ‖s n‖
      simpa [Real.norm_eq_abs, abs_of_pos hs, abs_of_pos (hs.trans_le hn.2)] using hn.1

theorem firstEntryNoBad_conditional
    (onCircle : HiOnCircleSpec.firstEntryOnCircle_type)
    (transfer : TrFlightSpec.criticalFlightTransfer_type) :
    firstEntryNoBad_type := by
  refine noBad_of_landings ?_ transfer
  intro d hd f x H u b μ k phase σ aStar R kStar vStar a δ lam t D
    setup hμ hx havoid hleb hv hbad ht hret hslack hdepth
  obtain ⟨p, q, L, z, w, γ, B, hp, hq, hz, he, hγ, hB, htail⟩ :=
    onCircle hd f x H u b μ k phase σ aStar R kStar vStar a δ lam t D
      setup hμ hx havoid hleb hv hbad ht hret hslack hdepth
  refine ⟨p, hp, ⟨q, z, w, γ, hq, hz, he.le, hγ, ?_⟩,
    ⟨B, hB, ?_⟩, ⟨L, B, hB, ?_⟩⟩
  · filter_upwards [htail] with n hn
    obtain ⟨_, _, _, _, hM, _, _, hland, hnorm, hclear, _⟩ := hn
    exact ⟨hM, hland, hnorm, hclear⟩
  · filter_upwards [htail] with n hn
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hw⟩ := hn
    exact hw
  · filter_upwards [htail] with n hn
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hs, _⟩ := hn
    exact hs

set_option maxHeartbeats 1200000 in
theorem firstEntryNoBad : HiDoubleSpec.firstEntryNoBad_type := by
  refine noBad_of_landings ?_ criticalFlightTransfer
  intro d hd f x H u b μ k phase σ aStar R kStar vStar a δ lam t D
    setup hμ hx havoid hleb hv _ ht hret hslack hdepth
  classical
  let : NeBot (freeFilter u) := u.val.neBot
  let Q := fun n => (HiTestsSpec.badFirstVisit f x H u b a n).untopD 0
  let units := fun n => HiTestsSpec.firstEntryUnit f x H u b n (D n) lam t R
  let bad := firstEntryBad f x H u b
  let r := fun n c => maxLevelRadius f H (b n) c
  have hQ (n : ℕ) : HiTestsSpec.badFirstVisit f x H u b a n = (Q n : WithTop ℕ) := by
    obtain ⟨j, hj⟩ := WithTop.ne_top_iff_exists.mp (hdepth n).2.1
    unfold Q
    rw [← hj]
    rfl
  have hQfirst (n : ℕ) :=
    (firstVisitTime_eq_coe (fun j => ∃ c ∈ bad,
      criticalCoordinateDistance c (ratIterate f j x) ≤ ENNReal.ofReal (a * r n c))
      (Q n)).mp (hQ n)
  have hearly : ∀ᶠ n in freeFilter u, ∃ j < Q n, ∃ p ∈ firstEntryGood f x H u b,
      criticalCoordinateDistance p (ratIterate f j x) ≤ ENNReal.ofReal (δ * units n p) := by
    by_contra h
    have hnone : ∀ᶠ n in freeFilter u, ¬ ∃ j < Q n, ∃ p ∈ firstEntryGood f x H u b,
        criticalCoordinateDistance p (ratIterate f j x) ≤ ENNReal.ofReal (δ * units n p) :=
      Ultrafilter.eventually_not.mpr h
    have hfin : bad.Finite := (active_finite hd f x).subset sdiff_subset
    obtain ⟨p, hp, hvisit⟩ := (Ultrafilter.eventually_exists_mem_iff (f := u.val) hfin).mp
      (Eventually.of_forall fun n => (hQfirst n).1)
    have hu (n : ℕ) : units n p = r n p := by
      change HiTestsSpec.firstEntryUnit f x H u b n (D n) lam t R p = _
      rw [HiTestsSpec.firstEntryUnit, ite_eq_left hp.1,
        HiTestsSpec.firstEntryCutoff, ite_eq_right hp.2, Nat.add_zero]
      rfl
    have ha : a < aStar * t p / 2 := by
      rw [ht.2.2 p hp, mul_one]
      linarith [hslack.1, hslack.2.1]
    obtain ⟨B, _, hW⟩ := prefixAtActive historyEntryWitness hd f x H u b μ k phase σ aStar R
      kStar vStar a δ lam t D setup hμ hx havoid hleb hv ht hret hslack p Q hp.1 a
      hslack.2.2.2.2.1.le ha (by
        filter_upwards [hvisit, hnone] with n hn hno
        refine ⟨(hQ n).ge, ?_, ?_, ?_⟩
        · change _ ≤ ENNReal.ofReal (a * units n p)
          rw [hu n]
          exact hn
        · intro j hj
          change ENNReal.ofReal (a * units n p) < _
          rw [hu n]
          exact lt_of_not_ge (fun hh => (hQfirst n).2 j hj ⟨p, hp, hh⟩)
        · intro j hj c hc
          exact lt_of_not_ge (fun hh => hno ⟨j, hj, c, hc, hh⟩))
    apply hp.2
    refine ⟨hp.1, B, ?_⟩
    filter_upwards [hW] with n hn
    obtain ⟨I, hI⟩ := hn.2.1
    have hw : WeakWitness f x p (units n p) B (Q n) I := hI.1
    rw [hu n] at hw
    exact ⟨Q n, I, hw⟩
  obtain ⟨p, q, L, z, w, γ, hp, hq, hz, he, hγ, hfirst⟩ :=
    landing_of_early_good hd f x H u b μ k phase σ aStar R a δ lam t D
      setup hx havoid ht hret hslack hdepth hearly
  obtain ⟨B, hB, hw⟩ := prefixAtActive historyEntryWitness hd f x H u b μ k phase σ aStar R
    kStar vStar a δ lam t D setup hμ hx havoid hleb hv ht hret hslack p L hp.1 δ le_rfl
    (by linarith [hslack.2.2.1, hslack.2.2.2.2.2 p hp.1])
    (hfirst.mono fun _ hn =>
      ⟨hn.2.1.le, hn.2.2.1, fun j hj => hn.2.2.2.1 j hj p hp, hn.2.2.2.1⟩)
  refine ⟨p, hp, ⟨q, z, w, γ, hq, hz, he, hγ, ?_⟩,
    ⟨B, hB, hw.mono fun _ hn => hn.2.2⟩, ⟨L, B, hB, hw.mono fun _ hn => hn.2.1⟩⟩
  filter_upwards [hfirst] with n hn
  obtain ⟨_, _, _, _, hM, _, _, hland, hnorm, hclear⟩ := hn
  exact ⟨hM, hland, hnorm, hclear⟩

end YeChenII

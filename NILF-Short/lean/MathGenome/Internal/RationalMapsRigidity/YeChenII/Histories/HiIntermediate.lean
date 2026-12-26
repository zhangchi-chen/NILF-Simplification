import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiIntermediate
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.TrEntry
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.Samehistory
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiWitnessScale
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiTests
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiOrbitAvoid
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiFirstVisit
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.TrEntry
open Filter Set Function
open scoped ENNReal Topology
open D12Complex (SphereCoordinate sphereCoordinate)

namespace YeChenII

open HiIntermediateSpec LimitSpec TrDefWitnessSpec HiLevelSequenceSpec HiTargetDefsSpec
open HistorySpec
open private sphericalDist_nonneg sphericalDist_le_half_pi from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.SphereMetric
open private entryAtLevel clearAtZero chart_coordinate_of_le
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiFirstVisit
open private uniformAdmissible_of_choices from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiWitnessScale

private theorem entry_coordinate_le {c y : S} {s : ℝ} (hs : 0 ≤ s) :
    criticalCoordinateDistance c y ≤ ENNReal.ofReal s ↔
      sphericalDist y c ≤ Real.arctan s := by
  have hnonneg := sphericalDist_nonneg y c
  have hhalf := sphericalDist_le_half_pi y c
  unfold criticalCoordinateDistance
  split_ifs with he
  · rw [he]
    simp [(Real.arctan_lt_pi_div_two s).not_ge]
  · have hlt := lt_of_le_of_ne hhalf he
    rw [ENNReal.ofReal_le_ofReal_iff hs, ← Real.arctan_le_arctan_iff,
      Real.arctan_tan (by linarith [Real.pi_pos]) hlt]

private theorem entry_chart_of_visit (k : SphereCoordinate) (v : UnitPhase)
    {p y : S} (hp : p ∈ (sphereCoordinate k).source) {r δ : ℝ} (hr : 0 < r) (hδ : 0 ≤ δ)
    (hy : criticalCoordinateDistance p y ≤ ENNReal.ofReal (δ * r)) :
    ∃ z : ℂ, A k v p r z = y ∧ ‖z‖ ≤ δ := by
  exact chart_coordinate_of_le k v hp hr hδ (by rwa [mul_comm])

private theorem entry_interpolate {d : ℕ} {f : Rat d} {xStar p : S}
    {r : ℕ → ℝ} {M : ℕ} {B c : ℝ} (hc : 0 < c) (hc₁ : c ≤ 1)
    (hpos : ∀ h, 0 < r h) (hstep : ∀ h, c * r h ≤ r (h + 1))
    (hw : ∀ h ≤ M, ∃ (L : ℕ) (I : S → S), WeakWitness f xStar p (r h) B L I)
    {v : ℝ} (hv₀ : r M ≤ v) (hv₁ : v ≤ r 0) :
    ∃ (L : ℕ) (I : S → S), WeakWitness f xStar p v (B / c) L I := by
  classical
  have hv := (hpos M).trans_le hv₀
  have ex : ∃ h, r h ≤ v := ⟨M, hv₀⟩
  let h := Nat.find ex
  have hh : h ≤ M := Nat.find_min' ex hv₀
  have hlow : c * v ≤ r h := by
    cases he : h with
    | zero =>
      exact (mul_le_of_le_one_left hv.le hc₁).trans hv₁
    | succ j =>
      have hj : j < Nat.find ex := by
        change j < h
        rw [he]
        exact Nat.lt_succ_self j
      exact (mul_le_mul_of_nonneg_left (lt_of_not_ge (Nat.find_min ex hj)).le hc.le).trans (hstep j)
  obtain ⟨L, I, hI⟩ := hw h hh
  refine ⟨L, I, weakWitnessMono (weakWitnessRescale hI hv) ?_⟩
  rw [div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ (by linarith [hI.2.2.2.2.1])
  apply max_le
  · exact ((div_le_one hv).2 (Nat.find_spec ex)).trans (one_le_inv₀ hc |>.2 hc₁)
  · apply (div_le_iff₀ (hpos h)).2
    rw [← div_eq_inv_mul]
    exact (le_div_iff₀ hc).2 (by simpa only [mul_comm] using hlow)


section
open DiskSpec RatdefsSpec DynSpec DegreeDefsSpec CoefficientSpec FieldsSpec MarkSpec
open HiActiveDefsSpec HiTwoDefsSpec HiTestsSpec

set_option maxHeartbeats 1200000 in
private theorem prefixAtActive (entry : TrEntrySpec.historyEntryWitness_type)
    {d : ℕ} (hd : 2 ≤ d) (f : Rat d) (x : S) (H : Fin 2 → Set S)
    (u : FreeUltrafilter) (b : ℕ → ℕ) (μ : SphereCoefficient univ)
    (k : S → SphereCoordinate) (phase : S → UnitPhase) (σ aStar R : ℝ)
    (kStar : SphereCoordinate) (aμ : ℂ) (a δ lam : ℝ) (t : S → ℝ) (D : ℕ → ℕ)
    (setup : IsFirstEntrySetup f x H b σ aStar R)
    (hμ : NormalizedJuliaField hd f μ) (hx : x ∈ juliaSet f)
    (havoid : ∀ j, ratIterate f j x ∉ criticalSet univ f.val)
    (hLeb : coefficientLebesgueValue kStar μ x aμ) (haμ : ‖aμ‖ = 1)
    (ht : IsFirstEntryTestSizes f x H u b μ k phase aStar t)
    (hretain : aStar / 2 < lam)
    (hslack : IsFirstEntrySlack f x aStar a δ t)
    (p : S) (L : ℕ → ℕ) (hp : p ∈ firstEntryGood f x H u b)
    (hfirst : ∀ᶠ n in freeFilter u,
      let s := HiTestsSpec.firstEntryUnit f x H u b n (D n) lam t R
      1 ≤ L n ∧ (L n : WithTop ℕ) < badFirstVisit f x H u b a n ∧
      HiTwoDefsSpec.criticalCoordinateDistance p (RatdefsSpec.ratIterate f (L n) x) ≤
        ENNReal.ofReal (δ * s p) ∧
      ∀ j < L n, ∀ c ∈ firstEntryGood f x H u b,
        ENNReal.ofReal (δ * s c) < HiTwoDefsSpec.criticalCoordinateDistance c (RatdefsSpec.ratIterate f j x)) :
    ∃ B : ℝ, 8 ≤ B ∧ ∀ᶠ n in freeFilter u,
      let M := firstEntryCutoff f x H u b n (D n) lam t p
      let s := HiTestsSpec.firstEntryUnit f x H u b n (D n) lam t R
      let r := fun h => HiTwoDefsSpec.maxLevelRadius f H (b n + h) p
      (∀ h ≤ M, ∃ (Lh : ℕ) (I : S → S), 1 ≤ Lh ∧ Lh ≤ L n ∧
        firstVisitTime (fun j => HiTwoDefsSpec.criticalCoordinateDistance p (RatdefsSpec.ratIterate f j x) ≤
          ENNReal.ofReal (δ * r h)) = (Lh : WithTop ℕ) ∧
        StrongWitness f x p (r h) (intermediateUnits f x H u b n (D n) lam t R p h) B Lh I) ∧
      (∃ I : S → S, StrongWitness f x p (s p) s B (L n) I) ∧
      ∀ v : ℝ, s p ≤ v → v ≤ HiTwoDefsSpec.maxLevelRadius f H (b n) p →
        ∃ (J : ℕ) (I : S → S), WeakWitness f x p v B J I := by
  classical
  have hH := setup.1
  have hb := setup.2.1
  have hsep := setup.2.2.1
  have hpP : p ∈ HiActiveDefsSpec.activeCriticalSet f x := hp.1
  have hδ := hslack.2.2.1
  have hδa := hslack.2.2.2.2.1
  have hδα : δ < min aStar (lam * t p) := by
    refine lt_min (by linarith [hslack.1, hslack.2.1]) ?_
    have hlo := mul_lt_mul_of_pos_right hretain (ht.2.1 p hp).1
    rw [div_mul_eq_mul_div] at hlo
    linarith [hslack.2.2.2.2.2 p hpP]
  obtain ⟨rpos, ranti, _, _⟩ := maxLevelRadius_properties f x H hH
  obtain ⟨_, ⟨c₀, hc₀, hstep⟩, _⟩ := ind_two f x H σ hH hsep
  let M := fun n => firstEntryCutoff f x H u b n (D n) lam t p
  let s := fun n => HiTestsSpec.firstEntryUnit f x H u b n (D n) lam t R
  let r := fun n h => HiTwoDefsSpec.maxLevelRadius f H (b n + h) p
  let units := fun n h => intermediateUnits f x H u b n (D n) lam t R p h
  have hr (n h : ℕ) : 0 < r n h := rpos p _
  have hrmono (n : ℕ) : Antitone (r n) := fun _ _ h => ranti p (Nat.add_le_add_left h _)
  have hsp (n : ℕ) : s n p = r n (M n) := by
    dsimp [s, r, M]
    unfold HiTestsSpec.firstEntryUnit
    rw [ite_eq_left (show p ∈ HiActiveDefsSpec.activeCriticalSet f x from hpP)]
  let visit := fun n h j =>
    HiTwoDefsSpec.criticalCoordinateDistance p (RatdefsSpec.ratIterate f j x) ≤ ENNReal.ofReal (δ * r n h)
  let time := fun n h => max 1 ((firstVisitTime (visit n h)).untopD 1)
  have hnozero : ∀ᶠ n in freeFilter u, ∀ h, ¬ visit n h 0 :=
    (clearAtZero hd u hH hb hx havoid hpP hδ).mono fun _ hn h => (hn h).not_ge
  have htimes : ∀ᶠ n in freeFilter u, ∀ h ≤ M n,
      1 ≤ time n h ∧ time n h ≤ L n ∧
      firstVisitTime (visit n h) = (time n h : WithTop ℕ) := by
    filter_upwards [hfirst, hnozero] with n hn hzero h hh
    obtain ⟨_, _, hvis, _⟩ := hn
    have hit : visit n h (L n) := hvis.trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        ((hsp n).le.trans (hrmono n hh)) hδ.le))
    let j := Nat.find (show ∃ j, visit n h j from ⟨L n, hit⟩)
    have hj : visit n h j := Nat.find_spec _
    have heq : firstVisitTime (visit n h) = (j : WithTop ℕ) :=
      (firstVisitTime_eq_coe _ _).2 ⟨hj, fun i hi => Nat.find_min _ hi⟩
    have hj₀ : 1 ≤ j := by
      by_contra! hjlt
      exact hzero h (by simpa [show j = 0 by omega] using hj)
    have htime : time n h = j := by
      change max 1 ((firstVisitTime (visit n h)).untopD 1) = j
      rw [heq]
      change max 1 j = j
      exact max_eq_right hj₀
    rw [htime]
    exact ⟨hj₀, Nat.find_min' _ hit, heq⟩
  have htimeM : ∀ᶠ n in freeFilter u, time n (M n) = L n := by
    filter_upwards [hfirst, htimes] with n hn htn
    obtain ⟨_, _, hv, hprev⟩ := hn
    have he : firstVisitTime (visit n (M n)) = (L n : WithTop ℕ) := by
      apply (firstVisitTime_eq_coe _ _).2
      exact ⟨by simpa only [visit, ← hsp n, s] using hv,
        fun j hj => not_le.mpr (by simpa only [visit, ← hsp n, s] using hprev j hj p hp)⟩
    exact WithTop.coe_injective ((htn _ le_rfl).2.2.symm.trans he)
  -- Apply the entry corollary to an arbitrary sequence of intermediate levels.
  have forChoice (h : ℕ → ℕ) (hh : ∀ n, h n ≤ M n) :
      ∃ B : ℝ, 8 ≤ B ∧ ∀ᶠ n in freeFilter u, ∃ I : S → S,
        StrongWitness f x p (r n (h n)) (units n (h n)) B (time n (h n)) I := by
    refine entryAtLevel entry hd u setup hμ hx havoid hLeb haμ lam t D hpP
      (k p) (phase p) (ht.1 p hpP) hδ hδ hδα h (fun n => time n (h n))
      hh (fun n => le_max_left ..) ?_
    filter_upwards [hfirst, htimes] with n hn htn
    have hfst := (firstVisitTime_eq_coe _ _).mp (htn _ (hh n)).2.2
    refine ⟨hfst.1, ?_⟩
    intro J hJ c hcP
    have hJL := hJ.trans_le (htn _ (hh n)).2.1
    obtain ⟨_, hQ, _, hprev⟩ := hn
    have hQJ : (J : WithTop ℕ) < badFirstVisit f x H u b a n :=
      (WithTop.coe_lt_coe.mpr hJL).trans hQ
    by_cases he : c = p
    · subst c
      rw [intermediateUnits, ite_eq_left (show p = p from rfl)]
      exact lt_of_not_ge (hfst.2 J hJ)
    · have heq : units n (h n) c = s n c := by simp [units, intermediateUnits, he, s]
      change ENNReal.ofReal (δ * units n (h n) c) < _
      rw [heq]
      by_cases hcG : c ∈ firstEntryGood f x H u b
      · exact hprev J hJL c hcG
      · have hcB : c ∈ firstEntryBad f x H u b := ⟨hcP, hcG⟩
        have hunit : s n c = HiTwoDefsSpec.maxLevelRadius f H (b n) c := by
          unfold s HiTestsSpec.firstEntryUnit
          rw [ite_eq_left hcB.1, HiTestsSpec.firstEntryCutoff, ite_eq_right hcB.2, Nat.add_zero]
        rw [hunit]
        refine (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right hδa.le (rpos c _).le)).trans_lt ?_
        apply lt_of_not_ge
        intro hv
        exact hQJ.not_ge (firstVisitTime_le_of_visit
          (show ∃ q ∈ firstEntryBad f x H u b,
            HiTwoDefsSpec.criticalCoordinateDistance q (RatdefsSpec.ratIterate f J x) ≤
              ENNReal.ofReal (a * HiTwoDefsSpec.maxLevelRadius f H (b n) q) from ⟨c, hcB, hv⟩))
  -- Maximize the least admissible constant while retaining the prescribed time.
  let choices := fun n => Finset.range (M n + 1)
  obtain ⟨B, hB, hW⟩ := uniformAdmissible_of_choices u choices
    (fun n h B => ∃ I, StrongWitness f x p (r n h) (units n h) B (time n h) I)
    (fun n => ⟨0, Finset.mem_range.2 (Nat.zero_lt_succ _)⟩)
    (fun n h B B' hBB' ⟨I, hI⟩ => ⟨I, strongWitnessMono hI hBB'⟩)
    (fun h hh => forChoice h (fun n => Nat.lt_succ_iff.mp (Finset.mem_range.mp (hh n))))
  let c := min c₀ 1
  have hc : 0 < c := lt_min hc₀ zero_lt_one
  have hc₁ : c ≤ 1 := min_le_right _ _
  have hB' : B ≤ B / c := by
    apply (le_div_iff₀ hc).2
    exact mul_le_of_le_one_right (by linarith) hc₁
  refine ⟨B / c, hB.trans hB', ?_⟩
  filter_upwards [htimes, htimeM, hW] with n htn hMn hWn
  have hW' (h : ℕ) (hh : h ≤ M n) :=
    hWn h (Finset.mem_range.2 (Nat.lt_succ_iff.mpr hh))
  refine ⟨?_, ?_, ?_⟩
  · intro h hh
    obtain ⟨I, hI⟩ := hW' h hh
    obtain ⟨h₀, h₁, ht⟩ := htn h hh
    exact ⟨_, I, h₀, h₁, ht, strongWitnessMono hI hB'⟩
  · obtain ⟨I, hI⟩ := hW' (M n) le_rfl
    have he : units n (M n) = s n := by
      funext z
      by_cases hz : z = p
      · subst z
        exact (show units n (M n) p = r n (M n) by simp [units, intermediateUnits, r]).trans
          (hsp n).symm
      · simp [units, intermediateUnits, hz, s]
    rw [he, ← hsp n, hMn] at hI
    exact ⟨I, strongWitnessMono hI hB'⟩
  · intro v hv₀ hv₁
    apply entry_interpolate hc hc₁ (hr n) _ _ ((hsp n).ge.trans hv₀)
      (by simpa [r] using hv₁)
    · intro h
      exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (hr n h).le).trans
        (by simpa only [r, Nat.add_assoc] using hstep p (b n + h))
    · intro h hh
      obtain ⟨I, hI⟩ := hW' h hh
      exact ⟨_, I, hI.1⟩

end

set_option maxHeartbeats 1200000 in
theorem firstEntryIntermediate_conditional :
    HiFirstVisitSpec.firstEntryFirstVisit_type → TrEntrySpec.historyEntryWitness_type →
      firstEntryIntermediate_type := by
  classical
  intro first entry d hd f x H u b μ k phase σ aStar R kStar aμ a δ lam t D
    setup hμ hx havoid hLeb haμ hbad ht hretain hslack hdepth
  obtain ⟨p, q, L, z, ϖ, γorbit, hp, hq, hz, hϖ, hγorbit, hfirst⟩ :=
    first hd f x H u b μ k phase σ aStar R kStar aμ a δ lam t D
      setup hμ hx havoid hLeb haμ hbad ht hretain hslack hdepth
  obtain ⟨B, hB, hW⟩ := prefixAtActive entry hd f x H u b μ k phase σ aStar R
    kStar aμ a δ lam t D setup hμ hx havoid hLeb haμ ht hretain.1 hslack p L hp
    (hfirst.mono fun _ hn => ⟨hn.1, hn.2.1, hn.2.2.1, hn.2.2.2.1⟩)
  refine ⟨p, q, L, z, ϖ, γorbit, B, hp, hq, hz, hϖ, hγorbit, hB, ?_⟩
  filter_upwards [hfirst, hW] with n hn hw
  obtain ⟨a₁,a₂,a₃,a₄,a₅,a₆,a₇,a₈,a₉,a₁₀⟩ := hn
  exact ⟨a₁,a₂,a₃,a₄,a₅,a₆,a₇,a₈,a₉,a₁₀,hw⟩

end YeChenII

theorem _root_.«YeChenII».«firstEntryIntermediate» : _root_.«YeChenII».«HiIntermediateSpec».«firstEntryIntermediate_type» :=
  @_root_.«YeChenII».«firstEntryIntermediate_conditional» (@_root_.«YeChenII».«firstEntryFirstVisit») (@_root_.«YeChenII».«historyEntryWitness»)

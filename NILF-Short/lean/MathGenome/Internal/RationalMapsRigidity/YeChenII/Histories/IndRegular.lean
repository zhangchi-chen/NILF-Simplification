import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.IndRegular
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiActiveReturn
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.TrFlight
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.Mark
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.Active
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.Samehistory
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiAngleTransport
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiActiveReturn
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiActiveScales
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.TrFlight
open Set Filter MeasureTheory
open scoped Topology ENNReal
open D12Complex (SphereCoordinate sphereCoordinate)

noncomputable section

namespace YeChenII

open HiActiveDefsSpec (activeCriticalSet inactiveCriticalSet orbitOmegaLimit)
open LimitSpec (FreeUltrafilter freeFilter)
open HistorySpec (HistoryCriticalPoint HistoryUnits historyLevel)
open HiTwoDefsSpec (twoLevelDomain)
open HiLevelSequenceSpec (LevelHistory LevelHistorySequence)
open HiFlightDataSpec (CriticalFlightSegment CriticalFlightData)
open FieldsSpec (NormalizedJuliaField)

local notation "S" => DiskSpec.S
local notation "A" => DiskSpec.A
local notation "disk" => DiskSpec.disk
local notation "sDist" => DiskSpec.sphericalDist
local notation "Rat" => RatdefsSpec.Rat
local notation "iter" => RatdefsSpec.ratIterate
local notation "Crit" => DegreeDefsSpec.criticalSet
local notation "R" => CoverdefsSpec.coveringRadius

open private localL1_unique from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.BaseTransport
open private localL1_mono from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiAngleTransport
open private entry_coordinate_le entry_chart_of_visit from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiIntermediate
open private bounded_coordinate_limit coordinate_clearance from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiFirstVisit
open private flightLebesguePoint_of_value from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiOnCircle
open private active_finite active_subset_julia max_radius_tendsto from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiTestChoices
open private active_profile point_witness exists_uniform_positive_lower_bound from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiActiveScales
open private angular_patches from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiActiveReturn
open private firstEntrySetup_of_twoLevels firstEntryGood_of_noBad from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.IndAll
open private mark_has_patches from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.Active

private theorem no_angular_of_constant {l : Filter ℕ} [l.NeBot] {F : ℕ → ℂ → ℂ}
    {w c : ℂ}
    (hconst : CoefficientSpec.CoefficientTendstoLocallyL1 l (fun _ => univ) F univ (fun _ => c)) :
    ¬ AngularSpec.AngularSingularity l (fun _ => univ) F w := by
  rintro ⟨r, hr, τ, ν, hτ, hunit, _, hν, hlim⟩
  have he : (fun _ : ℂ => c) =ᵐ[DiskSpec.planeArea.restrict (disk w r)] (ν : ℂ → ℂ) :=
    localL1_unique (M := .plane) (D := disk w r) Metric.isOpen_ball
      (localL1_mono hconst (subset_univ _)) hlim (Eventually.of_forall fun _ => EventuallyEq.rfl)
  have he' : (fun _ : ℂ => c) =ᵐ[DiskSpec.planeArea.restrict (disk w r \ {w})]
      (ν : ℂ → ℂ) := ae_restrict_of_ae_restrict_of_subset sdiff_subset he
  exact angularPhase_noContinuousRepresentative hr hτ hunit
    ⟨fun _ => c, continuousOn_const, Filter.EventuallyEq.trans he' hν⟩

open HiTwoDefsSpec (criticalCoordinateDistance)

-- Start at the critical value. Inactive points stay outside the chosen neighborhood.
private theorem firstEntry_exists {d : ℕ} {f : Rat d} {x p : S}
    {r : S → ℝ} {β : ℝ} (hβ : 0 < β) (hr : ∀ c, 0 < r c)
    (hfin : (activeCriticalSet f x).Finite) {δ : ℝ} (hδ : 0 < δ)
    (hinactive : ∀ j c, c ∈ inactiveCriticalSet f x → δ ≤ sDist (iter f j p) c)
    (hclose : ∀ ε > (0 : ℝ), ∃ (j : ℕ) (c : S), c ∈ Crit univ f.val ∧
      sDist (iter f j (f.val p)) c < ε) :
    ∃ M : ℕ, 0 < M ∧
      (∃ c ∈ activeCriticalSet f x, criticalCoordinateDistance c (iter f M p) ≤ ENNReal.ofReal (β * r c)) ∧
      ∀ j, 0 < j → j < M → ∀ c ∈ activeCriticalSet f x,
        ENNReal.ofReal (β * r c) < criticalCoordinateDistance c (iter f j p) := by
  classical
  let hit := fun j => 0 < j ∧ ∃ c ∈ activeCriticalSet f x,
    criticalCoordinateDistance c (iter f j p) ≤ ENNReal.ofReal (β * r c)
  have hex : ∃ j, hit j := by
    obtain ⟨ε, hε, he⟩ := exists_uniform_positive_lower_bound hfin (fun c => Real.arctan (β * r c))
      (fun c => Real.arctan_pos.mpr (mul_pos hβ (hr c)))
    obtain ⟨j, c, hc, hlt⟩ := hclose (min ε δ) (lt_min hε hδ)
    have hj : iter f (j + 1) p = iter f j (f.val p) := Function.iterate_succ_apply f.val j p
    rw [← hj] at hlt
    have hc' : c ∈ activeCriticalSet f x := by
      by_contra h
      exact (not_lt_of_ge (hinactive (j+1) c ⟨hc, h⟩)) (hlt.trans_le (min_le_right _ _))
    refine ⟨j+1, Nat.succ_pos _, c, hc', ?_⟩
    exact (entry_coordinate_le (mul_nonneg hβ.le (hr c).le)).2
      (hlt.le.trans ((min_le_left _ _).trans (he c hc')))
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, ?_⟩
  intro j hj hlt c hc
  exact lt_of_not_ge fun h => Nat.find_min hex hlt ⟨hj, c, hc, h⟩

set_option maxHeartbeats 1200000 in
private theorem regular_of_small (transfer : TrFlightSpec.criticalFlightTransfer_type)
    (small : ∀ {d : ℕ} (hd : 2 ≤ d) (f : Rat d) (μ : CoefficientSpec.SphereCoefficient univ)
      (x : S) (H : Fin 2 → Set S), NormalizedJuliaField hd f μ → μ ≠ 0 →
      (¬ ∃ (U : Set S) (ν : CoefficientSpec.SphereCoefficient U), U.Nonempty ∧
        CoefficientSpec.SphereCoefficientRegular ν ∧
        (μ : S → ℂ) =ᵐ[DiskSpec.sphericalArea.restrict U] (ν : S → ℂ)) →
      x ∈ DynSpec.juliaSet f → MarkSpec.coefficientLebesgueValue .finite μ x (μ x) → ‖μ x‖ = 1 →
      (∀ j, iter f j x ∉ Crit univ f.val ∧ ¬ DynSpec.IsPeriodic f (iter f j x)) →
      HiTwoDefsSpec.IsTwoLevelSystem f x H → ∀ p ∈ activeCriticalSet f x,
        ∃ B ε : ℝ, 8 ≤ B ∧ 0 < ε ∧ ∀ s : ℝ, 0 < s → s < ε →
          ∃ L I, TrDefWitnessSpec.WeakWitness f x p s B L I) :
    IndRegularSpec.regularJuliaField_type := by
  classical
  intro d hd f μ hμ hnz
  by_contra hnoreg
  obtain ⟨x, hxJ, hunit, hmark, havoid⟩ := existsJuliaLebesgueMark hd f μ hμ hnz
  have hdisj : Disjoint (DynSpec.forwardOrbit f x) (Crit univ f.val) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨n, rfl⟩ hc
    exact (havoid n).1 hc
  obtain ⟨_, hforw, hKJ, δ, hδ, hfar, hinactive⟩ := orbitAvoid hd f x hxJ hdisj
  obtain ⟨H, hH⟩ := exists_twoLevelSystem f hd x
  obtain ⟨σ, hσ⟩ := exists_twoLevelSeparation f x H hH
  obtain ⟨hpos, hanti, ⟨B, hB, hbound⟩, _⟩ := maxLevelRadius_properties f x H hH
  obtain ⟨_, _, ⟨a, lower, upper, ha, hlower, hupper, hdisk⟩⟩ := ind_two f x H σ hH hσ
  obtain ⟨ath, C, hath, hC, hhistory⟩ := samehistory f x H σ hH hσ
  obtain ⟨thick, _, decay, _⟩ := samehistory_uniform f x H hH
  have profile (c : S) (hc : c ∈ activeCriticalSet f x) :=
    active_profile (p := c) hμ hmark hunit (small hd f μ x H hμ hnz hnoreg hxJ hmark hunit havoid hH c hc)
  have hscales (c : S) (hc : c ∈ activeCriticalSet f x) := (profile c hc).1
  have hAJ : activeCriticalSet f x ⊆ DynSpec.juliaSet f := fun _ hc => hKJ hc.1
  obtain ⟨z, hz, hpch, hback⟩ :
      ∃ z ∈ DynSpec.juliaSet f, IndAccessSpec.HasPatchesAtEveryScale μ z ∧
        ∀ j c, c ∈ Crit univ f.val → sDist (iter f j z) c < δ →
          ∃ p ∈ activeCriticalSet f x, z = f.val p := by
    by_cases ha : (activeCriticalSet f x).Nonempty
    · obtain ⟨p, hp⟩ := ha
      exact ⟨f.val p, hKJ (hforw hp.1), angular_patches (profile p hp).2,
        fun _ _ _ _ => ⟨p, hp, rfl⟩⟩
    · refine ⟨x, hxJ, mark_has_patches hμ.2 hmark hunit, ?_⟩
      intro j c hc hlt
      exact ((hfar j c ⟨hc, fun hv => ha ⟨c, hv⟩⟩).not_gt hlt).elim
  have hclose := inductionAccess f hd μ hμ hnz hnoreg z hz hpch
  obtain ⟨j₀, c₀, hc₀, hlt₀⟩ := hclose δ hδ
  obtain ⟨p, hp, rfl⟩ := hback j₀ c₀ hc₀ hlt₀
  have hpJ := hAJ hp
  let β := min (a / 2) (ath / 2)
  let α := 3 * a / 4
  have hβ : 0 < β := lt_min (by positivity) (by positivity)
  have hβa : β ≤ a / 2 := min_le_left _ _
  have hβath : β ≤ ath / 2 := min_le_right _ _
  have hβα : β < α := by dsimp [α]; linarith
  have hαa : α ≤ a := by dsimp [α]; linarith
  let r := HiTwoDefsSpec.maxLevelRadius f H
  have hr : ∀ n c, 0 < r n c := fun n c => hpos c n
  have hfin := active_finite hd f x
  have first (n : ℕ) := firstEntry_exists hβ (hr n) hfin hδ (hinactive p hp) hclose
  choose M hM landing earlier using first
  choose qn hqn hhit using landing
  choose i hi using fun n : ℕ => hσ.2 (qn n) n
  let k := DegreeDefsSpec.degreeCoordinate
  have hk (c : S) : c ∈ (sphereCoordinate (k c)).source := Germs.chart_valid .sphere c
  let phase : DiskSpec.UnitPhase := ⟨1, norm_one⟩
  have coord_exists (n : ℕ) :=
    entry_chart_of_visit (k (qn n)) phase (hk _) (hr n (qn n)) hβ.le (hhit n)
  choose Z hZe hZn using coord_exists
  have hland (n : ℕ) :
      iter f (M n) p ∈ A (k (qn n)) phase (qn n) (r n (qn n)) ''
        Metric.closedBall (0 : ℂ) (4 * ath) := by
    refine ⟨Z n, ?_, hZe n⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith [hZn n]
  have histories (n : ℕ) := hhistory _ n (i n) (hi n) _ phase (hk _) (M n) p (hland n)
  -- The same system chosen at the landing is used at every level of this flight.
  let levelsAt (n : ℕ) : LevelHistory f :=
    { seed := H (i n)
      admissible := (hH.2 (i n)).1
      base := n
      length := M n
      length_pos := hM n
      source := p
      source_mem_julia := hpJ
      source_mem_level := by
        have h := (histories n).1 (M n) le_rfl
        rw [Nat.sub_self] at h
        exact h }
  let u : FreeUltrafilter := ⟨Ultrafilter.of atTop, Ultrafilter.of_le _⟩
  have : (freeFilter u).NeBot := u.val.neBot
  let levels : LevelHistorySequence f u :=
    { history := levelsAt
      base_tendsto := tendsto_id'.mpr u.property
      uniform_thickness := by
        obtain ⟨⟨t, ht, trip⟩, l, h, hl, hh, comp⟩ := thick
        have hsub : range (fun j : ℕ × ℕ => LeveldefsSpec.levelDomain f (levelsAt j.1).seed j.2) ⊆
            range (fun j : Fin 2 × ℕ => twoLevelDomain f H j.1 j.2) := by
          rintro U ⟨⟨n, j⟩, rfl⟩
          exact ⟨(i n, j), rfl⟩
        exact ⟨⟨t, ht, fun U hU => trip U (hsub hU)⟩, l, h, hl, hh,
          fun U hU => comp U (hsub hU)⟩
      uniform_decay := by
        intro ε hε
        obtain ⟨N, hN⟩ := decay ε hε
        exact ⟨N, fun n j hj z hz => hN (i n) j hj z hz⟩ }
  -- Fix the target on a large set before taking the limit in its charts.
  obtain ⟨q, hq, hqeq⟩ := (Ultrafilter.eventually_exists_mem_iff (f := u.val)
    (P := fun q n => qn n = q) hfin).mp (Eventually.of_forall fun n => ⟨qn n, hqn n, rfl⟩)
  have hqeq' : ∀ᶠ n in freeFilter u, qn n = q := hqeq
  have hqJ := hAJ hq
  obtain ⟨w, hw, hW⟩ := bounded_coordinate_limit u β (Eventually.of_forall hZn)
  have hwα : w ∈ disk 0 α := Metric.mem_ball.mpr (by rw [dist_zero_right]; exact hw.trans_lt hβα)
  let segment : CriticalFlightSegment f u :=
    { levels := levels
      p := ⟨p, hp.2⟩
      q := ⟨q, hq.2⟩
      p_julia := hpJ
      q_julia := hqJ
      critical_source := Eventually.of_forall fun _ => rfl }
  let units (n : ℕ) : HistoryUnits f := fun c =>
    if c.val ∈ activeCriticalSet f x then ⟨r n c.val, hr _ _⟩ else ⟨B, hB⟩
  have hlate : HiLevelSequenceSpec.HasTransferCutoffs levels (fun _ _ => 0) units := by
    refine ⟨B, hB, Eventually.of_forall fun n => ⟨?_, ?_⟩⟩
    · intro c
      by_cases hc : c.val ∈ activeCriticalSet f x
      · simpa [units, hc, r] using hbound c.val n
      · simp [units, hc]
    · intro c j hj
      have hj0 : j = 0 := by
        change (0 : ℕ∞) = (j : ℕ∞) at hj
        exact_mod_cast hj.symm
      subst j
      have hrad : R ((levels.history n).level 0) c.val ≤ r n c.val := by
        change R (historyLevel f (H (i n)) n 0) c.val ≤ r n c.val
        exact (histories n).2.2.2 0 c.val
      by_cases hc : c.val ∈ activeCriticalSet f x
      · simpa [units, hc] using hrad
      · simpa [units, hc] using hrad.trans (hbound c.val n)
  obtain ⟨κ, hκ, hκclear⟩ := coordinate_clearance (β * B) (mul_pos hβ hB)
  have hclear : ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ n in freeFilter u, ∀ j : ℕ,
      1 ≤ j → j < segment.length n → ∀ c : HistoryCriticalPoint f,
        γ * (units n c).val ≤ sDist (iter f j p) c.val := by
    refine ⟨min (κ * β) (δ / B), lt_min (by positivity) (by positivity),
      Eventually.of_forall fun n j hj hjM c => ?_⟩
    by_cases hc : c.val ∈ activeCriticalSet f x
    · simp only [units, hc, ite_true]
      calc
        _ ≤ (κ * β) * r n c.val := mul_le_mul_of_nonneg_right (min_le_left _ _) (hr _ _).le
        _ ≤ _ := by
          rw [mul_assoc]
          exact hκclear _ (mul_nonneg hβ.le (hr _ _).le)
            (mul_le_mul_of_nonneg_left (hbound c.val n) hβ.le) _ _ (earlier n j hj hjM c.val hc)
    · have hd := hinactive p hp j c.val ⟨c.property, hc⟩
      simp only [units, hc, ite_false]
      calc
        _ ≤ (δ / B) * B := mul_le_mul_of_nonneg_right (min_le_right _ _) hB.le
        _ = δ := by field_simp
        _ ≤ _ := hd
  have htarget : HiTargetDefsSpec.HasTransferTarget levels (k q) phase q (fun n => r n q) α := by
    refine ⟨lower, upper, ?_⟩
    filter_upwards [hqeq'] with n he
    have hsep := hi n
    rw [he] at hsep
    have hall := hdisk q n (i n) hsep (k q) phase (hk q)
    have hsmall : A (k q) phase q (r n q) '' Metric.closedBall (0 : ℂ) (4 * α) ⊆
        A (k q) phase q (r n q) '' Metric.closedBall (0 : ℂ) (4 * a) :=
      image_mono (Metric.closedBall_subset_closedBall (by linarith))
    have hcenter : q ∈ A (k q) phase q (r n q) '' Metric.closedBall (0 : ℂ) (4 * a) := by
      refine ⟨0, Metric.mem_closedBall_self (by positivity), ?_⟩
      simpa only [DiskSpec.A, mul_zero] using rotationAt_center (k q) phase q (hk q)
    have hqcmp := hall q hcenter
    exact ⟨hq.2, hqJ, hk q, hr n q, by dsimp [α]; positivity, hlower, hupper,
      hqcmp.2.1, hqcmp.2.2.1, fun z hz => (hall z (hsmall hz)).1,
      fun z hz => ⟨(hall z (hsmall hz)).2.1, (hall z (hsmall hz)).2.2.1⟩⟩
  have hsource_pos (n : ℕ) : 0 < segment.sourceRadius n :=
    (mul_pos hC (hr _ _)).trans_le (histories n).2.2.1
  have hlim (z : S) (hz : z ∈ DynSpec.juliaSet f) :
      Tendsto (fun n => r n z) (freeFilter u) (𝓝 0) :=
    (max_radius_tendsto hH hz (b := id) tendsto_id).mono_left u.property
  have hsource_lim : Tendsto segment.sourceRadius (freeFilter u) (𝓝 0) :=
    tendsto_const_nhds.squeeze' (hlim p hpJ) (Eventually.of_forall fun n => (hsource_pos n).le)
      (Eventually.of_forall fun n =>
        ((histories n).2.2.2 (M n) p).trans (hanti p (Nat.le_add_right n _)))
  have hq_lim := hlim q hqJ
  let flight : CriticalFlightData f u :=
    { toCriticalFlightSegment := segment
      degree_ge_two := hd
      μ := μ
      normalized := hμ
      xStar := x
      xStar_lebesgue := flightLebesguePoint_of_value hμ.2 hmark hunit
      pCoord := k p
      pPhase := phase
      p_in_chart := hk p
      qCoord := k q
      qPhase := phase
      r := fun n => r n q
      α₀ := α
      cutoffs := fun _ _ => 0
      units := units
      target := htarget
      late := hlate
      early := Eventually.of_forall fun n c j hj hlt => (not_lt_of_ge (zero_le : (0 : ℕ∞) ≤ (j : ℕ∞)) hlt).elim
      landingCoords := Z
      varpi := w
      varpi_mem := hwα
      landing_eq := hqeq'.mono fun n hn => by
        change A (k q) phase q (r n q) (Z n) = iter f (M n) p
        simpa only [hn] using hZe n
      landing_tendsto := hW
      intermediate_clearance := hclear
      witnessPrefix := none
      source_case := (hscales p hp).2 u (k p) phase _ (hk p)
        (Eventually.of_forall hsource_pos) hsource_lim }
  obtain ⟨_, hang, _, _⟩ := transfer flight
  obtain ⟨ω, hconst⟩ := (hscales q hq).2 u (k q) phase _ (hk q)
    (Eventually.of_forall fun n => hr n q) hq_lim
  exact no_angular_of_constant hconst hang

theorem regularJuliaField_conditional :
    HiActiveReturnSpec.hi_active_return_type →
    HiActiveScalesSpec.hi_active_scales_type →
    TrFlightSpec.criticalFlightTransfer_type →
    IndRegularSpec.regularJuliaField_type := by
  intro _ scales transfer
  apply regular_of_small transfer
  intro d hd f μ x H hμ hnz hnoreg hx hm hv horb hH p hp
  obtain ⟨⟨B, ε, hB, hε, hw⟩, _⟩ := scales hd f μ x .finite (μ x) H hμ hnz hnoreg hx hm hv horb hH
  exact ⟨B, ε, hB, hε, hw p hp⟩

theorem regularJuliaField : IndRegularSpec.regularJuliaField_type := by
  apply regular_of_small criticalFlightTransfer
  intro d hd f μ x H hμ _ _ hx hm hv horb hH p hp
  apply point_witness hH (active_subset_julia hd f x hx (fun j => (horb j).1) hp)
  intro u b hb
  obtain ⟨_, _, _, setup⟩ := firstEntrySetup_of_twoLevels f x H hH
  exact firstEntryGood_of_noBad firstEntryNoBad hd f x H u b μ .finite (μ x)
    (setup b hb) hμ hx (fun j => (horb j).1) hm hv hp

end YeChenII

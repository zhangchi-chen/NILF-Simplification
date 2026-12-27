import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiEnergyContacts
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiEnergyData
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.RbPair
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

open Set Filter MeasureTheory D12Complex
open scoped Topology

noncomputable section

namespace YeChenII

open private sphericalSpace sphericalSpace_dist from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Normal
open private boundary_pos hyperbolic_of_triple from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Thickness
open private disk_eq_ball from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.GreenDecay
open private thick_boundaryVanishingGreen tendsto_greenDifference
  greenDifference_pair_core submean_zero_extension from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.RbPair

open private greenCharge_exists_and_converges
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.ChargeLimit
open private sphere_locallyConnected from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Harmonic

attribute [local instance] sphericalSpace
open HiEnergyContactsSpec

private theorem greenDifference_eq_zero_off {X Y : Set S} {z y : S}
    (hYX : Y ⊆ X) (hz : z ∈ Y) (hy : y ∉ X) :
    greenDifference X Y z y = 0 := by
  have hne : y ≠ z := by
    rintro rfl
    exact hy (hYX hz)
  rw [greenDifference_of_ne X Y hne,
    sphereGreen_eq_zero (fun h => hy (connectedComponentIn_subset X z h.1)),
    sphereGreen_eq_zero (fun h => hy (hYX (connectedComponentIn_subset Y z h.1))),
    sub_zero]

private theorem harmonicMeasure_ae_frontier {X : Set S} {z : S}
    (hX : HasBoundaryVanishingGreen X z) :
    ∀ᵐ p ∂harmonicMeasure X z, p ∈ frontier (connectedComponentIn X z) := by
  have h := (greenCharge_exists_and_converges (M := 0) hX le_rfl).1.2.1
  rw [greenSuperlevel_zero X z hX.1] at h
  exact ae_iff.mpr h

private theorem sphericalDisk_boundaryVanishing_regularPart (a : S) {r : ℝ}
    (hr : 0 < r) (hr' : r < Real.pi / 2) :
    HasBoundaryVanishingGreen (sphericalDisk a r) a ∧
      Tendsto (fun y => sphereGreen (sphericalDisk a r) a y +
        Real.log (sphericalDist a y)) (𝓝[≠] a) (𝓝 (Real.log (Real.tan r))) := by
  let B := sphericalDisk a r
  obtain ⟨hG, hformula⟩ := sphericalDiskGreen a r hr hr'
  have hdist (x : S) : sphericalDist a x = dist x a := by
    exact (sphericalSpace_dist a x).symm.trans (dist_comm a x)
  have hd : Continuous (sphericalDist a) := by
    convert (continuous_id.dist continuous_const : Continuous fun x : S => dist x a) using 1
    exact funext hdist
  have htan := Real.tan_pos_of_pos_of_lt_pi_div_two hr hr'
  have hB : IsOpen B := by rw [show B = Metric.ball a r from disk_eq_ball a r]; exact Metric.isOpen_ball
  have ha : a ∈ B := by rw [show B = Metric.ball a r from disk_eq_ball a r]; exact Metric.mem_ball_self hr
  refine ⟨⟨hG, ?_⟩, ?_⟩
  · intro y hy
    have hne : y ≠ a := hy
    have hne' : 0 < sphericalDist a y := by
      rw [hdist]
      exact dist_pos.mpr hne
    -- Clamping the distance at r makes the exterior value exactly log 1.
    let t (x : S) := min (sphericalDist a x) r
    have ht : Continuous t := hd.min continuous_const
    have ht0 : 0 < t y := lt_min hne' hr
    have htπ : t y < Real.pi / 2 := lt_of_le_of_lt (min_le_right _ _) hr'
    have hty := Real.tan_pos_of_pos_of_lt_pi_div_two ht0 htπ
    have hcos := (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], htπ⟩).ne'
    have heq : EqOn (sphereGreen B a) (fun q => Real.log (Real.tan r / Real.tan (t q))) {a}ᶜ := by
      intro q hq
      change sphereGreen B a q = Real.log (Real.tan r / Real.tan (t q))
      by_cases hqB : q ∈ B
      · simpa only [t, min_eq_left (show sphericalDist a q < r from hqB).le]
          using hformula q ⟨hqB, hq⟩
      · have he : t q = r := min_eq_right (le_of_not_gt hqB)
        rw [sphereGreen_eq_zero (fun h => hqB (connectedComponentIn_subset B a h.1)),
          he, div_self htan.ne', Real.log_one]
    exact (((continuousAt_const.div
      ((Real.continuousAt_tan.mpr hcos).comp ht.continuousAt) hty.ne').log
      (div_ne_zero htan.ne' hty.ne')).continuousWithinAt).congr heq (heq hy)
  · have hdt : Tendsto (sphericalDist a) (𝓝[≠] a) (𝓝[≠] (0 : ℝ)) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨?_, ?_⟩
      · simpa only [hdist a, dist_self] using hd.continuousAt.tendsto.mono_left
          (nhdsWithin_le_nhds : 𝓝[≠] a ≤ 𝓝 a)
      · filter_upwards [self_mem_nhdsWithin (a := a) (s := {a}ᶜ)] with q hq
        exact (ne_of_gt (show 0 < sphericalDist a q by rw [hdist]; exact dist_pos.mpr hq))
    have hlim := (Real.tendsto_tan_div_nhdsNE_zero.comp hdt)
    have hl := (tendsto_const_nhds (x := Real.log (Real.tan r))).sub
      (hlim.log (show (1 : ℝ) ≠ 0 by norm_num))
    apply (show Tendsto (fun y => Real.log (Real.tan r) -
        Real.log (Real.tan (sphericalDist a y) / sphericalDist a y))
        (𝓝[≠] a) (𝓝 (Real.log (Real.tan r))) by simpa using hl).congr'
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hB.mem_nhds ha), self_mem_nhdsWithin] with y hy hyne
    have hdy : 0 < sphericalDist a y := by rw [hdist]; exact dist_pos.mpr hyne
    have hty := Real.tan_pos_of_pos_of_lt_pi_div_two hdy
      ((show sphericalDist a y < r from hy).trans hr')
    have hfy : sphereGreen (sphericalDisk a r) a y =
        Real.log (Real.tan r / Real.tan (sphericalDist a y)) := hformula y ⟨hy, hyne⟩
    rw [hfy, Real.log_div htan.ne' hty.ne',
      Real.log_div hty.ne' hdy.ne']
    ring

open private boundary_lt_half_pi from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.GreenBounds
open private le_boundary from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Thickness
open private cover_has_preimage cover_maps from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.KernelSeries
open private spherical_disk_cover from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Potential

private theorem ball_radius_lt_half_pi {X : Set S} {a : S} {r : ℝ} {σ : ℝ}
    (hσ : 0 < σ)
    (ht : ∃ x ∈ Xᶜ, ∃ y ∈ Xᶜ, ∃ z ∈ Xᶜ,
      σ ≤ sphericalDist x y ∧ σ ≤ sphericalDist x z ∧ σ ≤ sphericalDist y z)
    (hsub : sphericalDisk a r ⊆ X) : r < Real.pi / 2 := by
  obtain ⟨x, hx, y, hy, _, _, hxy, _, _⟩ := ht
  have hne : x ≠ y := by
    rintro rfl
    rw [← sphericalSpace_dist, dist_self] at hxy
    exact hσ.not_ge hxy
  refine lt_of_le_of_lt ?_ (boundary_lt_half_pi (x := a) hx hy hne)
  exact le_boundary ⟨x, hx⟩ fun p hp => le_of_not_gt fun h => hp (hsub h)

private theorem sphericalDisk_connected (a : S) {r : ℝ} (hr : 0 < r)
    (hr' : r < Real.pi / 2) : IsConnected (sphericalDisk a r) := by
  obtain ⟨p, hp, _, _, _⟩ := spherical_disk_cover a hr hr'
  have he : p '' unitDisk = sphericalDisk a r :=
    subset_antisymm (fun _ ⟨v, hv, h⟩ => h ▸ cover_maps hp hv)
      (fun y hy => cover_has_preimage hp hy)
  rw [← he]
  exact ((convex_ball (0 : ℂ) 1).isConnected ⟨0, Metric.mem_ball_self one_pos⟩).image p
    (fun z hz => (hp.1.2 z hz).1.continuousWithinAt)

private theorem innerBall_pair {X : Set S} {a : S} {r : ℝ}
    (hX : HasBoundaryVanishingGreen X a) (hH : CoverdefsSpec.IsHyperbolic X)
    (hr : 0 < r) (hr' : r < Real.pi / 2) (hsub : sphericalDisk a r ⊆ X)
    (hreg : Tendsto (fun y => sphereGreen X a y + Real.log (sphericalDist a y))
      (𝓝[≠] a) (𝓝 (greenRegularPart X a))) :
    let A := sphericalDisk a r
    let u := greenDifference X A a
    (∀ y, 0 ≤ u y) ∧ HasFiniteDirichletEnergy u ∧
      dirichletEnergy u = greenRegularPart X a - Real.log (Real.tan r) ∧
      (∀ v : S → ℝ, HasFiniteDirichletEnergy v →
        dirichletPairing u v =
          (∫ y, v y ∂harmonicMeasure A a) - ∫ y, v y ∂harmonicMeasure X a) ∧
      (∀ᵐ y ∂harmonicMeasure A a, y ∈ frontier A) := by
  let A := sphericalDisk a r
  have hA : IsOpen A := by rw [show A = Metric.ball a r from disk_eq_ball a r]; exact Metric.isOpen_ball
  have ha : a ∈ A := by rw [show A = Metric.ball a r from disk_eq_ball a r]; exact Metric.mem_ball_self hr
  obtain ⟨hG, hlim⟩ := sphericalDisk_boundaryVanishing_regularPart a hr hr'
  have hpart := greenRegularPart_eq_of_tendsto hG.1 hlim
  have hmono := (sphereGreenMonotoneOfAmbient hA hH hsub ha hX.1).2
  obtain ⟨_, hn, _, he, _, henergy, hpole, ht⟩ :=
    greenDifference_pair_core hX hG hsub ha
      (tendsto_greenDifference hreg (hpart.symm ▸ hlim)) hmono
  refine ⟨hn, he, henergy.trans (hpole.trans (congrArg _ hpart)), ht, ?_⟩
  simpa only [(sphericalDisk_connected a hr hr').2.connectedComponentIn ha]
    using harmonicMeasure_ae_frontier hG


private theorem positive_pair_hits_inner_frontier {X Y A B : Set S} {z w : S}
    (hBY : B ⊆ Y) (hw : w ∈ B)
    (hv : ∀ y, 0 ≤ greenDifference Y B w y)
    (he : HasFiniteDirichletEnergy (greenDifference Y B w))
    (ht : ∀ v : S → ℝ, HasFiniteDirichletEnergy v →
      dirichletPairing (greenDifference X A z) v =
        (∫ y, v y ∂harmonicMeasure A z) - ∫ y, v y ∂harmonicMeasure X z)
    (hfront : ∀ᵐ y ∂harmonicMeasure A z, y ∈ frontier A)
    (hpos : 0 < dirichletPairing (greenDifference X A z) (greenDifference Y B w)) :
    (frontier A ∩ Y).Nonempty := by
  by_contra hcontact
  rw [ht _ he] at hpos
  have hz : (∫ y, greenDifference Y B w y ∂harmonicMeasure A z) = 0 := by
    calc
      _ = ∫ _ : S, (0 : ℝ) ∂harmonicMeasure A z :=
        integral_congr_ae (hfront.mono fun y hy =>
          greenDifference_eq_zero_off hBY hw fun hyY => hcontact ⟨y, hy, hyY⟩)
      _ = 0 := integral_zero _ _
  rw [hz] at hpos
  exact (not_lt_of_ge (sub_nonpos.mpr (integral_nonneg hv))) hpos

theorem markedInnerBall_energy_contacts : markedInnerBall_energy_contacts_type := by
  intro 𝒰 hthick b α hb hα
  obtain ⟨K, hK, hparts⟩ := uniformlyThick_greenRegularPart hthick
  obtain ⟨σ, hσ, htrip⟩ := hthick.1
  let C := max 0 (max (K - Real.log (α * b)) (K - Real.log α))
  refine ⟨C, le_max_left _ _, ?_⟩
  intro d b₀ hmarked hdomains hrat hballs
  have hYsub (i : ℤ) : d.Y i ⊆ d.D i := fun _ h =>
    (connectedComponentIn_subset _ _ h).1
  have hzi (i : ℤ) (hi : i ∈ d.indices) : d.z i ∈ d.Y i :=
    mem_connectedComponentIn (hmarked.2 i hi).2.2.2
  have hAi (i : ℤ) (hi : i ∈ d.indices) : d.A α i ⊆ d.Y i :=
    subset_closure.trans (hballs.2 i hi).2
  have hradius {U : Set S} (hU : U ∈ 𝒰) {z : S} (hz : z ∈ U) :
      0 < CoverdefsSpec.coveringRadius U z := by
    obtain ⟨l, k, hl, hk, hcmp⟩ := hthick.2
    obtain ⟨p, hp, _⟩ := htrip U hU
    have hδ : 0 < CoverdefsSpec.boundaryDistance U z := boundary_pos (hcmp U hU).1 ⟨p, hp⟩ hz
    exact pos_of_mul_pos_right (hδ.trans_le ((hcmp U hU).2 z hz).2) hk.le
  have hYpos (i : ℤ) (hi : i ∈ d.indices) :
      0 < CoverdefsSpec.coveringRadius (d.Y i) (d.z i) :=
    hradius (hdomains.2.2 i hi).2 (hzi i hi)
  have hApos (i : ℤ) (hi : i ∈ d.indices) : d.z i ∈ d.A α i := by
    change d.z i ∈ DiskSpec.sphericalDisk (d.z i) _
    rw [disk_eq_ball]
    exact Metric.mem_ball_self (mul_pos hα (hYpos i hi))
  have hpair (i : ℤ) (hi : i ∈ d.indices) (X : Set S) (hX : X ∈ 𝒰)
      (hAX : d.A α i ⊆ X) :
      let u := greenDifference X (d.A α i) (d.z i)
      (∀ y, 0 ≤ u y) ∧ HasFiniteDirichletEnergy u ∧
      dirichletEnergy u = greenRegularPart X (d.z i) -
        Real.log (Real.tan (α * CoverdefsSpec.coveringRadius (d.Y i) (d.z i))) ∧
      (∀ v : S → ℝ, HasFiniteDirichletEnergy v →
        dirichletPairing u v =
          (∫ y, v y ∂harmonicMeasure (d.A α i) (d.z i)) -
            ∫ y, v y ∂harmonicMeasure X (d.z i)) ∧
      (∀ᵐ y ∂harmonicMeasure (d.A α i) (d.z i), y ∈ frontier (d.A α i)) := by
    have hz := hAX (hApos i hi)
    have hG := thick_boundaryVanishingGreen hthick hX hz
    have hH := hyperbolic_of_triple hG.1.1 hσ (htrip X hX)
    exact innerBall_pair hG hH (mul_pos hα (hYpos i hi))
      (ball_radius_lt_half_pi hσ (htrip X hX) hAX) hAX
      (hparts X hX _ hz).2.2.1
  have hD (i : ℤ) (hi : i ∈ d.indices) :=
    hpair i hi (d.D i) (hdomains.2.2 i hi).1 ((hAi i hi).trans (hYsub i))
  have hY (i : ℤ) (hi : i ∈ d.indices) :=
    hpair i hi (d.Y i) (hdomains.2.2 i hi).2 (hAi i hi)
  refine ⟨?_, ?_⟩
  · intro i hi
    obtain ⟨_, heD, hED, _, _⟩ := hD i hi
    obtain ⟨_, heY, hEY, _, _⟩ := hY i hi
    have hzD := hYsub i (hzi i hi)
    have hDpos := hradius (hdomains.2.2 i hi).1 hzD
    let r := CoverdefsSpec.coveringRadius (d.Y i) (d.z i)
    have hr : 0 < α * r := mul_pos hα (hYpos i hi)
    have hr' : α * r < Real.pi / 2 :=
      ball_radius_lt_half_pi hσ (htrip (d.Y i) (hdomains.2.2 i hi).2) (hAi i hi)
    have htan := Real.le_tan hr.le hr'
    have hlog := Real.log_le_log hr htan
    refine ⟨heD, heY, ?_, ?_⟩
    · change dirichletEnergy (greenDifference (d.D i) (d.A α i) (d.z i)) ≤ C
      rw [hED]
      have hp := (abs_le.mp (hparts (d.D i) (hdomains.2.2 i hi).1 _ hzD).2.2.2).2
      have hbr : 0 < (α * b) * d.r i := mul_pos (mul_pos hα hb) hDpos
      have hl : (α * b) * d.r i ≤ Real.tan (α * r) := by
        rw [mul_assoc]
        exact (mul_le_mul_of_nonneg_left (hrat.2.2 i hi).1 hα.le).trans htan
      have hh := Real.log_le_log hbr hl
      rw [Real.log_mul (mul_pos hα hb).ne' (show d.r i ≠ 0 from hDpos.ne')] at hh
      have hC : K - Real.log (α * b) ≤ C :=
        (le_max_left _ _).trans (le_max_right _ _)
      change _ - Real.log (Real.tan (α * r)) ≤ C
      change _ - Real.log (d.r i) ≤ K at hp
      linarith
    · change dirichletEnergy (greenDifference (d.Y i) (d.A α i) (d.z i)) ≤ C
      rw [hEY]
      have hp := (abs_le.mp (hparts (d.Y i) (hdomains.2.2 i hi).2 _ (hzi i hi)).2.2.2).2
      have hC : K - Real.log α ≤ C := (le_max_right _ _).trans (le_max_right _ _)
      change _ - Real.log r ≤ K at hp
      change _ - Real.log (Real.tan (α * r)) ≤ C
      rw [Real.log_mul hα.ne' (hYpos i hi).ne'] at hlog
      linarith
  · intro i hi j hj hpos
    rcases hpos with hpos | hpos
    · obtain ⟨hni, hei, _, hti, hfi⟩ := hD i hi
      obtain ⟨hnj, hej, _, htj, hfj⟩ := hD j hj
      have hij := positive_pair_hits_inner_frontier ((hAi j hj).trans (hYsub j))
        (hApos j hj) hnj hej hti hfi hpos
      rw [dirichletPairing_comm (d.hD α i) (d.hD α j)] at hpos
      exact ⟨hij, positive_pair_hits_inner_frontier ((hAi i hi).trans (hYsub i))
        (hApos i hi) hni hei htj hfj hpos⟩
    · obtain ⟨hni, hei, _, hti, hfi⟩ := hY i hi
      obtain ⟨hnj, hej, _, htj, hfj⟩ := hY j hj
      have hij := positive_pair_hits_inner_frontier (hAi j hj) (hApos j hj) hnj hej hti hfi hpos
      rw [dirichletPairing_comm (d.hY α i) (d.hY α j)] at hpos
      have hji := positive_pair_hits_inner_frontier (hAi i hi) (hApos i hi) hni hei htj hfj hpos
      exact ⟨hij.mono (inter_subset_inter_right _ (hYsub j)),
        hji.mono (inter_subset_inter_right _ (hYsub i))⟩

open scoped ContDiff
open Metric
open DiskSpec (planeArea)
local instance : planeArea.IsAddHaarMeasure :=
  inferInstanceAs ((volume : Measure ℂ).IsAddHaarMeasure)
open private coordinate_inv_continuous coordinate_homeomorph iterPartial_support from MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.Mollify
open private exists_smooth_submean_approximation from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.ChargeRegular
open private planeLaplacian planeLaplacian_eq
  laplacian_smooth laplacian_compact chartRegion_univ charge_infty_singleton
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.EnergyTest

open private integral_laplacian_transfer from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Harmonic

private theorem integral_mul_laplacian_nonneg {W : Set ℂ} {g φ : ℂ → ℝ}
    (hg : D12Complex.CircleSubmeanOn W g)
    (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ)
    (hsub : tsupport φ ⊆ W) (hn : ∀ q, 0 ≤ φ q) :
    0 ≤ ∫ q, g q * coordinateLaplacian φ q ∂planeArea := by
  let K := tsupport φ
  have hΔc : Continuous (coordinateLaplacian φ) :=
    (planeLaplacian_eq hφ) ▸ (laplacian_smooth hφ).continuous
  have hΔsupp : tsupport (coordinateLaplacian φ) ⊆ K := by
    rw [← planeLaplacian_eq hφ]
    unfold planeLaplacian
    exact (tsupport_add _ _).trans (union_subset
      (iterPartial_support φ [1, 1]) (iterPartial_support φ [Complex.I, Complex.I]))
  have hΔk : HasCompactSupport (coordinateLaplacian φ) :=
    hk.of_isClosed_subset (isClosed_tsupport _) hΔsupp
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by unfold ε; positivity
  choose H hH _ hΔH hclose using fun n =>
    exists_smooth_submean_approximation hg hk hsub (hε n)
  obtain ⟨B, hB⟩ := (show IsCompact K from hk).exists_bound_of_continuousOn (hg.2.1.mono hsub)
  have hlim : Tendsto (fun n => ∫ q, H n q * coordinateLaplacian φ q ∂planeArea) atTop
      (𝓝 (∫ q, g q * coordinateLaplacian φ q ∂planeArea)) := by
    apply tendsto_integral_of_dominated_convergence (fun q => (B + 1) * ‖coordinateLaplacian φ q‖)
    · exact fun n => ((hH n).continuous.mul hΔc).aestronglyMeasurable
    · exact (hΔc.integrable_of_hasCompactSupport hΔk).norm.const_mul _
    · intro n
      filter_upwards with q
      by_cases hq : q ∈ K
      · rw [norm_mul]
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        have hle : ε n ≤ 1 := (div_le_one (by positivity)).mpr (by simp)
        have he : ‖H n q - g q‖ ≤ ε n := hclose n q hq
        linarith [norm_le_norm_sub_add (H n q) (g q), hB q hq]
      · simp [image_eq_zero_of_notMem_tsupport (fun h => hq (hΔsupp h))]
    · filter_upwards with q
      by_cases hq : q ∈ K
      · have ht : Tendsto (fun n => H n q - g q) atTop (𝓝 0) :=
          squeeze_zero_norm (fun n => hclose n q hq) tendsto_one_div_add_atTop_nhds_zero_nat
        have hgq : Tendsto (fun n => H n q) atTop (𝓝 (g q)) := by
          simpa using ht.add_const (g q)
        exact hgq.mul_const _
      · simp [image_eq_zero_of_notMem_tsupport (fun h => hq (hΔsupp h))]
  apply ge_of_tendsto hlim
  filter_upwards with n
  rw [integral_laplacian_transfer (hH n) hφ hk]
  apply integral_nonneg
  intro q
  by_cases hq : q ∈ K
  · exact mul_nonneg (hΔH n q hq) (hn q)
  · simp [image_eq_zero_of_notMem_tsupport hq]

private theorem charge_chart_test_nonpos {u : S → ℝ} {ν : SignedMeasure S} {V : Set S}
    (hν : HasSphereCharge u ν) (c : SphereCoordinate)
    (hu : D12Complex.CircleSubmeanOn (sphereChartRegion c V)
      (u ∘ (sphereCoordinate c).symm))
    {φ : ℂ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ)
    (hs : tsupport φ ⊆ sphereChartRegion c V) (hn : ∀ z, 0 ≤ φ z) :
    (∫ᵛ p, sphereChartTest c φ p ∂<•ν) ≤ 0 := by
  have h := (hν.2 c).2 φ hφ hk (by rw [chartRegion_univ]; exact subset_univ _)
  rw [chartRegion_univ, Measure.restrict_univ] at h
  rw [← h]
  exact div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (integral_mul_laplacian_nonneg hu hφ hk hs hn)) (by positivity)

open private smooth_global from MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.Mollify
open private smooth_uniform smooth_bound chart_measurable chart_tendsto_at_infinity
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.EnergyTest

-- Mollify the entire continuous function first. A smooth cutoff on a compact
-- exhaustion restores the support condition without changing the pointwise limit.
set_option maxHeartbeats 500000 in
private theorem charge_nonpos_of_submean {u v : S → ℝ} {ν : SignedMeasure S}
    {V : Set S} (hu : Continuous u) (hν : HasSphereCharge u ν)
    (hsub : D12Complex.CircleSubmeanOn (sphereChartRegion .finite V)
      (u ∘ (sphereCoordinate .finite).symm))
    (hv : Continuous v) (hv0 : ∀ p, 0 ≤ v p) (hvanish : ∀ p ∉ V, v p = 0) :
    (∫ᵛ p, v p ∂<•ν) ≤ 0 := by
  classical
  let c : SphereCoordinate := .finite
  let f := v ∘ (sphereCoordinate c).symm
  let W := sphereChartRegion c V
  have hf := hv.comp (coordinate_inv_continuous c)
  obtain ⟨a, ha⟩ := chart_tendsto_at_infinity c
  have hfu : UniformContinuous f :=
    hf.uniformContinuous_of_tendsto_cocompact (hv.continuousAt.tendsto.comp ha)
  obtain ⟨B, hB⟩ := (isCompact_range hv.norm).bddAbove
  have hfb (w : ℂ) : ‖f w‖ ≤ B := hB (mem_range_self _)
  obtain ⟨K, hmono, hK, hcofinal⟩ := cofinalCompactExhaustion W hsub.1
  choose χ hχ hχk hχs hχ01 L _ hL hχone using fun n =>
    Mollify.exists_cutoff (hK n).1 hsub.1 (hK n).2
  let r : ℕ → MollifySpec.radius := fun n => ⟨1 / ((n : ℝ) + 1), by positivity⟩
  have hr : Tendsto r atTop MollifySpec.SmallRadii :=
    tendsto_comap_iff.mpr tendsto_one_div_add_atTop_nhds_zero_nat
  let ψ n := χ n * MollifySpec.smooth (r n) f
  have hψ n : ContDiff ℝ ∞ (ψ n) := (hχ n).mul (smooth_global hf.locallyIntegrable _)
  have hψs n : tsupport (ψ n) ⊆ W := tsupport_mul_subset_left.trans (hχs n)
  have hψ0 n w : 0 ≤ ψ n w := by
    apply mul_nonneg (hχ01 n w).1
    exact integral_nonneg fun q => mul_nonneg ((Mollify.kernel_properties (r n)).2.1 _) (hv0 _)
  have hψlim w : Tendsto (fun n => ψ n w) atTop (𝓝 (f w)) := by
    by_cases hw : w ∈ W
    · obtain ⟨N, hN⟩ := hcofinal _ isCompact_singleton (singleton_subset_iff.mpr hw)
      refine ((smooth_uniform hfu).tendsto_at w |>.comp hr).congr' ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      have h : χ n w = 1 := hχone n (hL n (hmono hn (hN (mem_singleton _))))
      simp [ψ, h]
    · have hzero : f w = 0 := hvanish _ fun h => hw ⟨mem_univ _, h⟩
      rw [hzero]
      exact tendsto_const_nhds.congr fun n =>
        (image_eq_zero_of_notMem_tsupport (fun h => hw (hψs n h))).symm
  let F (n : ℕ) := sphereChartTest c (ψ n)
  have hF n : Measurable (F n) :=
    ((hψ n).continuous.measurable.comp (chart_measurable c)).indicator
      (coordinate_homeomorph c).1.measurableSet
  have hsign n : (∫ᵛ p, F n p ∂<•ν) ≤ 0 :=
    charge_chart_test_nonpos hν c hsub (hψ n) (hχk n).mul_right (hψs n) (hψ0 n)
  have hfinite : ∀ᵐ p ∂ν.variation, p ∈ (sphereCoordinate c).source := by
    have hsrc : (sphereCoordinate c).source = {D12Complex.sphereInfty}ᶜ := by
      rfl
    rw [hsrc, ae_iff]
    change ν.variation ({D12Complex.sphereInfty}ᶜᶜ) = 0
    rw [compl_compl, VectorMeasure.variation_apply_singleton,
      charge_infty_singleton hu hν, enorm_zero]
  have hlim : ∀ᵐ p ∂ν.variation, Tendsto (fun n => F n p) atTop (𝓝 (v p)) := by
    filter_upwards [hfinite] with p hp
    simpa only [F, sphereChartTest, EnergySpec.sphereChartTest, indicator_of_mem hp,
      Function.comp_apply, f, (sphereCoordinate c).left_inv hp] using
      hψlim (sphereCoordinate c p)
  have hb n p : ‖F n p‖ ≤ B := by
    change ‖(sphereCoordinate c).source.indicator (ψ n ∘ sphereCoordinate c) p‖ ≤ _
    by_cases hp : p ∈ (sphereCoordinate c).source
    · unfold ψ
      rw [indicator_of_mem hp, Function.comp_apply, Pi.mul_apply,
        norm_mul, Real.norm_of_nonneg (hχ01 _ _).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hχ01 _ _).2).trans
        (smooth_bound hf hfb _ _)
    · rw [indicator_of_notMem hp, norm_zero]
      exact (norm_nonneg _).trans (hfb 0)
  let : IsFiniteMeasure ν.variation := ν.totalVariation_eq_variation ▸ inferInstanceAs
    (IsFiniteMeasure ν.totalVariation)
  have hconv := VectorMeasure.tendsto_integral_of_dominated_convergence
    (μ := ν) (B := (ContinuousLinearMap.lsmul ℝ ℝ).flip) (fun _ => B)
    (fun n => (hF n).aestronglyMeasurable) (integrable_const _) (fun n => .of_forall (hb n)) hlim
  exact le_of_tendsto hconv (.of_forall hsign)

open private open_component_compl from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Harmonic

theorem markedGreenDifference_pair_nonpos : markedGreenDifference_pair_nonpos_type := by
  intro d 𝒰 hmarked hdomains i hi j hj hji
  let : LocallyConnectedSpace S := sphere_locallyConnected
  have hmark (k : ℤ) (hk : k ∈ d.indices) : d.z k ∈ d.Y k :=
    mem_connectedComponentIn (hmarked.2 k hk).2.2.2
  have hYsub (k : ℤ) : d.Y k ⊆ d.D k := fun _ h =>
    (connectedComponentIn_subset _ _ h).1
  have hpair (k : ℤ) (hk : k ∈ d.indices) :=
    greenDifference_pair hdomains.1 (hdomains.2.2 k hk).1 (hdomains.2.2 k hk).2
      (hYsub k) (hmark k hk)
  obtain ⟨hpi, hpi0, hharm, _, hcharge, _⟩ := hpair i hi
  obtain ⟨hpj, hpj0, _, hpjE, _⟩ := hpair j hj
  have hvanish (p : S) (hp : p ∉ d.V i) : d.p j p = 0 :=
    greenDifference_eq_zero_off (hYsub j) (hmark j hj) (fun h => hp (hji h))
  have hiD := (hmarked.2 i hi).1
  have hiV := (hmarked.2 i hi).2.2.1
  let E := d.D i ∩ d.V i
  have hE : IsOpen E := hiD.1.inter hiV
  have hY : IsOpen (d.Y i) := hE.connectedComponentIn
  have hYY : connectedComponentIn (d.Y i) (d.z i) = d.Y i :=
    (isPreconnected_connectedComponentIn : IsPreconnected (d.Y i)).connectedComponentIn (hmark i hi)
  rw [hYY] at hharm
  have hDker := (thick_boundaryVanishingGreen hdomains.1 (hdomains.2.2 i hi).1
    (hYsub i (hmark i hi))).1
  have hDh := (sphereGreen_isLeast hDker).1.2.2.1
  rw [hiD.2.1.isPreconnected.connectedComponentIn (hYsub i (hmark i hi))] at hDh
  let c : SphereCoordinate := .finite
  let g := d.p i ∘ (sphereCoordinate c).symm
  let W := sphereChartRegion c (d.V i)
  let B := sphereChartRegion c E
  have hBo := Harmonic.chartRegionOpen E hE c
  have hBh : D12Complex.HarmonicOn B g := by
    apply (HarmonicFoundation.harmonicOn_iff_harmonicOnNhd _ _ hBo).mpr
    intro w hw
    let p := (sphereCoordinate c).symm w
    by_cases hp : p ∈ d.Y i
    · exact (HarmonicFoundation.harmonicOn_iff_harmonicOnNhd _ _
        (Harmonic.chartRegionOpen _ hY c)).mp (hharm.2 c) w ⟨hw.1, hp⟩
    · have hO : IsOpen (E \ d.Y i) := open_component_compl hE
      have hwO : w ∈ sphereChartRegion c (E \ d.Y i) := ⟨hw.1, hw.2, hp⟩
      have hloc := (Harmonic.chartRegionOpen _ hO c).mem_nhds hwO
      have hne (q : S) (hq : q ∉ d.Y i) : q ≠ d.z i :=
        fun h => hq (h ▸ hmark i hi)
      apply (InnerProductSpace.harmonicAt_congr_nhds
        (f₁ := sphereGreen (d.D i) (d.z i) ∘ (sphereCoordinate c).symm)
        (f₂ := g) ?_).mp
      · exact (HarmonicFoundation.harmonicOn_iff_harmonicOnNhd _ _
          (Harmonic.chartRegionOpen _ hDh.1 c)).mp (hDh.2 c) w
          ⟨hw.1, hw.2.1, hne _ hp⟩
      · filter_upwards [hloc] with q hq
        change sphereGreen (d.D i) (d.z i) ((sphereCoordinate c).symm q) =
          greenDifference (d.D i) (d.Y i) (d.z i) ((sphereCoordinate c).symm q)
        rw [greenDifference_of_ne _ _ (hne _ hq.2.2),
          sphereGreen_eq_zero (fun h => hq.2.2 (connectedComponentIn_subset _ _ h.1)), sub_zero]
  have hsub : D12Complex.CircleSubmeanOn W g :=
    submean_zero_extension (Harmonic.chartRegionOpen _ hiV c)
      (hpi.comp (coordinate_inv_continuous c)).continuousOn hBh
      (fun _ _ => hpi0 _) (fun w hw hnot =>
        greenDifference_eq_zero_off (hYsub i) (hmark i hi)
          (fun hd => hnot ⟨hw.1, hd, hw.2⟩))
  calc
    dirichletPairing (d.p i) (d.p j) =
        ∫ᵛ p, d.p j p ∂<•(RbPairSpec.signedHarmonicMeasure (d.Y i) (d.z i) -
          RbPairSpec.signedHarmonicMeasure (d.D i) (d.z i)) :=
      dirichletPairing_charge hpi hcharge hpjE
    _ ≤ 0 := charge_nonpos_of_submean hpi hcharge hsub hpj hpj0 hvanish

end YeChenII

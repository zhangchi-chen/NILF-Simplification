import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MSmallCharts
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MShiftPair
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MSmallDerivative
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MPreGerm
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MRadiusCompare
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.M152
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MFixedCount
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MVanishingData
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CLocalWidth
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MPreGerm
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MRadiusCompare
open Filter Function Set D12Complex
open scoped Topology ENNReal BigOperators

namespace YeChenExp

open private rescaled_entire from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.M152
open private exists_marked_chart from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CInverse
open private relativeWidth_nonneg
  from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CLocalWidth

private theorem frontier_component_subset_singularSet (c : ℂ) (U : FreeUltrafilter)
    (r : ℕ → ℝ) (n : ℕ → ℕ) :
    frontier (singularComplementComponent c U r n) ⊆ singularSet c U r n := by
  let S := singularSet c U r n
  let Ω := singularComplementComponent c U r n
  have hopen : IsOpen Sᶜ := (isClosed_singularSet c U r n).isOpen_compl
  intro z hz
  by_contra hnot
  have hzS : z ∈ Sᶜ := hnot
  obtain ⟨w, hw, hwcomp⟩ := mem_closure_iff.mp (frontier_subset_closure hz)
    (connectedComponentIn Sᶜ z) (hopen.connectedComponentIn) (mem_connectedComponentIn hzS)
  have hw' : Ω = connectedComponentIn Sᶜ w := connectedComponentIn_eq hwcomp
  have hw'' : connectedComponentIn Sᶜ z = connectedComponentIn Sᶜ w := connectedComponentIn_eq hw
  have hzΩ : z ∈ Ω := (hw''.trans hw'.symm) ▸ mem_connectedComponentIn hzS
  exact hz.2 (hopen.connectedComponentIn.interior_eq.symm ▸ hzΩ)

open private terminalPiece_eq terminalHeight_tendsto relativeDerivative_norm
  from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MSmallCharts

/-- The width estimate only needs the radius bound along the chosen representative. -/
private theorem source_width_tendsto_zero
    (c : ℂ) (μ : ℂ → ℂ) (Γ : Set ℂ) (U : FreeUltrafilter)
    (r : ℕ → ℝ) (j : ℕ → ℕ) (ζ : ℂ)
    (h : RelativeOrbitHistory c μ Γ U r (fun _ => 0) j ζ)
    {C : ℝ}
    (hR : ∀ᶠ k in freeFilter U, centralRadius c Γ (j k) ≤ C * ‖a c (j k)‖)
    (hder : Tendsto (fun k => ‖D c (j k)‖) (freeFilter U) (𝓝 0)) :
    Tendsto (fun k => relativeWidth c Γ 0 (j k) 0 (j k)) (freeFilter U) (𝓝 0) := by
  have hlocal := eventually_central_admissible c μ Γ U r 0 (fun _ => 0) j ζ h
  have hr := h.2.2.1
  have hq := h.2.2.2.2.1
  have hrC : Tendsto (fun k => (r k : ℂ)) (freeFilter U) (𝓝 0) := by
    simpa only [Function.comp_def, Complex.ofReal_zero] using
      (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.comp hr.2
  have hterminal : Tendsto (fun k => lagPoint c 0 (j k) 0) (freeFilter U) (𝓝 0) := by
    have ht := h.2.2.2.2.2.1.mul hrC
    rw [mul_zero] at ht
    exact ht.congr fun k => div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (hr.1 k).ne')
  have hu := terminalHeight_tendsto (m := 0) (x := fun _ => 0) (q := j) h.2.1
    (centralOrbitAvoids_of_recurs c Γ h.2.1 h.1.2) hterminal (hlocal.mono fun _ hk => hk.1) hq
  obtain ⟨E, hE, herror⟩ := relativeLagMap_deriv_error
  have hdecay : Tendsto (fun k => Real.exp (-(lagHeight c Γ 0 (j k) 0 0).toReal))
      (freeFilter U) (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hu)
  refine squeeze_zero' (g := fun k => C * ‖D c (j k)‖)
    (Eventually.of_forall fun k => relativeWidth_nonneg c Γ 0 (j k) 0 (j k)) ?_ ?_
  · filter_upwards [hq, hR, hlocal, hu.eventually_ge_atTop 1,
      hdecay.eventually_lt_const (one_div_pos.mpr hE)] with k hj hRk hk ht he
    let q := j k
    obtain ⟨χ, ψ, hp⟩ := exists_marked_chart h.2.1 hk.2 (le_refl q)
    have hlog := relativeDerivative_norm h.2.1 hk.2 hj le_rfl hp
    have herr0 := (abs_le.mp (herror h.2.1 hk.2 hj le_rfl hp (terminalPiece_eq hk.1) ht)).1
    change -(E * Real.exp (-(lagHeight c Γ 0 q 0 0).toReal) * relativeWidth c Γ 0 q 0 q) ≤
      ‖deriv (relativeLagMap c 0 q q χ) 0‖ - 2 * relativeWidth c Γ 0 q 0 q at herr0
    have hc : E * Real.exp (-(lagHeight c Γ 0 q 0 0).toReal) ≤ 1 := by
      rw [mul_comm]
      exact ((lt_div_iff₀ hE).mp he).le
    have heW := mul_le_mul_of_nonneg_right hc (relativeWidth_nonneg c Γ 0 q 0 q)
    have herr : -(1 / 2 * relativeWidth c Γ 0 q 0 q) ≤
        ‖deriv (relativeLagMap c 0 q q χ) 0‖ / 2 - relativeWidth c Γ 0 q 0 q := by
      linarith only [herr0, heW]
    rw [← hlog] at herr
    have hy : lagPoint c 0 q q = 0 := by
      change (f c)^[q - q] 0 = 0
      simp
    have ht : lagPoint c 0 q 0 = a c q := by
      change (f c)^[q - 0] 0 = (f c)^[q] 0
      rw [Nat.sub_zero]
    have hrad : lagRadius c Γ 0 q 0 q = centralRadius c Γ q := by
      change conformalRadius (puzzlePiece c Γ (0 + q) (lagPoint c 0 q q))
        (lagPoint c 0 q q) = centralRadius c Γ q
      rw [hy, zero_add]
      rfl
    change -(1 / 2 * relativeWidth c Γ 0 q 0 q) ≤
      lagRadius c Γ 0 q 0 q * ‖deriv ((f c)^[q]) (lagPoint c 0 q q)‖ /
        (2 * ‖lagPoint c 0 q 0‖) - relativeWidth c Γ 0 q 0 q at herr
    rw [hrad, hy, ht] at herr
    have hpos : 0 < ‖a c q‖ := norm_pos_iff.mpr (iterate_ne_zero h.2.1.1 (show 0 < q from hj) 0)
    have hb : centralRadius c Γ q * ‖D c q‖ / (2 * ‖a c q‖) ≤
        C * ‖D c q‖ / 2 := by
      apply (div_le_iff₀ (by positivity : 0 < 2 * ‖a c q‖)).mpr
      calc
        _ ≤ C * ‖a c q‖ * ‖D c q‖ := mul_le_mul_of_nonneg_right hRk (norm_nonneg _)
        _ = _ := by ring
    change relativeWidth c Γ 0 q 0 q ≤ C * ‖deriv ((f c)^[q]) 0‖
    change centralRadius c Γ q * ‖deriv ((f c)^[q]) 0‖ / (2 * ‖a c q‖) ≤
      C * ‖deriv ((f c)^[q]) 0‖ / 2 at hb
    linarith only [herr, hb]
  · simpa only [mul_zero] using hder.const_mul C

open private inverse_of_close_shift uniform_relative_charts_of_small_charts
  from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MPreGermMarkedInverse
open private germ_of_bounded_inverse
  from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MPreGermInverseLimit

private def HasSourceFixedLimits : Prop :=
  ∀ (c : ℂ) (μ : ℂ → ℂ) (Γ : Set ℂ) (U : FreeUltrafilter)
    (r : ℕ → ℝ) (j : ℕ → ℕ) (ζ : ℂ),
    Specs.YeChenExp.MVanishingData.VanishingWidthHistory c μ Γ U r 0 (fun _ => 0) j ζ →
    ∃ (T : ℕ → ℕ) (η : ℝ) (G : ℂ → ℂ), 0 < η ∧
      (∀ᶠ k in freeFilter U, 1 ≤ T k ∧ T k < j k) ∧
      Specs.YeChenExp.Limits.HolomorphicConvergesOn (freeFilter U)
        (fun _ => disk ζ η) (disk ζ η) (Specs.YeChenExp.Scales.rescaledIterate c r T) G ∧
      G ζ = ζ

open private middle_shift_geometry from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MShiftPair

private theorem source_limits_of_middle_energy
    (proximity : Specs.YeChenExp.MShiftProximity.vanishing_width_shift_proximity_type)
    (radii : Specs.YeChenExp.MShiftRadii.shifted_radius_estimate_type)
    (charts : Specs.YeChenExp.MSmallCharts.small_relative_charts_type) :
    HasSourceFixedLimits := by
  intro c μ Γ U r j ζ hist
  classical
  obtain ⟨_, w, _, _, _, hw, _, _, a, b, T, l, h, _, hthird, _, hg⟩ :=
    proximity c μ Γ U r 0 (fun _ => 0) j ζ hist
  let u := fun n i => (lagHeight c Γ 0 (j n) 0 i).toReal ^ 2
  let Good := fun n i => l n + T n ≤ i ∧ i ≤ h n ∧ 0 < u n i
  let s := fun n => Classical.epsilon (Good n)
  have hs : ∀ᶠ n in freeFilter U, Good n (s n) := by
    filter_upwards [hthird.2.2.1.eventually_ge_atTop 1] with n hn
    change 1 ≤ ∑ i ∈ Finset.Icc (l n + T n) (h n - T n), u n i at hn
    obtain ⟨i, hi, hp⟩ := (Finset.sum_pos_iff_of_nonneg
      (fun i _ => show 0 ≤ u n i from sq_nonneg _)).mp (zero_lt_one.trans_le hn)
    obtain ⟨hi₁, hi₂⟩ := Finset.mem_Icc.mp hi
    exact Classical.epsilon_spec (show ∃ i, Good n i from
      ⟨i, hi₁, hi₂.trans (Nat.sub_le _ _), hp⟩)
  obtain ⟨hact, hdist, hrad⟩ := middle_shift_geometry radii hist hthird hg s hs
  have hcharts :=
    uniform_relative_charts_of_small_charts charts c μ Γ U r 0 (fun _ => 0) j ζ hist.1
  obtain ⟨ρ, J, hρ, hT, ha, hb, hbr, _, hbound⟩ :=
    inverse_of_close_shift s hist hcharts hw hthird
      ((hs.and hact).mono fun _ h => ⟨h.1.1, h.1.2.1, h.2.1⟩) hdist
  obtain ⟨η, G, hη, _, hconv, hfix⟩ :=
    germ_of_bounded_inverse U (Specs.YeChenExp.Scales.rescaledIterate c r T) J _ _ ζ ρ
      hρ ha hb (hbound hrad) hbr
  exact ⟨T, η, G, hη, hT.mono (fun _ ht => ⟨ht.1, ht.2.1⟩), hconv, hfix⟩

private theorem count_from_local_limits
    (compareRadius : Specs.YeChenExp.MRadiusCompare.radius_compare_type)
    (local_limit : HasSourceFixedLimits) :
    Specs.YeChenExp.MSmallDerivative.small_derivative_boundary_countable_type := by
  intro c μ Γ U r δ n hreg hΓ hr hδ hcut
  refine (limitFixedPoints_countable c U r hr).mono ?_
  intro ζ hζ
  obtain ⟨hfront, hsmall⟩ := hζ
  have hS := frontier_component_subset_singularSet c U r n hfront
  have hζne : ζ ≠ 0 := by
    rintro rfl
    exact Set.disjoint_left.mp (singularSet_disjoint_ball c U r n δ hreg.2 hr hδ hcut)
      hS (Metric.mem_ball_self hδ)
  obtain ⟨j, hj, hjlim⟩ := (mem_singularSet_iff_exists_orbit_tendsto c U r n ζ).mp hS
  have hjcut : ∀ᶠ k in freeFilter U, j k ≤ cutoffTime c r δ k :=
    (hj.and hcut).mono fun _ hk => hk.1.2.trans hk.2
  have hjeff : j ∈ effectiveTimes c U r :=
    (mem_effectiveTimes_iff_eventually_le_cutoffTime c U r j hreg.2 hr).mpr ⟨δ, hδ, hjcut⟩
  have hintermediate : ∀ᶠ k in freeFilter U,
      ∀ i : ℕ, 1 ≤ i → i < j k → δ * r k ≤ ‖lagPoint c 0 (j k) i‖ := by
    filter_upwards [hjcut] with k hk i _ hi
    have hb := (le_cutoffTime_iff c r δ k (j k) hreg.2 (hr.1 k) hδ).mp hk
    have hmin : b c (j k) ≤ ENNReal.ofReal ‖a c (j k - i)‖ :=
      Finset.inf_le (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).mp (hb.trans hmin)
  have hjterminal : Tendsto (fun k => (f c)^[j k] 0 / (r k : ℂ)) (freeFilter U) (𝓝 ζ) := hjlim
  have hhistory : RelativeOrbitHistory c μ Γ U r (fun _ => 0) j ζ :=
    ⟨hreg, hΓ, hr, hζne, hj.mono fun _ hk => hk.1,
      by
        change Tendsto (fun k => (f c)^[j k - 0] 0 / (r k : ℂ)) (freeFilter U) (𝓝 ζ)
        exact hjterminal.congr fun k => by rw [Nat.sub_zero], ⟨δ, hδ, hintermediate⟩, hjeff⟩
  have hwidth : Tendsto (fun k => relativeWidth c Γ 0 (j k) 0 (j k))
      (freeFilter U) (𝓝 0) := by
    obtain ⟨_, C, _, hC, hR⟩ := compareRadius c μ Γ hreg hΓ
    refine source_width_tendsto_zero c μ Γ U r j ζ hhistory (C := C) ?_ (hsmall j hj hjlim)
    filter_upwards [hj] with k hkj
    have hmin : b c (j k) ≤ ENNReal.ofReal ‖a c (j k)‖ :=
      Finset.inf_le (Finset.mem_Icc.mpr ⟨hkj.1, le_rfl⟩)
    have hminReal : (b c (j k)).toReal ≤ ‖a c (j k)‖ := by
      simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hmin
    exact (hR (j k) hkj.1).2.trans (mul_le_mul_of_nonneg_left hminReal hC.le)
  obtain ⟨T, η, G, hη, hT, hconv, hfix⟩ := local_limit c μ Γ U r j ζ ⟨hhistory, hwidth⟩
  have hTn : ∀ᶠ k in freeFilter U, 1 ≤ T k ∧ T k ≤ n k :=
    (hT.and hj).mono fun _ hk => ⟨hk.1.1, hk.1.2.le.trans hk.2.2⟩
  obtain ⟨z, hzΩ, hz⟩ := Metric.mem_closure_iff.mp (frontier_subset_closure hfront) η hη
  have hmeet : (Metric.ball ζ η ∩ singularComplementComponent c U r n).Nonempty :=
    ⟨z, Metric.mem_ball.mpr (by rwa [dist_comm]), hzΩ⟩
  have hne : ¬ EqOn G id (disk ζ η) := by
    intro hid
    apply no_identity_limit_on_singular_complement c U r δ n T ζ η
      hreg.1.1 hreg.2 hr hδ hη hcut hTn hmeet
    refine ⟨⟨Metric.isOpen_ball, fun _ _ => differentiableAt_id⟩, hconv.2.1, ?_⟩
    intro K hK hsub
    obtain ⟨hdom, hunif⟩ := hconv.2.2 (K := K) hK hsub
    exact ⟨hdom, hunif.congr_right (hid.mono hsub)⟩
  refine ⟨ζ, η, T, G, Metric.mem_ball_self hη, ?_, hfix, hne⟩
  refine ⟨hconv.1, Eventually.of_forall fun k =>
    ⟨isOpen_univ, fun z _ => rescaled_entire c r T k z⟩, ?_⟩
  intro K hK hsub
  exact ⟨Eventually.of_forall fun _ => subset_univ _, (hconv.2.2 (K := K) hK hsub).2⟩

/-- Count the boundary points with vanishing representative derivatives,
given the preliminary germ construction and the central radius comparison. -/
theorem small_derivative_boundary_countable_conditional
    (preliminary : Specs.YeChenExp.MPreGerm.vanishing_width_preliminary_germ_type)
    (compareRadius : Specs.YeChenExp.MRadiusCompare.radius_compare_type) :
    Specs.YeChenExp.MSmallDerivative.small_derivative_boundary_countable_type := by
  apply count_from_local_limits compareRadius
  intro c μ Γ U r j ζ hist
  obtain ⟨T, w, η, G, _, hη, hT, _, _, hconv, _, hfix, _⟩ :=
    preliminary c μ Γ U r 0 (fun _ => 0) j ζ hist
  exact ⟨T, η, G, hη, hT.mono (fun _ ht => ⟨ht.1, ht.2.1⟩), hconv, hfix⟩

end YeChenExp

theorem _root_.«YeChenExp».«small_derivative_boundary_countable» : _root_.«Specs».«YeChenExp».«MSmallDerivative».«small_derivative_boundary_countable_type» :=
  YeChenExp.count_from_local_limits YeChenExp.radius_compare
    (YeChenExp.source_limits_of_middle_energy YeChenExp.vanishing_width_shift_proximity
      YeChenExp.shifted_radius_estimate YeChenExp.small_relative_charts)

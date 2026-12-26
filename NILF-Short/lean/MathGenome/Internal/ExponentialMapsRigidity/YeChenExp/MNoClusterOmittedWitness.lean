import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MNoClusterOmittedWitness
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MLimitSheets
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MNoClusterEffectiveGerms
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MRegularLaw
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MSingularSet
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MLimitSheets
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MNoClusterEffectiveGerms
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MRegularBoundary
open Filter Set Metric

namespace YeChenExp

open private exists_orbit_tendsto_of_mem_singularSet
  from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MSingularSet

private theorem cutoffSingularSet_norm_ge (c : ℂ) (U : FreeUltrafilter) (r : ℕ → ℝ)
    (hr : IsScale U r) (hc : Recurs c) {δ : ℝ} (hδ : 0 < δ)
    {v : ℂ} (hv : v ∈ cutoffSingularSet c U r δ) : δ ≤ ‖v‖ := by
  have hv' : v ∈ singularSet c U r (cutoffTime c r δ) := hv
  obtain ⟨j, hj, ht⟩ := exists_orbit_tendsto_of_mem_singularSet hv'
  let : NeBot (freeFilter U) := U.1.neBot
  refine ge_of_tendsto ht.norm ?_
  filter_upwards [hj] with n hn
  have hb := (le_cutoffTime_iff c r δ n (cutoffTime c r δ n) hc (hr.1 n) hδ).mp le_rfl
  have hb' : ENNReal.ofReal (δ * r n) ≤ ENNReal.ofReal ‖a c (j n)‖ :=
    Finset.le_inf_iff.mp hb _ (Finset.mem_Icc.mpr hn)
  have hmul : δ * r n ≤ ‖a c (j n)‖ :=
    (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).mp hb'
  change δ ≤ ‖a c (j n) / (r n : ℂ)‖
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hr.1 n).le, le_div_iff₀ (hr.1 n)]
  exact hmul

/-- An accumulation point at zero supplies the omitted value below the cutoff. -/
theorem exists_omitted_singular_value :
    Specs.YeChenExp.MNoClusterOmittedWitness.exists_omitted_singular_value_type := by
  intro c μ Γ U r hc hΓ hr δ hδ
  obtain ⟨hdis, _, hacc⟩ :=
    regularLocus_disjoint_closedSingularSet c μ Γ U r hc hΓ hr
  have hzero : (0 : ℂ) ∈ closedSingularSet c U r :=
    subset_closure (show (0 : ℂ) ∈ singularCandidateSet c U r from mem_insert _ _)
  obtain ⟨v, ⟨hv, hvB⟩, hv0⟩ := accPt_iff_nhds.mp (hacc 0 hzero)
    (ball 0 (δ / 2)) (ball_mem_nhds _ (half_pos hδ))
  have hsmall : ‖v‖ < δ / 2 := mem_ball_zero_iff.mp hv
  refine ⟨v, hvB, norm_pos_iff.mpr hv0, hsmall, ?_,
    fun hreg => Set.disjoint_left.mp hdis hreg hvB⟩
  rw [mem_insert_iff, not_or]
  exact ⟨hv0, fun hcut => (hsmall.trans (half_lt_self hδ)).not_ge
    (cutoffSingularSet_norm_ge c U r hr hc.2 hδ hcut)⟩

/-- The stronger result also gives the original conditional interface. -/
theorem exists_omitted_singular_value_conditional
    (_hcover : Specs.YeChenExp.MLimitSheets.rescaledIterate_limitCover_type)
    (_hgerms : Specs.YeChenExp.MNoClusterEffectiveGerms.exists_small_effective_germ_type) :
    Specs.YeChenExp.MNoClusterOmittedWitness.exists_omitted_singular_value_type :=
  exists_omitted_singular_value

end YeChenExp

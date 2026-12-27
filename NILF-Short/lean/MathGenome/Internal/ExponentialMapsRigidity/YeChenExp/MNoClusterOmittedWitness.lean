import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MNoClusterOmittedWitness
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MLimitSheets
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MNoClusterEffectiveGerms
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MRegularLaw
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MSingularSet

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MLimitSheets
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MNoClusterEffectiveGerms
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MRegularBoundary
open Filter Set Metric

namespace YeChenExp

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
  have hsep := singularSet_disjoint_ball c U r (cutoffTime c r δ) δ hc.2 hr hδ
    (Eventually.of_forall fun _ => le_rfl)
  exact ⟨v, hvB, norm_pos_iff.mpr hv0, mem_ball_zero_iff.mp hv,
    fun h => Set.disjoint_left.mp hsep ((mem_insert_iff.mp h).resolve_left hv0)
      (ball_subset_ball (half_le_self hδ.le) hv), fun hreg => Set.disjoint_left.mp hdis hreg hvB⟩

/-- The stronger result also gives the original conditional interface. -/
theorem exists_omitted_singular_value_conditional
    (_hcover : Specs.YeChenExp.MLimitSheets.rescaledIterate_limitCover_type)
    (_hgerms : Specs.YeChenExp.MNoClusterEffectiveGerms.exists_small_effective_germ_type) :
    Specs.YeChenExp.MNoClusterOmittedWitness.exists_omitted_singular_value_type :=
  exists_omitted_singular_value

end YeChenExp

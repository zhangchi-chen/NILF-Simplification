import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MCircleExtension
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MCircleAnalyticExtension
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MCircleIsolatedCutoffExclusion
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MNoCluster

open Set
open Specs.YeChenExp.MSingularSet (cutoffSingularSet)

namespace YeChenExp

open private regularLocus_subset_cutoffComplement from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MLimitSheets

/-- The continuation covering contains the whole regular component that meets the
initial disk. -/
theorem rescaledIterate_limitCover_contains_component :
    Specs.YeChenExp.MCircleExtension.rescaledIterate_limitCover_contains_component_type := by
  intro c μ Γ U r a i z ρ G hRegime hPuzzle hScale ha hi hPositive hρ A D hDA hNonconstant
    hConverges
  obtain ⟨δ, hCutoff, W, H, v, hWopen, hWconn, hDW, hHG, hCover, hLimit, hMaps,
    _, _, _, hv, _, hNoCluster⟩ :=
    rescaledIterate_limitCover_noCluster c μ Γ U r a i z ρ G hRegime hPuzzle hScale ha hi
      hPositive hρ hDA hNonconstant hConverges
  let S := cutoffSingularSet c U r (δ.1 : ℝ)
  have hδ : 0 < (δ.1 : ℝ) := Rat.cast_pos.mpr δ.2
  have hCount : S.Countable :=
    (countability_and_exclusion_of_identity_limits c μ U r hRegime hScale).2.1 (δ.1 : ℝ) hδ
  have hExceptional : ((insert 0 S)ᶜ)ᶜ.Countable := by
    simpa only [compl_compl] using hCount.insert (0 : ℂ)
  have hzD : z ∈ D := Metric.mem_ball_self hρ
  obtain ⟨K, _, _, hRegular, _, hBase, _, _⟩ :=
    rescaledIterate_holomorphic_extension_of_no_cluster hRegime hScale hPositive hWopen
      (isOpen_regularLocus U r μ).connectedComponentIn isPreconnected_connectedComponentIn
      ⟨z, hDA hzD, hDW hzD⟩ (connectedComponentIn_subset _ _) hCover hLimit hv hExceptional hNoCluster
  have hRX := regularLocus_subset_cutoffComplement
    (regularLocus_disjoint_closedSingularSet c μ Γ U r hRegime hPuzzle hScale).1 δ
  have hAW : A ⊆ W := fun x hx => (hBase x hx).mp (hRX (hRegular hx))
  exact ⟨δ, hCutoff, W, H, hWopen, hWconn, hAW, hHG, hCover, hLimit,
    fun x hx => hMaps ⟨hAW hx, hx⟩⟩

end YeChenExp

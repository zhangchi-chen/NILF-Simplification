import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MCircleExtension
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MCircleAnalyticExtension
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MCircleIsolatedCutoffExclusion
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MNoCluster

open Set
open Specs.YeChenExp.MSingularSet (cutoffSingularSet)

namespace YeChenExp

open private regularLocus_subset_cutoffComplement effectiveTime_le_rationalCutoff
  limitCover_at_cutoff_iff_connected isPathConnected_cutoffComplement_of_countable
  from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MLimitSheets
open private singular_set_from_puzzle from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.M153

/-- The continuation covering contains the whole regular component that meets the
initial disk. -/
theorem rescaledIterate_limitCover_contains_component :
    Specs.YeChenExp.MCircleExtension.rescaledIterate_limitCover_contains_component_type := by
  intro c μ Γ U r a i z ρ G hRegime hPuzzle hScale ha hi hPositive hρ A D hDA hNonconstant
    hConverges
  obtain ⟨δ, hCutoff⟩ := effectiveTime_le_rationalCutoff hRegime.2 hScale hi
  have hδ : 0 < (δ.1 : ℝ) := Rat.cast_pos.mpr δ.2
  let S := cutoffSingularSet c U r (δ.1 : ℝ)
  have hCount : S.Countable :=
    (singular_set_from_puzzle boundary_representative_estimates finite_boundary_large_derivative
      small_derivative_boundary_countable hRegime hPuzzle hScale (δ.1 : ℝ)
      (Specs.YeChenExp.MRescale.cutoffTime c r (δ.1 : ℝ)) hδ
      (Filter.Eventually.of_forall fun _ => le_rfl)).1
  obtain ⟨W, H, hWopen, hWconn, hDW, hHG, hCover, hLimit, hMaps⟩ :=
    (limitCover_at_cutoff_iff_connected regularLocus_disjoint_closedSingularSet
      hRegime hPuzzle hScale hρ δ hCutoff hDA hNonconstant hConverges).mp
      (isPathConnected_cutoffComplement_of_countable hCount).isConnected
  let X := (insert (0 : ℂ) S)ᶜ
  have hExceptional : Xᶜ.Countable := by simpa only [X, compl_compl] using hCount.insert (0 : ℂ)
  obtain ⟨hdis, _, hacc⟩ := regularLocus_disjoint_closedSingularSet c μ Γ U r hRegime hPuzzle hScale
  have h0 : (0 : ℂ) ∈ closedSingularSet c U r :=
    subset_closure (show (0 : ℂ) ∈ singularCandidateSet c U r from mem_insert _ _)
  obtain ⟨v, ⟨hvB, hvS⟩, hv0⟩ := accPt_iff_nhds.mp (hacc 0 h0) _ (Metric.ball_mem_nhds 0 hδ)
  have hv : v ∈ X := by
    intro h
    exact disjoint_left.mp (singularSet_disjoint_ball c U r
      (Specs.YeChenExp.MRescale.cutoffTime c r (δ.1 : ℝ)) _ hRegime.2 hScale hδ
      (Filter.Eventually.of_forall fun _ => le_rfl)) ((mem_insert_iff.mp h).resolve_left hv0) hvB
  have hmiss : v ∉ H '' (W ∩ A) := fun h => disjoint_left.mp hdis (hMaps.image_subset h) hvS
  have hA : IsOpen A := (isOpen_regularLocus U r μ).connectedComponentIn
  have hNoCluster := no_cluster_of_omitted_value hWopen hWconn hCover hA hv hmiss
  have hzD : z ∈ D := Metric.mem_ball_self hρ
  obtain ⟨K, _, _, hRegular, _, hBase, _, _⟩ :=
    rescaledIterate_holomorphic_extension_of_no_cluster hRegime hScale hPositive hWopen
      hA isPreconnected_connectedComponentIn
      ⟨z, hDA hzD, hDW hzD⟩ (connectedComponentIn_subset _ _) hCover hLimit hv hExceptional hNoCluster
  have hRX := regularLocus_subset_cutoffComplement hdis δ
  have hAW : A ⊆ W := fun x hx => (hBase x hx).mp (hRX (hRegular hx))
  exact ⟨δ, hCutoff, W, H, hWopen, hWconn, hAW, hHG, hCover, hLimit,
    fun x hx => hMaps ⟨hAW hx, hx⟩⟩

end YeChenExp

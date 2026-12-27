import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiDiscreteAffine
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiContinuation
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.Relation
import Mathlib.Analysis.Complex.OpenMapping
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiSourceFill
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch12.RiemannMapping
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.TrSmall
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.Fiber
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.TrRadial
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Instances.EReal.Lemmas

import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.Fiber
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiPuncture
open Filter Set MeasureTheory
open scoped Topology

noncomputable section

namespace YeChenII

open DiskSpec HiRescaledSpec HiRadialDataSpec HiRadialWeightSpec
  TrRadialEstSpec FiberSpec CoverdefsSpec

open private disk_image_data from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.Fiber

open private radial_nt sector_pair from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.Fiber
open private dyadic_tendsto from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.TrRadialEst

private theorem liminf_radial_eq_zero {p : ℝ → ℝ} (hp : ∀ t, 0 ≤ p t)
    (h : Tendsto (fun m => p (dyadicRadius m)) atTop (𝓝 0)) :
    liminf (fun t => (p t : EReal)) (𝓝[<] 1) = 0 := by
  have h' : Tendsto (fun m => (p (dyadicRadius m) : EReal)) atTop (𝓝 0) := by
    simpa only [EReal.coe_zero] using EReal.tendsto_coe.mpr h
  apply le_antisymm
  · exact (dyadic_tendsto.liminf_le_liminf_comp (u := fun t => (p t : EReal))).trans_eq
      h'.liminf_eq
  · exact le_liminf_of_le (h := Eventually.of_forall fun t => EReal.coe_nonneg.mpr (hp t))

private theorem outerArc_not_angularNull {ξ : ℂ} {δ : ℝ}
    (hξ : ξ ∈ unitCircle) (hδ : 0 < δ) : ¬ HiReflectionSpec.angularNull (outerArc ξ δ) := by
  let e : ℝ → ℂ := fun θ => Complex.exp ((θ : ℂ) * Complex.I)
  have he : Continuous e := by unfold e; fun_prop
  have hm (z : ℂ) : z ∈ unitCircle ↔ ‖z‖ = 1 := by
    simp [DiskSpec.unitCircle, DiskSpec.unitDisk, DiskSpec.disk, frontier_ball _ (by norm_num : (0 : ℝ) < 1).ne']
  have heC (θ : ℝ) : e θ ∈ unitCircle := (hm _).mpr (Complex.norm_exp_ofReal_mul_I θ)
  have heξ : e ξ.arg = ξ := by
    simpa [e, (hm _).mp hξ] using Complex.norm_mul_exp_arg_mul_I ξ
  change volume (e ⁻¹' outerArc ξ δ) ≠ 0
  have heq : e ⁻¹' outerArc ξ δ = e ⁻¹' Metric.ball ξ δ := by
    ext θ
    exact ⟨fun h => h.2, fun h => ⟨heC θ, h⟩⟩
  rw [heq]
  exact (Metric.isOpen_ball.preimage he).measure_ne_zero volume
    ⟨ξ.arg, by simp [heξ, Metric.mem_ball, hδ]⟩

open private restrict_relation_gap from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiContinuation

/-- The boundary contradiction for a single available univalent sector. -/
private theorem smallerTerminalScale_of_sector
    (sectorBoundary : FiberSpec.fiberSectorBoundary_type)
    {d : ℕ} {f : RatdefsSpec.Rat d} {u : LimitSpec.FreeUltrafilter}
    {h : HiRescaledSpec.RescaledHistory f u} (hs : HiRescaledSpec.IsSmallerRescaledHistory h)
    {ψ φ v g : ℂ → ℂ}
    (hψ : D12Complex.BiholomorphicPair unitDisk h.kernel ψ φ)
    {ξ : ℂ} {r δ : ℝ} (hξ : ξ ∈ unitCircle) (hr : 0 < r) (hr' : r < 1)
    (hδ : 0 < δ) (hδ' : δ < 1)
    (hF : UnivalentOn (HiSectorsSpec.annularSector ξ r δ) (h.F ∘ ψ))
    (hv : D12Complex.BiholomorphicPair unitDisk (HiSectorsSpec.annularSector ξ r δ) v g) :
    ¬ HasRescaledRelationGap h h.kernel := by
  let S₀ := HiSectorsSpec.annularSector ξ r δ
  let O := ψ '' S₀
  let p := ψ ∘ v
  have hS : S₀ ⊆ unitDisk := by
    intro z hz
    exact Metric.mem_ball.mpr (by simpa only [dist_zero_right] using hz.2.1)
  have hO : O ⊆ h.kernel := by
    rintro _ ⟨z, hz, rfl⟩
    exact hψ.2.2.1 (hS hz)
  have hFhol : HolomorphicOn h.kernel h.F := hs.1.2.2.2.2.2.2.1.1
  obtain ⟨hsc, hFO, hparam, hImage⟩ := disk_image_data (F := h.F) hψ hv hS hO hFhol hF
  let hdata : RadialData h :=
    { domain := O
      subset_kernel := hO
      simply_connected := hsc
      limit_univalent := hFO
      parametrization := p
      parametrization_univalent := hparam
      parametrization_image := hImage }
  have hterm (e : h.terminal = .positiveScale) : False := by
    have hh := hs.2
    rw [e] at hh
    exact hh
  intro hk
  have hgap := restrict_relation_gap (h := h) hO hk
  have hnone := radialBoundaryTest hdata 0 (Or.inr hs) (fun e => (hterm e).elim) hgap
  obtain ⟨_, b, _, _, _, hnull, _, hlimits⟩ :=
    sectorBoundary h.kernel h.F ψ φ hψ ξ r δ hξ hr hr' hδ hδ' hF v g hv
  have hout : ∀ᵐ θ : ℝ ∂volume, HiRadialWeightSpec.radialPoint 1 θ ∉ b '' outerArc ξ δ := by
    filter_upwards [hnone, hlimits] with θ hnb θlimits hθ
    obtain ⟨a, ha, _, x, hx, y, _, _, _, hsrc, htarg, _, _, hdyad⟩ := θlimits hθ
    apply hnb
    refine ⟨x, hx, y, hsrc, radial_nt htarg, ?_, ?_⟩
    · apply liminf_radial_eq_zero
      · intro t
        apply mul_nonneg _ (norm_nonneg _)
        unfold CoverdefsSpec.planeCoveringRadius
        split <;> positivity
      · exact hdyad
    · cases et : h.terminal with
      | positiveScale => exact (hterm et).elim
      | smallerScale => trivial
  apply outerArc_not_angularNull hξ hδ
  apply (hnull _ Subset.rfl).mp
  unfold HiReflectionSpec.angularNull
  simpa only [ae_iff, not_not, HiRadialWeightSpec.radialPoint, Complex.ofReal_one, one_mul,
    preimage] using hout


open private circle_mem from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiReflection

open private sectors_of_orbits from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiSectors
open private FiberOrbits action_full_fiber action_hyperbolic from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiAction
open private puncture_of_orbits from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiPuncture
open private NoBallCollision from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiNonreturn
open private action_without_recurrence from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiContinuation

private theorem gap_and_sector
    (sectors : HiSectorsSpec.rescaledFiberGroup_boundarySectors_type)
    (gap : HiContinuationSpec.rescaledComponentRelationGap_type)
    {d : ℕ} {f : RatdefsSpec.Rat d} {u : LimitSpec.FreeUltrafilter}
    {h : HiRescaledSpec.RescaledHistory f u} (hs : IsSmallerRescaledHistory h) :
    HasRescaledRelationGap h h.kernel ∧
    ∃ (ψ φ : ℂ → ℂ) (ξ : ℂ) (r δ : ℝ),
      D12Complex.BiholomorphicPair unitDisk h.kernel ψ φ ∧
      ξ ∈ unitCircle ∧ 0 < r ∧ r < 1 ∧ 0 < δ ∧ δ < 1 ∧
      UnivalentOn (HiSectorsSpec.annularSector ξ r δ) (h.F ∘ ψ) := by
  have hterm : h.terminal ≠ .positiveScale := by
    intro e
    have hh := hs.2
    rw [e] at hh
    exact hh
  have ha : h.terminal = .positiveScale → ‖h.F 0‖ < (0 : ℝ) ∧ 0 < h.α₀ :=
    fun e => (hterm e).elim
  have hC : HiActionSpec.rescaledFiberDomain_value h 0 = h.kernel := by
    cases e : h.terminal with
    | positiveScale => exact (hterm e).elim
    | smallerScale => simp only [HiActionSpec.rescaledFiberDomain_value, e]
  have hz : (0 : ℂ) ∈ HiActionSpec.rescaledFiberDomain_value h 0 := by
    rw [hC]
    exact mem_connectedComponentIn hs.1.2.2.2.1.2.1
  obtain ⟨ψ, φ, hψ', _⟩ := (action_hyperbolic 0 (Or.inr hs) ha).2 0 hz
  have hψ : D12Complex.BiholomorphicPair unitDisk h.kernel ψ φ := by rwa [hC] at hψ'
  obtain ⟨e₁, e₂, hsectors⟩ := sectors (h := h) 0
    (Or.inr hs) ha ψ φ hψ'
  let E : Set ℂ := {e₁, e₂}
  have hE : E.Countable := ((Set.finite_singleton e₂).insert e₁).countable
  obtain ⟨ξ, hξ, he⟩ : ∃ ξ ∈ unitCircle, ξ ∉ E := by
    by_contra! hsub
    apply outerArc_not_angularNull (ξ := 1) (δ := 1) (circle_mem.mpr norm_one) one_pos
    have hA : (outerArc 1 1).Countable := hE.mono fun z hz => hsub z hz.1
    apply Set.Countable.measure_zero
    have hi : Function.Injective (fun t : ℝ => (t : ℂ) * Complex.I) :=
      fun _ _ eq => Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero eq)
    exact hA.preimage_cexp.preimage hi
  have h₁ : ξ ≠ e₁ := fun eq => he (Or.inl eq)
  have h₂ : ξ ≠ e₂ := fun eq => he (Or.inr (mem_singleton_iff.mpr eq))
  obtain ⟨r, δ, hr, hr', hδ, hδ', _, hF⟩ := hsectors ξ hξ h₁ h₂
  refine ⟨?_, ψ, φ, ξ, r, δ, hψ, hξ, hr, hr', hδ, hδ', hF⟩
  rw [← hC]
  exact gap (h := h) 0 (Or.inr hs) ha

private theorem small_from_sectors
    (boundary : FiberSpec.fiberSectorBoundary_type)
    (sectors : HiSectorsSpec.rescaledFiberGroup_boundarySectors_type)
    (gap : HiContinuationSpec.rescaledComponentRelationGap_type) :
    TrSmallSpec.smallerTerminalScale_type := by
  intro d f u h hs
  obtain ⟨hk, ψ, φ, ξ, r, δ, hψ, hξ, hr, hr', hδ, hδ', hF⟩ :=
    gap_and_sector sectors gap hs
  obtain ⟨v, g, hv⟩ := sector_pair hξ hr hr' hδ hδ'
  exact smallerTerminalScale_of_sector boundary hs hψ hξ hr hr' hδ hδ' hF hv hk

theorem smallerTerminalScale_conditional
    (sectorBoundary : FiberSpec.fiberSectorBoundary_type) :
    TrSmallSpec.smallerTerminalScale_type :=
  small_from_sectors sectorBoundary rescaledFiberGroup_boundarySectors rescaledComponentRelationGap

private theorem paired_scale_tests (nr : NoBallCollision) :
    HiPunctureSpec.rescaledFiberPuncture_type ∧ TrSmallSpec.smallerTerminalScale_type := by
  obtain ⟨aut, gap⟩ := action_without_recurrence nr
  have fib : FiberOrbits := action_full_fiber aut
  exact ⟨puncture_of_orbits fib rescaledFiberGroup_geometry (Or.inr gap),
    small_from_sectors fiberSectorBoundary (sectors_of_orbits rescaledFiberGroup_geometry fib) gap⟩

theorem _root_.«YeChenII».«smallerTerminalScale» : _root_.«YeChenII».«TrSmallSpec».«smallerTerminalScale_type» :=
  small_from_sectors fiberSectorBoundary
    (sectors_of_orbits rescaledFiberGroup_geometry
      (action_full_fiber rescaledZeroLagRelation_automorphism)) rescaledComponentRelationGap

end YeChenII

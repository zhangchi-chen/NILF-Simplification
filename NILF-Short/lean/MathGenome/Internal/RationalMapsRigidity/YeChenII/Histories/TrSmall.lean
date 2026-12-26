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
open Filter Set MeasureTheory
open scoped Topology

noncomputable section

namespace YeChenII

open DiskSpec HiRescaledSpec HiRadialDataSpec HiRadialWeightSpec
  TrRadialEstSpec FiberSpec CoverdefsSpec

private theorem composeDiskPairs {U C : Set ℂ} {ψ φ v g : ℂ → ℂ}
    (hψ : D12Complex.BiholomorphicPair unitDisk C ψ φ)
    (hv : D12Complex.BiholomorphicPair unitDisk U v g)
    (hUD : U ⊆ unitDisk) :
    D12Complex.BiholomorphicPair unitDisk (ψ '' U) (ψ ∘ v) (g ∘ φ) := by
  obtain ⟨hvD, hgU, hvU, hgD, hgv, hvg⟩ := hv
  obtain ⟨hψD, hφC, hψC, hφD, hφψ, hψφ⟩ := hψ
  refine ⟨⟨hvD.1, fun z hz => (hψD.2 _ (hUD (hvU hz))).comp z (hvD.2 _ hz)⟩,
    ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · have he : ψ '' U = C ∩ φ ⁻¹' U := by
      ext z
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨hψC (hUD hx), by
          change φ (ψ x) ∈ U
          rwa [hφψ (hUD hx)]⟩
      · rintro ⟨hz, hx⟩
        exact ⟨φ z, hx, hψφ hz⟩
    rw [he]
    have hcont : ContinuousOn φ C := fun z hz => (hφC.2 z hz).continuousAt.continuousWithinAt
    exact hcont.isOpen_inter_preimage hφC.1 hgU.1
  · rintro _ ⟨z, hz, rfl⟩
    exact (hgU.2 _ (by simpa only [hφψ (hUD hz)] using hz)).comp _
      (hφC.2 _ (hψC (hUD hz)))
  · intro z hz
    exact ⟨v z, hvU hz, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩
    simpa only [Function.comp_apply, hφψ (hUD hz)] using hgD hz
  · intro z hz
    simpa only [Function.comp_apply, hφψ (hUD (hvU hz))] using hgv hz
  · rintro _ ⟨z, hz, rfl⟩
    simp only [Function.comp_apply, hφψ (hUD hz), hvg hz]

private theorem diskPairSimplyConnected {C : Set ℂ} {ψ φ : ℂ → ℂ}
    (h : D12Complex.BiholomorphicPair unitDisk C ψ φ) : IsSimplyConnected C := by
  obtain ⟨hψ, hφ, hψC, hφD, hφψ, hψφ⟩ := h
  let e : unitDisk ≃ₜ C :=
    { toFun := fun z => ⟨ψ z, hψC z.property⟩
      invFun := fun z => ⟨φ z, hφD z.property⟩
      left_inv := fun z => Subtype.ext (hφψ z.property)
      right_inv := fun z => Subtype.ext (hψφ z.property)
      continuous_toFun := by
        apply Continuous.subtype_mk
        exact continuousOn_iff_continuous_domRestrict.mp
          (fun z hz => (hψ.2 z hz).continuousAt.continuousWithinAt)
      continuous_invFun := by
        apply Continuous.subtype_mk
        exact continuousOn_iff_continuous_domRestrict.mp
          (fun z hz => (hφ.2 z hz).continuousAt.continuousWithinAt) }
  have : ContractibleSpace unitDisk := Metric.contractibleSpace_ball (x := (0 : ℂ)) one_pos
  exact e.symm.toHomotopyEquiv.simplyConnectedSpace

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
    False := by
  let S₀ := HiSectorsSpec.annularSector ξ r δ
  let O := ψ '' S₀
  let p := ψ ∘ v
  have hS : S₀ ⊆ unitDisk := by
    intro z hz
    exact Metric.mem_ball.mpr (by simpa only [dist_zero_right] using hz.2.1)
  have hp : D12Complex.BiholomorphicPair unitDisk O p (g ∘ φ) :=
    composeDiskPairs hψ hv hS
  have hO : O ⊆ h.kernel := by
    rintro _ ⟨z, hz, rfl⟩
    exact hψ.2.2.1 (hS hz)
  have hFhol : HolomorphicOn h.kernel h.F := hs.1.2.2.2.2.2.2.1.1
  let hdata : RadialData h :=
    { domain := O
      subset_kernel := hO
      simply_connected := diskPairSimplyConnected hp
      limit_univalent := ⟨⟨hp.2.1.1, fun z hz => hFhol.2 z (hO hz)⟩, by
        change InjOn h.F (ψ '' S₀)
        rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ heq
        exact congrArg ψ (hF.2 hx hy heq)⟩
      parametrization := p
      parametrization_univalent := ⟨hp.1, hp.2.2.2.2.1.injOn⟩
      parametrization_image := (show SurjOn p unitDisk O from fun z hz =>
        ⟨(g ∘ φ) z, hp.2.2.2.1 hz, hp.2.2.2.2.2 hz⟩).image_eq_of_mapsTo hp.2.2.1 }
  have hterm (e : h.terminal = .positiveScale) : False := by
    have hh := hs.2
    rw [e] at hh
    exact hh
  have hgapB : HasRescaledRelationGap h h.kernel := by
    have hg := rescaledComponentRelationGap (h := h) 0 (Or.inr hs) (fun e => (hterm e).elim)
    cases e : h.terminal with
    | positiveScale => exact (hterm e).elim
    | smallerScale => simpa only [e] using hg
  obtain ⟨_, σ, hσ, hsep⟩ := hgapB
  have hgap : HasRescaledRelationGap h hdata.domain :=
    ⟨hO, σ, hσ, fun j V a b hj ha hV hmaps hrel =>
      hsep j V a b hj ha (hV.trans hO) (fun z hz => hO (hmaps hz)) hrel⟩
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



open private sourceKernel_geometry from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiSourceCompact

private theorem smallerKernelDiskPair {d : ℕ} {f : RatdefsSpec.Rat d}
    {u : LimitSpec.FreeUltrafilter} {h : HiRescaledSpec.RescaledHistory f u}
    (hs : HiRescaledSpec.IsSmallerRescaledHistory h) :
    ∃ ψ φ, D12Complex.BiholomorphicPair unitDisk h.kernel ψ φ := by
  classical
  let x := fun n => (h.levels.history n).source
  let c : ℕ → D12Complex.SphereCoordinate := fun n =>
    if x n ∈ (D12Complex.sphereCoordinate h.sourceCoord).source then h.sourceCoord
    else if x n = sphereInfty then .reciprocal else .finite
  have hc (n : ℕ) : x n ∈ (D12Complex.sphereCoordinate (c n)).source := by
    dsimp only [c]
    split_ifs with hh hi
    · exact hh
    · change x n ≠ D12Complex.sphereFinite 0
      rw [hi]
      exact (OnePoint.coe_ne_infty (0 : ℂ)).symm
    · exact hi
  have hk := hs.1.2.2.2.1
  have hG : HiSourceCompactSpec.SourceKernelData h.levels c
      (fun _ => h.sourcePhase) h.complementLimit := by
    refine ⟨hc, hk.1, ?_⟩
    obtain ⟨x₀, hx₀, hxlim, hsource⟩ := hs.1.2.2.1
    intro ε hε
    filter_upwards [hk.2.2 ε hε, hsource] with n hn hsn
    have he : c n = h.sourceCoord := ite_eq_left hsn.1
    have hscale : h.sourceScale n = HiSourceCompactSpec.sourceRadius (h.levels.history n) := by
      simp [HiRescaledSpec.RescaledHistory.sourceScale, HiSourceCompactSpec.sourceRadius,
        HiSourceCompactSpec.sourceLevel, HiLevelSequenceSpec.LevelHistory.radius,
        HiLevelSequenceSpec.LevelHistory.mark, RatdefsSpec.ratIterate]
    simpa only [he, ← hscale, HiSourceCompactSpec.sourceLevel] using hn
  obtain ⟨h0, hdom, hhyper⟩ := sourceKernel_geometry hG
  have hm : (0 : ℂ) ∈ h.kernel := mem_connectedComponentIn h0
  obtain ⟨ψ, hψ⟩ := hhyper.2 0 hm
  have hcov := hψ.2.1
  have hcc := hdom.2.2.connectedComponentIn hm
  rw [hcc] at hcov
  have hcov' : LiftSpec.HolomorphicCover (E := .plane) (B := .plane) unitDisk h.kernel ψ :=
    hcov
  have hD : (0 : ℂ) ∈ unitDisk := Metric.mem_ball_self one_pos
  have hsc := smallerSourceSimplyConnected h hs
  obtain ⟨φ, hφ, hφD, hφ0, hψφ, _⟩ :=
    Lift.pointed_holomorphic_lift (A := .plane) hsc hcov'
      (show GermSpec.Holomorphic (M := .plane) (N := .plane) h.kernel (id : ℂ → ℂ) from
        ⟨hdom.2.1, fun _ _ => differentiableAt_id⟩)
      (mapsTo_id _) hm hD hψ.2.2
  have hψB := hcov.2.2.1.1
  have hφψ : LeftInvOn φ ψ unitDisk := by
    obtain ⟨g, _, _, _, _, huniq⟩ :=
      Lift.pointed_holomorphic_lift (A := .plane) Lift.unitDisk_simplyConnected hcov'
        hcov'.1 hψB hD hD rfl
    have hcont : ContinuousOn (φ ∘ ψ) unitDisk := fun z hz =>
      ((hφ.2 _ (hψB hz)).comp z (hcov.1.2 _ hz)).continuousAt.continuousWithinAt
    have h₁ := huniq (φ ∘ ψ) hcont (hφD.comp hψB)
      (show φ (ψ 0) = 0 by rw [hψ.2.2, hφ0])
      (fun z hz => hψφ (hψB hz))
    have h₂ := huniq id continuousOn_id (mapsTo_id _) rfl (fun _ _ => rfl)
    exact h₁.trans h₂.symm
  exact ⟨ψ, φ, hcov.1, hφ, hψB, hφD, hφψ, hψφ⟩

open private circle_mem from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiReflection

/-- Proposition 14.7 conditional on the sector boundary theorem. -/
theorem smallerTerminalScale_conditional
    (sectorBoundary : FiberSpec.fiberSectorBoundary_type) :
    TrSmallSpec.smallerTerminalScale_type := by
  intro d f u h hs
  obtain ⟨ψ, φ, hψ⟩ := smallerKernelDiskPair hs
  have hterm : h.terminal ≠ .positiveScale := by
    intro e
    have hh := hs.2
    rw [e] at hh
    exact hh
  have hψ' : D12Complex.BiholomorphicPair unitDisk
      (HiActionSpec.rescaledFiberDomain_value h 0) ψ φ := by
    cases e : h.terminal with
    | positiveScale => exact (hterm e).elim
    | smallerScale => simpa [HiActionSpec.rescaledFiberDomain_value, e] using hψ
  obtain ⟨e₁, e₂, hsectors⟩ := rescaledFiberGroup_boundarySectors (h := h) 0
    (Or.inr hs) (fun e => (hterm e).elim) ψ φ hψ'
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
  obtain ⟨v, g, hv⟩ := sector_pair hξ hr hr' hδ hδ'
  exact smallerTerminalScale_of_sector sectorBoundary hs hψ hξ hr hr' hδ hδ' hF hv

end YeChenII

theorem _root_.«YeChenII».«smallerTerminalScale» : _root_.«YeChenII».«TrSmallSpec».«smallerTerminalScale_type» :=
  @_root_.«YeChenII».«smallerTerminalScale_conditional» (@_root_.«YeChenII».«fiberSectorBoundary»)

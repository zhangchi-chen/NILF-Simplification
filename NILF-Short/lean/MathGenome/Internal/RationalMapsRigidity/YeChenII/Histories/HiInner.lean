import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiInner
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.Fiber
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiContinuation
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiDiscreteAffine
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.ClCentralizer
import Mathlib.Analysis.Complex.Liouville
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.Relation
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiSourceCompact
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Radius
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.OpenMapping
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch12.RiemannMapping
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch10.ClassicalDomains
import Mathlib.Topology.Instances.EReal.Lemmas

import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.Fiber
open Set Filter MeasureTheory
open scoped Topology

noncomputable section

namespace YeChenII

open DiskSpec HiInnerSpec HiReflectionSpec HiRadialWeightSpec HiRescaledSpec
open FiberSpec HiContinuationSpec HiRadialDataSpec TrRadialEstSpec LimitSpec RatdefsSpec
local notation "planeCoveringRadius" => CoverdefsSpec.planeCoveringRadius

private theorem disk_mem_iff {z : ℂ} {s : ℝ} : z ∈ disk 0 s ↔ ‖z‖ < s := by
  simp [DiskSpec.disk, Metric.mem_ball, dist_zero_right]

private theorem circle_mem_iff {z : ℂ} : z ∈ unitCircle ↔ ‖z‖ = 1 := by
  change z ∈ frontier (Metric.ball (0 : ℂ) 1) ↔ _
  rw [frontier_ball _ one_ne_zero]
  simp

private theorem norm_radial (t θ : ℝ) : ‖HiRadialWeightSpec.radialPoint t θ‖ = |t| := by
  simp [HiRadialWeightSpec.radialPoint, Complex.norm_exp, Complex.mul_re]

private theorem radial_eventually_disk (θ : ℝ) :
    ∀ᶠ t : ℝ in 𝓝[<] 1, HiRadialWeightSpec.radialPoint t θ ∈ unitDisk := by
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht
  exact disk_mem_iff.mpr (by rw [norm_radial, abs_of_pos ht.1]; exact ht.2)

open private radial_nt sector_pair from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.Fiber
private theorem positiveComponent_limit_frontier {d : ℕ} {f : Rat d} {u : FreeUltrafilter}
    {h : HiRescaledSpec.RescaledHistory f u} {α : ℝ} {x y : ℂ} {l : Filter ℝ} [NeBot l]
    {z : ℝ → ℂ}
    (hF : HolomorphicOn h.kernel h.F) (hx : x ∈ frontier (h.positiveComponent α))
    (hC : ∀ᶠ t in l, z t ∈ h.positiveComponent α)
    (hz : Tendsto z l (𝓝 x)) (hy : Tendsto (h.F ∘ z) l (𝓝 y)) (hyα : y ∈ disk 0 α) :
    x ∈ frontier h.kernel := by
  let D := h.kernel ∩ h.F ⁻¹' disk 0 α
  have hsub : h.positiveComponent α ⊆ h.kernel :=
    connectedComponentIn_subset D 0 |>.trans inter_subset_left
  have hclosure : x ∈ closure h.kernel :=
    (closure_mono hsub) hx.1
  refine ⟨hclosure, ?_⟩
  intro hi
  have hxB := interior_subset hi
  have hyx := tendsto_nhds_unique ((hF.2 x hxB).continuousAt.tendsto.comp hz) hy
  have hcont : ContinuousOn h.F h.kernel :=
    fun a ha => (hF.2 a ha).continuousAt.continuousWithinAt
  have ho : IsOpen D := hcont.isOpen_inter_preimage hF.1 Metric.isOpen_ball
  have hxD : x ∈ D := ⟨hxB, by simpa [hyx] using hyα⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp ho x hxD
  obtain ⟨t, htC, htball⟩ :=
    (hC.and (hz.eventually (Metric.ball_mem_nhds x hε))).exists
  have hballC : Metric.ball x ε ⊆ h.positiveComponent α := by
    rw [HiRescaledSpec.RescaledHistory.positiveComponent,
      connectedComponentIn_eq htC]
    exact (convex_ball x ε).isPreconnected.subset_connectedComponentIn htball hball
  exact hx.2 (mem_interior_iff_mem_nhds.mpr
    (mem_of_superset (Metric.ball_mem_nhds x hε) hballC))

private theorem positive_inner_shift {d : ℕ} {f : Rat d} {u : FreeUltrafilter}
    {h : HiRescaledSpec.RescaledHistory f u} {α : ℝ} {y : ℂ}
    (hp : IsPositiveRescaledHistory h) (hα : α < h.α₀) (hy : y ∈ disk 0 α) :
    HasRadialShift h α y := by
  obtain ⟨ε, hε, hεsub⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball y hy
  refine ⟨ε, hε, fun _ => 0, ?_⟩
  obtain ⟨lower, upper, htarget⟩ := hp.1.2.2.2.2.2.1
  filter_upwards [htarget] with n hn
  have hbig : disk 0 α ⊆ Metric.closedBall (0 : ℂ) (4 * h.α₀) := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right]
    have hzz := disk_mem_iff.mp hz
    linarith [norm_nonneg z]
  have him : h.terminalChart n '' disk y ε ⊆ h.terminalChart n '' disk 0 α :=
    image_mono hεsub
  refine ⟨him.trans ?_, ?_⟩
  · have heq : h.terminalChart = h.referenceChart := by
      unfold HiRescaledSpec.RescaledHistory.terminalChart
      rw [hp.2.1]
    rw [heq]
    exact (image_mono hbig).trans hn.2.2.2.2.2.2.2.2.2.1
  · intro z hz
    simpa [RatdefsSpec.ratIterate] using him hz

private theorem positiveComponent_maps {d : ℕ} {f : Rat d} {u : FreeUltrafilter}
    (h : HiRescaledSpec.RescaledHistory f u) (α : ℝ) :
    MapsTo h.F (h.positiveComponent α) (disk 0 α) :=
  fun _ hz => (connectedComponentIn_subset _ _ hz).2

private theorem inner_of_boundary_limits {d : ℕ} {f : Rat d} {u : FreeUltrafilter}
    {h : HiRescaledSpec.RescaledHistory f u} {α : ℝ} {ψ φ : ℂ → ℂ}
    (hp : IsPositiveRescaledHistory h) (hα : ‖h.F 0‖ < α)
    (hψ : D12Complex.BiholomorphicPair unitDisk (h.positiveComponent α) ψ φ)
    (hboundary : ∀ᵐ θ : ℝ ∂volume, ∃ y : ℂ, α ≤ ‖y‖ ∧
      nontangentialLimit (h.F ∘ ψ) unitDisk (HiRadialWeightSpec.radialPoint 1 θ) y) :
    let G := fun z => h.F (ψ z) / (α : ℂ)
    HolomorphicOn unitDisk G ∧ MapsTo G unitDisk unitDisk ∧
      ∀ᵐ θ : ℝ ∂volume, ∃ w ∈ unitCircle,
        nontangentialLimit G unitDisk (HiRadialWeightSpec.radialPoint 1 θ) w := by
  dsimp only
  have hαpos : 0 < α := (norm_nonneg _).trans_lt hα
  have hmap := (positiveComponent_maps h α).comp hψ.2.2.1
  have hF : HolomorphicOn h.kernel h.F := hp.1.2.2.2.2.2.2.1.1
  refine ⟨⟨hψ.1.1, fun z hz => ?_⟩, fun z hz => ?_, ?_⟩
  · exact ((hF.2 _ ((connectedComponentIn_subset _ _ (hψ.2.2.1 hz)).1)).comp z
      (hψ.1.2 z hz)).div_const _
  · simpa [DiskSpec.unitDisk, disk_mem_iff, norm_div, Complex.norm_real,
      abs_of_pos hαpos, div_lt_one hαpos] using disk_mem_iff.mp (hmap hz)
  · filter_upwards [hboundary] with θ hθ
    obtain ⟨y, hy, hlim⟩ := hθ
    have hle : ‖y‖ ≤ α :=
      le_of_tendsto (radial_nt hlim).norm <|
        (radial_eventually_disk θ).mono fun t ht => (disk_mem_iff.mp (hmap ht)).le
    have hnorm : ‖y‖ = α := le_antisymm hle hy
    refine ⟨y / (α : ℂ), circle_mem_iff.mpr ?_, fun M hM => ?_⟩
    · simp [Complex.norm_real, abs_of_pos hαpos, hnorm, ne_of_gt hαpos]
    · exact (hlim M hM).div_const _


private theorem dyadicRadius_tendsto : Tendsto TrRadialEstSpec.dyadicRadius atTop (𝓝[<] 1) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun m => ?_⟩
  · change Tendsto (fun m : ℕ => 1 - ((2 : ℝ) ^ m)⁻¹) atTop (𝓝 1)
    simpa [inv_pow, one_div] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num))
  · exact sub_lt_self _ (inv_pos.mpr (pow_pos (by norm_num : (0 : ℝ) < 2) _))

private theorem radius_liminf_of_dyadic {P Q : ℝ → ℝ} {K : ℝ}
    (hP : ∀ t, 0 ≤ P t)
    (hle : ∀ᶠ t in 𝓝[<] (1 : ℝ), P t ≤ K * Q t)
    (hd : Tendsto (Q ∘ TrRadialEstSpec.dyadicRadius) atTop (𝓝 0)) :
    liminf (fun t => (P t : EReal)) (𝓝[<] (1 : ℝ)) = 0 := by
  have hseq : Tendsto (P ∘ TrRadialEstSpec.dyadicRadius) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun _ => (0 : ℝ)) (h := fun m => K * Q (TrRadialEstSpec.dyadicRadius m))
      tendsto_const_nhds (by simpa using hd.const_mul K)
      (Eventually.of_forall fun m => hP _)
    exact dyadicRadius_tendsto.eventually hle
  have hcoe : Tendsto (fun m => (P (TrRadialEstSpec.dyadicRadius m) : EReal)) atTop (𝓝 0) := by
    simpa using EReal.tendsto_coe.mpr hseq
  apply le_antisymm
  · rw [← hcoe.liminf_eq]
    exact dyadicRadius_tendsto.liminf_le_liminf_comp
  · exact le_liminf_of_le (h := Eventually.of_forall fun t => by exact_mod_cast hP t)

private theorem radial1_arg {a : ℂ} (ha : a ∈ unitCircle) :
    HiRadialWeightSpec.radialPoint 1 (Complex.arg a) = a := by
  simpa [HiRadialWeightSpec.radialPoint, circle_mem_iff.mp ha] using Complex.norm_mul_exp_arg_mul_I a

private theorem nontangential_unique {g : ℂ → ℂ} {a y w : ℂ} (ha : a ∈ unitCircle)
    (hy : nontangentialLimit g unitDisk a y) (hw : nontangentialLimit g unitDisk a w) :
    y = w := by
  rw [← radial1_arg ha] at hy hw
  exact tendsto_nhds_unique (radial_nt hy) (radial_nt hw)

private theorem planeCoveringRadius_nonneg (B : Set ℂ) (z : ℂ) :
    0 ≤ planeCoveringRadius B z := by
  classical
  unfold CoverdefsSpec.planeCoveringRadius
  split <;> positivity


private theorem simplyConnected_of_disk_pair {O : Set ℂ} {p q : ℂ → ℂ}
    (hp : D12Complex.BiholomorphicPair unitDisk O p q) :
    IsSimplyConnected O := by
  let e : unitDisk ≃ₜ O :=
    { toFun := fun w => ⟨p w, hp.2.2.1 w.2⟩
      invFun := fun w => ⟨q w, hp.2.2.2.1 w.2⟩
      left_inv := fun w => Subtype.ext (hp.2.2.2.2.1 w.2)
      right_inv := fun w => Subtype.ext (hp.2.2.2.2.2 w.2)
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        apply continuousOn_iff_continuous_domRestrict.mp
        exact fun w hw => (hp.1.2 w hw).continuousAt.continuousWithinAt
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        apply continuousOn_iff_continuous_domRestrict.mp
        exact fun w hw => (hp.2.1.2 w hw).continuousAt.continuousWithinAt }
  have : SimplyConnectedSpace unitDisk := Lift.unitDisk_simplyConnected
  exact e.symm.toHomotopyEquiv.simplyConnectedSpace

set_option maxHeartbeats 800000 in
private theorem positiveSector_angularNull
    (sectorBoundary : fiberSectorBoundary_type)
    (boundaryTest : TrRadialSpec.radialBoundaryTest_type)
    {d : ℕ} {f : Rat d} {u : FreeUltrafilter} {h : HiRescaledSpec.RescaledHistory f u}
    {α : ℝ} (hp : IsPositiveRescaledHistory h) (hα : α < h.α₀)
    {ψ φ : ℂ → ℂ} {ξ : ℂ} {r δ : ℝ} (hξ : ξ ∈ unitCircle)
    (hr : 0 < r) (hr₁ : r < 1) (hδ : 0 < δ) (hδ₁ : δ < 1)
    (hψ : D12Complex.BiholomorphicPair unitDisk (h.positiveComponent α) ψ φ)
    (hG : UnivalentOn (HiSectorsSpec.annularSector ξ r δ) (h.F ∘ ψ))
    {v g : ℂ → ℂ} (hv : D12Complex.BiholomorphicPair unitDisk
      (HiSectorsSpec.annularSector ξ r δ) v g)
    (hgap : HasRescaledRelationGap h (h.positiveComponent α))
    (hcompare : ∀ (θ : ℝ) (y : ℂ), y ∈ disk 0 α →
      Tendsto (fun t : ℝ => h.F (ψ (v (HiRadialWeightSpec.radialPoint t θ)))) (𝓝[<] 1) (𝓝 y) →
      ∃ K : ℝ, ∀ᶠ t : ℝ in 𝓝[<] 1,
        planeCoveringRadius h.kernel (ψ (v (HiRadialWeightSpec.radialPoint t θ))) ≤
          K * planeCoveringRadius (h.positiveComponent α) (ψ (v (HiRadialWeightSpec.radialPoint t θ)))) :
    angularNull {a ∈ outerArc ξ δ | ∃ y ∈ disk 0 α,
      nontangentialLimit (h.F ∘ ψ) unitDisk a y} := by
  let C := h.positiveComponent α
  let S := HiSectorsSpec.annularSector ξ r δ
  let U := ψ ∘ v
  have hSD : S ⊆ unitDisk := fun z hz => disk_mem_iff.mpr hz.2.1
  have hUC : MapsTo U unitDisk C := hψ.2.2.1.comp ((fun z hz => hSD (hv.2.2.1 hz)))
  have hOC : ψ '' S ⊆ C := fun _ ⟨a, ha, he⟩ => he ▸ hψ.2.2.1 (hSD ha)
  have hCB : C ⊆ h.kernel := (connectedComponentIn_subset _ _).trans inter_subset_left
  have hVinj : InjOn v unitDisk := hv.2.2.2.2.1.injOn
  have hψinj : InjOn ψ unitDisk := hψ.2.2.2.2.1.injOn
  have hOpen : IsOpen (ψ '' S) := by
    have heq : ψ '' S = C ∩ φ ⁻¹' S := by
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨hψ.2.2.1 (hSD hw), by simpa [hψ.2.2.2.2.1 (hSD hw)] using hw⟩
      · rintro ⟨hz, hz'⟩
        exact ⟨φ z, hz', hψ.2.2.2.2.2 hz⟩
    rw [heq]
    have hCopen : IsOpen C := hψ.2.1.1
    have hc : ContinuousOn φ C := fun a ha => (hψ.2.1.2 a ha).continuousAt.continuousWithinAt
    exact hc.isOpen_inter_preimage hCopen hv.2.1.1
  have hInj : InjOn h.F (ψ '' S) := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
    exact congrArg ψ (hG.2 ha hb hab)
  have hImage : U '' unitDisk = ψ '' S := by
    change (ψ ∘ v) '' unitDisk = ψ '' S
    have hVimage : v '' unitDisk = S :=
      Subset.antisymm hv.2.2.1.image_subset
        (fun z hz => ⟨g z, hv.2.2.2.1 hz, hv.2.2.2.2.2 hz⟩)
    rw [image_comp, hVimage]
  have hpair : D12Complex.BiholomorphicPair unitDisk (ψ '' S) U (g ∘ φ) := by
    refine ⟨⟨hv.1.1, fun z hz =>
      (hψ.1.2 _ (hSD (hv.2.2.1 hz))).comp z (hv.1.2 z hz)⟩,
      ⟨hOpen, ?_⟩, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨a, ha, rfl⟩
      exact (hv.2.1.2 _ (by simpa only [hψ.2.2.2.2.1 (hSD ha)] using ha)).comp _
        (hψ.2.1.2 _ (hψ.2.2.1 (hSD ha)))
    · rw [mapsTo_iff_image_subset, hImage]
    · rintro _ ⟨a, ha, rfl⟩
      exact hv.2.2.2.1 (by simpa only [hψ.2.2.2.2.1 (hSD ha)] using ha)
    · intro z hz
      simpa only [U, Function.comp_apply, hψ.2.2.2.2.1 (hSD (hv.2.2.1 hz))] using
        hv.2.2.2.2.1 hz
    · rintro _ ⟨a, ha, rfl⟩
      simp only [U, Function.comp_apply, hψ.2.2.2.2.1 (hSD ha), hv.2.2.2.2.2 ha]
  let data : RadialData h :=
    { domain := ψ '' S
      subset_kernel := hOC.trans hCB
      simply_connected := simplyConnected_of_disk_pair hpair
      limit_univalent := ⟨⟨hOpen, fun z hz => hp.1.2.2.2.2.2.2.1.1.2 z (hCB (hOC hz))⟩, hInj⟩
      parametrization := U
      parametrization_univalent := ⟨⟨hv.1.1, fun z hz =>
        (hψ.1.2 _ (hSD (hv.2.2.1 hz))).comp z (hv.1.2 _ hz)⟩,
        hψinj.comp hVinj ((fun z hz => hSD (hv.2.2.1 hz)))⟩
      parametrization_image := hImage }
  obtain ⟨_, b, hb, hbI, _, hbNull, _, hae⟩ :=
    sectorBoundary C h.F ψ φ hψ ξ r δ hξ hr hr₁ hδ hδ₁ hG v g hv
  let A := {a ∈ outerArc ξ δ | ∃ y ∈ disk 0 α,
      nontangentialLimit (h.F ∘ ψ) unitDisk a y}
  have hA : A ⊆ outerArc ξ δ := fun _ ha => ha.1
  apply (hbNull A hA).mp
  apply measure_eq_zero_iff_ae_notMem.mpr
  have hgapO : HasRescaledRelationGap h data.domain := by
    refine ⟨hOC.trans hCB, hgap.2.choose, hgap.2.choose_spec.1, ?_⟩
    intro j V a c hj ha hV hmap hrel
    exact hgap.2.choose_spec.2 j V a c hj ha (hV.trans hOC) (fun _ hz => hOC (hmap hz)) hrel
  have htest := boundaryTest data α (Or.inl hp) (fun _ => hα) hgapO
  filter_upwards [hae, htest] with θ hθ hgood hθA
  change Complex.exp ((θ : ℂ) * Complex.I) ∈ b '' A at hθA
  have hθA' : HiRadialWeightSpec.radialPoint 1 θ ∈ b '' A := by simpa [HiRadialWeightSpec.radialPoint] using hθA
  have hθE := image_mono hA hθA'
  obtain ⟨a, ha, hba⟩ := hθA'
  obtain ⟨a', ha', hba', x, hx, y, _, hFy, _, hux, hUy, _, hd⟩ :=
    hθ hθE
  have haa : a' = a := hbI ha' ha.1 (hba'.trans hba.symm)
  obtain ⟨w, hw, hFw⟩ := ha.2
  have hyw : y = w := nontangential_unique ha.1.1 (haa ▸ hFy) hFw
  have hy : y ∈ disk 0 α := hyw ▸ hw
  have hyRad := radial_nt hUy
  obtain ⟨K, hK⟩ := hcompare θ y hy hyRad
  have hfront := positiveComponent_limit_frontier hp.1.2.2.2.2.2.2.1.1 hx
    ((radial_eventually_disk θ).mono fun _ ht => hUC ht) hux hyRad hy
  apply hgood
  refine ⟨x, hfront, y, hux, hyRad, ?_, ?_⟩
  · let P := fun t => planeCoveringRadius h.kernel (U (HiRadialWeightSpec.radialPoint t θ)) *
        ‖deriv h.F (U (HiRadialWeightSpec.radialPoint t θ))‖
    let Q := fun t => planeCoveringRadius C (U (HiRadialWeightSpec.radialPoint t θ)) *
        ‖deriv h.F (U (HiRadialWeightSpec.radialPoint t θ))‖
    change liminf (fun t => (P t : EReal)) _ = 0
    apply radius_liminf_of_dyadic (P := P) (Q := Q) (K := K)
    · exact fun _ => mul_nonneg (planeCoveringRadius_nonneg _ _) (norm_nonneg _)
    · filter_upwards [hK] with t ht
      dsimp [P, Q, U]
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right ht (norm_nonneg _)
    · exact hd.2
  · rw [hp.2.1]
    exact positive_inner_shift hp hα hy



/-- Restrict a pointed source cover to a uniform subdisk when its image
center stays close to an interior point of the target disk. -/
private theorem component_radius_near_target
    {B T : Set ℂ} {F : ℂ → ℂ} {α : ℝ} {y : ℂ}
    (hT : CoverdefsSpec.IsPlaneHyperbolic T)
    (hTc : IsPreconnected T) (hF : HolomorphicOn B F) (hFT : MapsTo F B T)
    (hΔ : disk 0 α ⊆ T) (hy : y ∈ disk 0 α)
    {C : Set ℂ} (hC : CoverdefsSpec.IsPlaneHyperbolic C)
    (hcomp : ∃ z₀, C = connectedComponentIn (B ∩ F ⁻¹' disk 0 α) z₀) :
    ∃ K : ℝ, ∃ V ∈ 𝓝 y, ∀ z ∈ C, F z ∈ V →
      planeCoveringRadius B z ≤ K * planeCoveringRadius C z := by
  obtain ⟨z₀, rfl⟩ := hcomp
  let C := connectedComponentIn (B ∩ F ⁻¹' disk 0 α) z₀
  have hCB : C ⊆ B := (connectedComponentIn_subset _ _).trans inter_subset_left
  have hzero : (0 : ℂ) ∈ unitDisk := Metric.mem_ball_self zero_lt_one
  obtain ⟨q, hq⟩ := hT.2 y (hΔ hy)
  have hq' : RadiusSpec.PointedDiskCover (M := .plane) T y q := hq
  have hT_eq : connectedComponentIn T y = T :=
    Subset.antisymm (connectedComponentIn_subset _ _)
      (hTc.subset_connectedComponentIn (hΔ hy) (Subset.rfl))
  have hqcover : LiftSpec.HolomorphicCover (E := .plane) (B := .plane) unitDisk T q := by
    simpa only [hT_eq] using hq'.2.1
  have hqcont : ContinuousAt q 0 := (hq'.2.1.1.2 0 hzero).continuousAt
  have hNb : q ⁻¹' disk 0 α ∈ 𝓝 (0 : ℂ) :=
    hqcont (Metric.isOpen_ball.mem_nhds (show q 0 ∈ disk 0 α from hq'.2.2.symm ▸ hy))
  obtain ⟨ε, hε, hεq⟩ := Metric.mem_nhds_iff.mp hNb
  let ρ := min (ε / 8) (1 / 2)
  have hρ : 0 < ρ := lt_min (by positivity) (by norm_num)
  have hρ₁ : ρ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hρε : 3 * ρ ≤ ε := by
    have := min_le_left (ε / 8) (1 / 2 : ℝ)
    dsimp [ρ]
    linarith
  obtain ⟨η, hη, hηsub⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball y hy
  let D := Metric.ball y η
  have hDsc : IsSimplyConnected D := by
    let : ContractibleSpace D :=
      (convex_ball y η).contractibleSpace ⟨y, Metric.mem_ball_self hη⟩
    change SimplyConnectedSpace D
    infer_instance
  obtain ⟨W, g, _, hWD, hg0, hgH, hgW, _, _, hqg⟩ :=
    Lift.holomorphic_sheet (E := .plane) (B := .plane) hqcover (Metric.isOpen_ball : IsOpen D) hDsc
      (hηsub.trans hΔ) (Metric.mem_ball_self hη) hzero hq'.2.2
  have hgN : g ⁻¹' Metric.ball 0 ρ ∈ 𝓝 y :=
    ((hgH.2 y (Metric.mem_ball_self hη)).continuousAt)
      (show Metric.ball (0 : ℂ) ρ ∈ 𝓝 (g y) from hg0.symm ▸ Metric.ball_mem_nhds 0 hρ)
  refine ⟨ρ⁻¹, D ∩ g ⁻¹' Metric.ball 0 ρ,
    inter_mem (Metric.ball_mem_nhds y hη) hgN, ?_⟩
  intro z hz hyz
  by_cases hp : ∃ p, CoverdefsSpec.IsPlanePointedDiskCover B z p
  swap
  · have hzeroRadius : planeCoveringRadius B z = 0 := by
      unfold CoverdefsSpec.planeCoveringRadius
      rw [dite_eq_right hp]
    exact hzeroRadius ▸ mul_nonneg (inv_nonneg.mpr hρ.le) (planeCoveringRadius_nonneg C z)
  obtain ⟨p, hp'⟩ := hp
  have hpB : MapsTo p unitDisk B :=
    fun a ha => connectedComponentIn_subset _ _ (hp'.2.1.2.2.1.choose ha)
  have hFp : HolomorphicOn unitDisk (F ∘ p) :=
    ⟨Metric.isOpen_ball, fun w hw => (hF.2 _ (hpB hw)).comp w (hp'.2.1.1.2 w hw)⟩
  obtain ⟨L, hL, hLD, hL0, hLift, _⟩ :=
    Lift.pointed_holomorphic_lift (A := .plane) (E := .plane) (B := .plane) Lift.unitDisk_simplyConnected hqcover
      hFp (hFT.comp hpB) hzero (hWD (hgW hyz.1))
      (by simpa only [Function.comp_apply, hp'.2.2] using hqg hyz.1)
  have hClose (w : ℂ) (hw : w ∈ unitDisk) : dist (L w) (L 0) ≤ 2 * ‖w‖ := by
    have hmaps : MapsTo L unitDisk (Metric.closedBall (L 0) 2) := by
      intro a ha
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact (norm_sub_le _ _).trans (by
        have h₁ := disk_mem_iff.mp (hLD ha)
        have h₂ := disk_mem_iff.mp (hLD hzero)
        linarith)
    simpa [unitDisk, disk, dist_zero_right] using
      Complex.dist_le_div_mul_dist_of_mapsTo_ball
        (fun a ha => (hL.2 a ha).differentiableWithinAt) hmaps hw
  let P := fun a : ℂ => p ((ρ : ℂ) * a)
  have hscale (a : ℂ) (ha : a ∈ unitDisk) : ‖(ρ : ℂ) * a‖ < ρ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
    simpa using mul_lt_mul_of_pos_left (disk_mem_iff.mp ha) hρ
  have hP0 : P 0 = z := by simpa [P] using hp'.2.2
  have hPD : MapsTo P unitDisk (B ∩ F ⁻¹' disk 0 α) := by
    intro a ha
    have hw : (ρ : ℂ) * a ∈ unitDisk := disk_mem_iff.mpr ((hscale a ha).trans hρ₁)
    refine ⟨hpB hw, ?_⟩
    change F (p ((ρ : ℂ) * a)) ∈ disk 0 α
    change (F ∘ p) ((ρ : ℂ) * a) ∈ disk 0 α
    rw [← hLift hw]
    apply hεq
    rw [Metric.mem_ball, dist_zero_right]
    have hLnorm : ‖L 0‖ < ρ := by
      rw [hL0]
      simpa [Metric.mem_ball, dist_zero_right] using hyz.2
    have hc := hClose _ hw
    rw [dist_eq_norm] at hc
    calc
      ‖L ((ρ : ℂ) * a)‖ ≤ ‖L ((ρ : ℂ) * a) - L 0‖ + ‖L 0‖ := norm_le_norm_sub_add _ _
      _ < 3 * ρ := by linarith [hscale a ha]
      _ ≤ ε := hρε
  have hPH : HolomorphicOn unitDisk P :=
    ⟨Metric.isOpen_ball, fun a ha =>
      (hp'.2.1.1.2 _ (disk_mem_iff.mpr ((hscale a ha).trans hρ₁))).comp a
        ((hasDerivAt_id a).const_mul (ρ : ℂ)).differentiableAt⟩
  have hPC : MapsTo P unitDisk C := by
    apply mapsTo_iff_image_subset.mpr
    rw [show C = connectedComponentIn (B ∩ F ⁻¹' disk 0 α) z from connectedComponentIn_eq hz]
    apply ((convex_ball (0 : ℂ) 1).isPreconnected.image P
      (fun a ha => (hPH.2 a ha).continuousAt.continuousWithinAt)).subset_connectedComponentIn
    · exact hP0 ▸ mem_image_of_mem P hzero
    · exact hPD.image_subset
  have hgreat := coveringRadius_isGreatest (M := .plane) hC hz
  have hder : ‖deriv P 0‖ = ρ * ‖deriv p 0‖ := by
    have hs := (hasDerivAt_id (0 : ℂ)).const_mul (ρ : ℂ)
    have hp0 : HasDerivAt p (deriv p 0) ((ρ : ℂ) * 0) := by
      simpa using (hp'.2.1.1.2 0 hzero).hasDerivAt
    have he := hp0.comp (0 : ℂ) hs
    change ‖deriv P 0‖ = ρ * ‖deriv p 0‖
    rw [show deriv P 0 = deriv p 0 * ((ρ : ℂ) * 1) from he.deriv]
    simp [mul_comm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
  have hbound : ‖deriv P 0‖ ≤ planeCoveringRadius C z :=
    hgreat.2 ⟨P, hPH, hPC, hP0, rfl⟩
  have hrad : planeCoveringRadius B z = ‖deriv p 0‖ := (pointedDiskCover_radius (M := .plane) hp').1
  rw [hder, ← hrad] at hbound
  simpa [div_eq_inv_mul] using (le_div_iff₀ hρ).2 (by simpa [mul_comm] using hbound)


private theorem angularNull_countable {A : Set ℂ} (hA : A.Countable) :
    angularNull A := by
  apply Set.Countable.measure_zero
  have hi : Function.Injective (fun t : ℝ => (t : ℂ) * Complex.I) :=
    fun _ _ he => Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero he)
  exact hA.preimage_cexp.preimage hi

private theorem ae_norm_ge_of_local_angularNull {G : ℂ → ℂ} {α : ℝ}
    {ι : Type} (ξ : ι → ℂ) (δ : ι → ℝ) {E : Set ℂ} (hE : E.Countable)
    (hcover : unitCircle ⊆ E ∪ ⋃ i, outerArc (ξ i) (δ i))
    (hnull : ∀ i, angularNull {a ∈ outerArc (ξ i) (δ i) | ∃ y ∈ disk 0 α,
      nontangentialLimit G unitDisk a y}) :
    ∀ᵐ θ : ℝ ∂volume, ∀ y, nontangentialLimit G unitDisk (HiRadialWeightSpec.radialPoint 1 θ) y → α ≤ ‖y‖ := by
  obtain ⟨T, hT, hUnion⟩ := TopologicalSpace.isOpen_iUnion_countable (fun i => Metric.ball (ξ i) (δ i))
    (fun _ => Metric.isOpen_ball)
  have : Countable T := hT.to_subtype
  let bd := fun i : T => {a ∈ outerArc (ξ i.1) (δ i.1) | ∃ y ∈ disk 0 α,
      nontangentialLimit G unitDisk a y}
  have hbad (i : T) : ∀ᵐ θ : ℝ ∂volume, HiRadialWeightSpec.radialPoint 1 θ ∉ bd i := by
    simpa [HiRadialWeightSpec.radialPoint, bd] using
      (measure_eq_zero_iff_ae_notMem.mp (hnull i.1))
  have hex : ∀ᵐ θ : ℝ ∂volume, HiRadialWeightSpec.radialPoint 1 θ ∉ E := by
    simpa [HiRadialWeightSpec.radialPoint] using (measure_eq_zero_iff_ae_notMem.mp (angularNull_countable hE))
  filter_upwards [ae_all_iff.mpr hbad, hex] with θ hθ hθE y hy
  by_contra! hlt
  have hθC : HiRadialWeightSpec.radialPoint 1 θ ∈ unitCircle :=
    circle_mem_iff.mpr (by simp [norm_radial])
  have hθarc := (hcover hθC).resolve_left hθE
  obtain ⟨i, hi⟩ := mem_iUnion.mp hθarc
  have hθball : HiRadialWeightSpec.radialPoint 1 θ ∈ ⋃ i, Metric.ball (ξ i) (δ i) :=
    mem_iUnion.mpr ⟨i, hi.2⟩
  rw [← hUnion] at hθball
  obtain ⟨j, hj⟩ := mem_iUnion.mp hθball
  obtain ⟨hjT, hjball⟩ := mem_iUnion.mp hj
  exact hθ ⟨j, hjT⟩ ⟨⟨hθC, hjball⟩, y, disk_mem_iff.mpr hlt, hy⟩



open private inverse_pair_cover from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Radius
private theorem hyperbolic_of_disk_pair {C : Set ℂ} {ψ φ : ℂ → ℂ}
    (hψ : D12Complex.BiholomorphicPair unitDisk C ψ φ) :
    CoverdefsSpec.IsPlaneHyperbolic C := by
  refine ⟨hψ.2.1.1, fun z hz => ?_⟩
  let a := φ z
  have ha : a ∈ unitDisk := hψ.2.2.2.1 hz
  have hm := D12Complex.DiskAutomorphisms.phi_biholomorphicPair a ha
  let q := ψ ∘ D12Complex.DiskPhiInv a
  let g := D12Complex.DiskPhi a ∘ φ
  have hq : LiftSpec.HolomorphicCover (E := .plane) (B := .plane) unitDisk C q :=
    inverse_pair_cover (g := g)
      ⟨hm.2.1.1, fun w hw => (hψ.1.2 _ (hm.2.2.2.1 hw)).comp w (hm.2.1.2 _ hw)⟩
      ⟨hψ.2.1.1, fun w hw => (hm.1.2 _ (hψ.2.2.2.1 hw)).comp w (hψ.2.1.2 _ hw)⟩
      (hψ.2.2.1.comp hm.2.2.2.1)
      (hm.2.2.1.comp hψ.2.2.2.1)
      (fun w hw => by
        simpa only [g, q, Function.comp_apply, hψ.2.2.2.2.1 (hm.2.2.2.1 hw)] using hm.2.2.2.2.2 hw)
      (fun w hw => by
        simp only [g, q, Function.comp_apply, hm.2.2.2.2.1 (hψ.2.2.2.1 hw), hψ.2.2.2.2.2 hw])
  have hconn : IsPreconnected C :=
    (simplyConnected_of_disk_pair hψ).isPathConnected.isConnected.isPreconnected
  refine ⟨q, hz, ?_, ?_⟩
  · rw [hconn.connectedComponentIn hz]
    exact hq
  · simp [q, D12Complex.DiskPhiInv, a, hψ.2.2.2.2.2 hz]

/-- The global boundary conclusion, given the source and target covering
geometry and a conformally parametrized sector cover. -/
private theorem positiveInner_of_sector_cover
    (sectorBoundary : fiberSectorBoundary_type)
    (fiberBoundary : rescaledFiberBoundary_type)
    (relationGap : rescaledComponentRelationGap_type)
    (boundaryTest : TrRadialSpec.radialBoundaryTest_type)
    {d : ℕ} {f : Rat d} {u : FreeUltrafilter} {h : HiRescaledSpec.RescaledHistory f u}
    {α : ℝ} (hp : IsPositiveRescaledHistory h) (hα₀ : ‖h.F 0‖ < α) (hα : α < h.α₀)
    {ψ φ : ℂ → ℂ} (hψ : D12Complex.BiholomorphicPair unitDisk (h.positiveComponent α) ψ φ)
    {T : Set ℂ} (hT : CoverdefsSpec.IsPlaneHyperbolic T) (hTc : IsPreconnected T)
    (hFT : MapsTo h.F h.kernel T) (hΔ : disk 0 α ⊆ T)
    {ι : Type} {E : Set ℂ} (hE : E.Countable)
    (ξ : ι → ℂ) (r δ : ι → ℝ)
    (hcover : unitCircle ⊆ E ∪ ⋃ i, outerArc (ξ i) (δ i))
    (hcharts : ∀ i, ξ i ∈ unitCircle ∧ 0 < r i ∧ r i < 1 ∧
      0 < δ i ∧ δ i < 1 ∧
      UnivalentOn (HiSectorsSpec.annularSector (ξ i) (r i) (δ i)) (h.F ∘ ψ) ∧
      ∃ v g, D12Complex.BiholomorphicPair unitDisk
        (HiSectorsSpec.annularSector (ξ i) (r i) (δ i)) v g) :
    let G := fun z => h.F (ψ z) / (α : ℂ)
    HolomorphicOn unitDisk G ∧ MapsTo G unitDisk unitDisk ∧
      ∀ᵐ θ : ℝ ∂volume, ∃ w ∈ unitCircle,
        nontangentialLimit G unitDisk (HiRadialWeightSpec.radialPoint 1 θ) w := by
  have hargs : h.terminal = .positiveScale → ‖h.F 0‖ < α ∧ α < h.α₀ :=
    fun _ => ⟨hα₀, hα⟩
  have hgap : HasRescaledRelationGap h (h.positiveComponent α) := by
    have hg := relationGap (h := h) α (Or.inl hp) hargs
    dsimp only at hg
    rwa [hp.2.1] at hg
  have hnone := ae_norm_ge_of_local_angularNull (G := h.F ∘ ψ) (α := α) ξ δ hE hcover
  have hlocal (i : ι) : angularNull {a ∈ outerArc (ξ i) (δ i) | ∃ y ∈ disk 0 α,
      nontangentialLimit (h.F ∘ ψ) unitDisk a y} := by
    obtain ⟨hi, hr, hr₁, hδ, hδ₁, huniv, v, g, hv⟩ := hcharts i
    apply positiveSector_angularNull sectorBoundary boundaryTest hp hα
      hi hr hr₁ hδ hδ₁ hψ huniv hv hgap
    intro θ y hy hlim
    obtain ⟨K, V, hV, hcomp⟩ := component_radius_near_target hT hTc
      hp.1.2.2.2.2.2.2.1.1 hFT hΔ hy (hyperbolic_of_disk_pair hψ) ⟨0, rfl⟩
    refine ⟨K, ?_⟩
    filter_upwards [radial_eventually_disk θ, hlim.eventually hV] with t ht hFv
    exact hcomp _ (hψ.2.2.1 (disk_mem_iff.mpr (hv.2.2.1 ht).2.1)) hFv
  have hboundary := fiberBoundary (h := h) α (Or.inl hp) hargs
  have hψ' : D12Complex.BiholomorphicPair unitDisk
      (HiActionSpec.rescaledFiberDomain_value h α) ψ φ := by
    simpa [HiActionSpec.rescaledFiberDomain_value, hp.2.1] using hψ
  apply inner_of_boundary_limits hp hα₀ hψ
  filter_upwards [hnone hlocal, hboundary ψ φ hψ'] with θ hθ hlim
  obtain ⟨_, _, y, _, hy⟩ := hlim
  exact ⟨y, hθ y hy, hy⟩


open KerneldefsSpec KernelDistanceSpec CoverdefsSpec
open private sphericalSpace sphericalSpace_dist from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Normal
open private scaledChart_continuous scaledChart_surjective from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.KernelDistance
open private level_mem_family iterate_maps_level excludes_hausdorff_limit
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiSourceCompact
open private positive_target_radius_tendsto full_prefix_limit rescaledKernel_domain
  terminalChart_injective prefix_holomorphic rescaledLimit_nonconstant rescaled_prefix_link
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.Relation
open private holomorphic_restrict from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs
open private localCoverage from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.CompactConvergence

/-- A spherical Hausdorff limit along the same ultrafilter as the prefix limit. -/
private theorem target_complement_limit {d : ℕ} {f : Rat d} {u : FreeUltrafilter}
    {h : HiRescaledSpec.RescaledHistory f u} (hp : IsPositiveRescaledHistory h) :
    ∃ E : Set S, IsClosed E ∧ TendstoSphericalHausdorff (freeFilter u)
      (fun n => scaledComplement h.targetCoord h.targetPhase h.q (h.r n)
        ((h.levels.history n).level 0)) E := by
  classical
  let := sphericalSpace
  let U := fun n => (h.levels.history n).level 0
  let G := fun n => scaledComplement h.targetCoord h.targetPhase h.q (h.r n) (U n)
  obtain ⟨⟨σ, hσ, htrip⟩, l, b, hl, hb, hthick⟩ := h.levels.uniform_thickness
  have ho (n) : IsOpen (U n) := (hthick _ (level_mem_family h.levels n 0)).1
  have hn (n) : (U n)ᶜ.Nonempty := by
    obtain ⟨x, hx, _⟩ := htrip _ (level_mem_family h.levels n 0)
    exact ⟨x, hx⟩
  let Gc (n : ℕ) : TopologicalSpace.NonemptyCompacts S :=
    if hs : 0 < h.r n then
      { carrier := G n
        isCompact' := ((ho n).isClosed_compl.preimage
          (scaledChart_continuous h.targetCoord h.targetPhase h.q hs)).isCompact
        nonempty' := (hn n).preimage (scaledChart_surjective h.targetCoord h.targetPhase h.q hs) }
    else ⊤
  let Uc := (u.val.map Gc)
  let E := Uc.lim
  have hGc : Tendsto Gc (freeFilter u) (𝓝 E) := by
    change Filter.map Gc ↑u.val ≤ 𝓝 E
    rw [← Ultrafilter.coe_map]
    exact Uc.le_nhds_lim
  refine ⟨(E : Set S), E.isCompact.isClosed, ?_⟩
  intro ε hε
  obtain ⟨l', b', ht⟩ := hp.1.2.2.2.2.2.1
  filter_upwards [Metric.tendsto_nhds.mp hGc ε hε, ht] with n hdist ht
  have hG : (Gc n : Set S) = G n := by
    simp only [Gc, dite_eq_left ht.2.2.2.1]
    rfl
  rw [TopologicalSpace.NonemptyCompacts.dist_eq, hG] at hdist
  have hfinite : Metric.hausdorffEDist (G n) (E : Set S) ≠ ⊤ := by
    rw [← hG]
    exact Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
      (Gc n).nonempty E.nonempty (Gc n).isCompact.isBounded E.isCompact.isBounded
  change (∀ a ∈ G n, ∃ b ∈ (E : Set S), sphericalDist a b < ε) ∧
    (∀ b ∈ (E : Set S), ∃ a ∈ G n, sphericalDist b a < ε)
  constructor
  · intro a ha
    simpa only [sphericalSpace_dist] using
      Metric.exists_dist_lt_of_hausdorffDist_lt ha hdist hfinite
  · intro b hb
    obtain ⟨a, ha, hab⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt' hb hdist hfinite
    exact ⟨a, ha, by rwa [← sphericalSpace_dist, dist_comm]⟩

/-- The pointed target kernel is hyperbolic and contains the target disk and
the locally uniform terminal limit on the whole source kernel. -/
private theorem positive_target_kernel {d : ℕ} {f : Rat d} {u : FreeUltrafilter}
    {h : HiRescaledSpec.RescaledHistory f u} {α : ℝ} (hp : IsPositiveRescaledHistory h)
    (hα₀ : ‖h.F 0‖ < α) (hα : α < h.α₀) :
    ∃ T : Set ℂ, IsPlaneHyperbolic T ∧ IsPreconnected T ∧
      MapsTo h.F h.kernel T ∧ disk 0 α ⊆ T := by
  have : (freeFilter u).NeBot := u.val.neBot
  obtain ⟨E, hE, hlim⟩ := target_complement_limit hp
  let U := fun n => (h.levels.history n).level 0
  let G := fun n => scaledComplement h.targetCoord h.targetPhase h.q (h.r n) (U n)
  let e := fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)
  have he (k : ℕ) : 0 < e k := by dsimp [e]; positivity
  have he0 : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨a, b, ht⟩ := hp.1.2.2.2.2.2.1
  obtain ⟨n, htn⟩ := ht.exists
  have hn (k : ℕ) : ∃ n, HiTargetDefsSpec.IsTransferTarget f (U n) h.targetCoord
      h.targetPhase h.q (h.r n) h.α₀ a b ∧ dist (h.r n) 0 < e k ∧
      (∀ x ∈ G n, ∃ y ∈ E, sphericalDist x y < e k) ∧
      (∀ y ∈ E, ∃ x ∈ G n, sphericalDist y x < e k) :=
    (ht.and ((Metric.tendsto_nhds.mp (positive_target_radius_tendsto hp) _ (he k)).and
      (hlim _ (he k)))).exists
  choose τ hτ using hn
  have hfamily : IsUniformlyThick (range (U ∘ τ)) := by
    obtain ⟨⟨σ, hσ, htrip⟩, l, m, hl, hm, hU⟩ := h.levels.uniform_thickness
    have hmemb : range (U ∘ τ) ⊆
        range (fun p : ℕ × ℕ => LeveldefsSpec.levelDomain f (h.levels.history p.1).seed p.2) := by
      rintro V ⟨k, rfl⟩
      exact level_mem_family h.levels (τ k) 0
    exact ⟨⟨σ, hσ, fun V hv => htrip V (hmemb hv)⟩, l, m, hl, hm,
      fun V hv => hU V (hmemb hv)⟩
  have htarget (k) := (hτ k).1
  have hq (k) : h.q ∈ U (τ k) := by
    obtain ⟨_, _, hcoord, _, hαpos, _, _, _, _, hball, _⟩ := htarget k
    have hz : (0 : ℂ) ∈ Metric.closedBall 0 (4 * h.α₀) :=
      Metric.mem_closedBall_self (by positivity)
    have hmem := hball (mem_image_of_mem _ hz)
    simpa only [DiskSpec.A, mul_zero, rotationAt_center _ _ _ hcoord] using hmem
  obtain ⟨_, _, _, _, _, ha, hb, _, _, _, _⟩ := htn
  have hsc : PointedScales (U ∘ τ) (fun _ => h.q) (h.r ∘ τ) (fun _ => h.targetCoord) := by
    refine ⟨hfamily, ?_, ?_, a, b, ha, hb, Eventually.of_forall fun k => ?_⟩
    · intro k
      obtain ⟨_, _, hcoord, hr, _, _, _, _, _, _, _⟩ := htarget k
      exact ⟨hq k, hcoord, hr⟩
    · apply Metric.tendsto_nhds.mpr
      intro ε hε
      filter_upwards [he0.eventually_lt_const hε] with k hk
      exact (hτ k).2.1.trans hk
    · obtain ⟨_, _, _, _, _, _, _, hlo, hhi, _, _⟩ := htarget k
      exact ⟨hlo, hhi⟩
  have hlim' : TendstoSphericalHausdorff atTop (G ∘ τ) E := by
    intro ε hε
    filter_upwards [he0.eventually_lt_const hε] with k hk
    constructor
    · intro x hx
      obtain ⟨y, hy, hxy⟩ := (hτ k).2.2.1 x hx
      exact ⟨y, hy, hxy.trans hk⟩
    · intro y hy
      obtain ⟨x, hx, hyx⟩ := (hτ k).2.2.2 y hy
      exact ⟨x, hx, hyx.trans hk⟩
  have hgeom := pointedLimits _ _ _ _ (fun _ => h.targetPhase) E hsc hE hlim'
  have hD : disk 0 α ⊆ planeComplement E := by
    intro z hz
    apply excludes_hausdorff_limit (Metric.isOpen_ball.mem_nhds hz) hlim
    filter_upwards [ht] with n htn z hz
    rw [← scaledDomain_eq_planeComplement]
    have hz' := disk_mem_iff.mp hz
    obtain ⟨_, _, _, _, _, _, _, _, _, hball, _⟩ := htn
    exact hball ⟨z, by
      rw [Metric.mem_closedBall, dist_zero_right]
      linarith [norm_nonneg (h.F 0)], rfl⟩
  let L := freeFilter u
  let D := fun n => h.sourceChart n ⁻¹' (h.levels.history n).level (h.levels.history n).length ∩
    h.prefixDomain 0 n
  have hB := rescaledKernel_domain hp.1
  have hK := hp.1.2.2.2.1
  have hpre := full_prefix_limit hp.1
  have hcompact : EventuallyContainsCompacts L
      (fun n => h.sourceChart n ⁻¹' (h.levels.history n).level (h.levels.history n).length)
      h.kernel := by
    convert eventuallyContainsCompacts_pointedKernel hK.1 hK.2.1 hK.2.2 using 1
    · funext n
      exact scaledDomain_eq_planeComplement _ _ _ _ _
    · rfl
  have hopen : ∀ᶠ n in L, IsOpen (h.sourceChart n ⁻¹'
      (h.levels.history n).level (h.levels.history n).length) := by
    obtain ⟨_, l, m, hl, hm, hU⟩ := h.levels.uniform_thickness
    filter_upwards [hp.1.2.2.1.choose_spec.2.2] with n hn
    exact (hU _ (level_mem_family h.levels n _)).1.preimage (by
      have hc := scaledChart_continuous h.sourceCoord h.sourcePhase
        (h.levels.history n).source hn.2
      exact hc.comp D12Complex.continuous_sphereFinite)
  have hconv : CompactConvergenceSpec.HolomorphicConvergence (M := .plane) (N := .plane)
      L D (h.prefix 0) h.kernel h.F := by
    refine ⟨hB.1, ?_, ⟨fun K hKc hKs => ?_, hpre.2⟩⟩
    · filter_upwards [hopen, terminalChart_injective hp.1] with n ho hi
      have hf := prefix_holomorphic 0 hi
      exact holomorphic_restrict hf (ho.inter hf.1) inter_subset_right
    · filter_upwards [hcompact K hKc hKs, hpre.1 K hKc hKs] with n hn hn'
      exact subset_inter hn hn'
  have hF : MapsTo h.F h.kernel (planeComplement E) := by
    intro z hz
    obtain ⟨V, hV, hlocal⟩ := localCoverage hconv (rescaledLimit_nonconstant hp.1) hz
      (univ_mem : (univ : Set ℂ) ∈ 𝓝 z)
    apply excludes_hausdorff_limit hV hlim
    filter_upwards [hlocal] with n hn w hw
    obtain ⟨x, hx, rfl⟩ := hn hw
    rw [← scaledDomain_eq_planeComplement]
    have hQ : h.terminalChart n = A h.targetCoord h.targetPhase h.q (h.r n) := by
      simp [HiRescaledSpec.RescaledHistory.terminalChart, hp.2.1, HiRescaledSpec.RescaledHistory.referenceChart]
    change A h.targetCoord h.targetPhase h.q (h.r n) (h.prefix 0 n x) ∈ U n
    rw [← hQ, rescaled_prefix_link hx.1.2]
    simpa [HiRescaledSpec.RescaledHistory.physicalPrefix, U] using
      iterate_maps_level (h.levels.history n) (i := 0) (Nat.zero_le _) hx.1.1
  have h0 : (0 : ℂ) ∈ h.kernel := mem_connectedComponentIn hK.2.1
  have hF0 : h.F 0 ∈ disk 0 α := disk_mem_iff.mpr hα₀
  have hFc : ContinuousOn h.F h.kernel :=
    fun z hz => (hp.1.2.2.2.2.2.2.1.1.2 z hz).continuousAt.continuousWithinAt
  have hcon : IsPreconnected (h.F '' h.kernel ∪ disk 0 α) :=
    IsPreconnected.union' ⟨h.F 0, mem_image_of_mem _ h0, hF0⟩
      (hB.2.isPreconnected.image h.F hFc) (convex_ball (0 : ℂ) α).isPreconnected
  have hh := hcon.subset_connectedComponentIn
    (mem_union_right _ (Metric.mem_ball_self (x := (0 : ℂ)) ((norm_nonneg _).trans_lt hα₀)))
    (union_subset hF.image_subset hD)
  exact ⟨pointedKernel E, hgeom.2.2.1, hgeom.2.1.2.2,
    fun z hz => hh (mem_union_left _ (mem_image_of_mem _ hz)),
    fun z hz => hh (mem_union_right _ hz)⟩

/-- The positive-scale inner-function theorem, conditional on the two
fiber boundary theorems. -/
theorem rescaledFiberInner_conditional
    (sectorBoundary : fiberSectorBoundary_type)
    (fiberBoundary : rescaledFiberBoundary_type) : rescaledFiberInner_type := by
  intro d f u h α hp hα₀ hα ψ φ hψ
  obtain ⟨T, hT, hTc, hFT, hΔ⟩ := positive_target_kernel hp hα₀ hα
  have hψ' : D12Complex.BiholomorphicPair unitDisk
      (HiActionSpec.rescaledFiberDomain_value h α) ψ φ := by
    simpa [HiActionSpec.rescaledFiberDomain_value, hp.2.1] using hψ
  obtain ⟨e₁, e₂, hs⟩ := rescaledFiberGroup_boundarySectors (h := h) α
    (Or.inl hp) (fun _ => ⟨hα₀, hα⟩) ψ φ hψ'
  let E : Set ℂ := {e₁, e₂}
  have hE : E.Countable := ((Set.finite_singleton e₂).insert e₁).countable
  have hsectors (ξ : ℂ) (hξ : ξ ∈ unitCircle) (he : ξ ∉ E) :
      ∃ r δ : ℝ, 0 < r ∧ r < 1 ∧ 0 < δ ∧ δ < 1 ∧
        UnivalentOn (HiSectorsSpec.annularSector ξ r δ) (h.F ∘ ψ) := by
    have h₁ : ξ ≠ e₁ := fun eq => he (Or.inl eq)
    have h₂ : ξ ≠ e₂ := fun eq => he (Or.inr (mem_singleton_iff.mpr eq))
    obtain ⟨r, δ, hr, hr', hδ, hδ', _, hu⟩ := hs ξ hξ h₁ h₂
    exact ⟨r, δ, hr, hr', hδ, hδ', hu⟩
  let I := {p : ℂ × ℝ × ℝ // p.1 ∈ unitCircle ∧
    0 < p.2.1 ∧ p.2.1 < 1 ∧ 0 < p.2.2 ∧ p.2.2 < 1 ∧
    UnivalentOn (HiSectorsSpec.annularSector p.1 p.2.1 p.2.2) (h.F ∘ ψ) }
  apply positiveInner_of_sector_cover sectorBoundary fiberBoundary
    rescaledComponentRelationGap radialBoundaryTest hp hα₀ hα hψ hT hTc hFT hΔ hE
    (fun i : I => i.1.1) (fun i => i.1.2.1) (fun i => i.1.2.2)
  · intro ξ hξ
    by_cases he : ξ ∈ E
    · exact Or.inl he
    · obtain ⟨r, δ, hr, hr₁, hδ, hδ₁, hu⟩ := hsectors ξ hξ he
      let i : I := ⟨(ξ, r, δ), hξ, hr, hr₁, hδ, hδ₁, hu⟩
      exact Or.inr (mem_iUnion.mpr ⟨i, hξ, Metric.mem_ball_self hδ⟩)
  · intro i
    obtain ⟨hi, hr, hr₁, hδ, hδ₁, huniv⟩ := i.2
    exact ⟨hi, hr, hr₁, hδ, hδ₁, huniv, sector_pair hi hr hr₁ hδ hδ₁⟩

end YeChenII

theorem _root_.«YeChenII».«rescaledFiberInner» : _root_.«YeChenII».«HiInnerSpec».«rescaledFiberInner_type» :=
  @_root_.«YeChenII».«rescaledFiberInner_conditional» (@_root_.«YeChenII».«fiberSectorBoundary») (@_root_.«YeChenII».«rescaledFiberBoundary»)

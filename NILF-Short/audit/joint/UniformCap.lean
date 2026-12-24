/- Supplement to Proposition 6.1. Adapted from the YeChenII implementations
   of RtCylWindows and CylPrimitive. All original library files stay fixed.
   Pass the same cap bound to both window constructions before introducing
   maps, filters, returns, or error scales. -/
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.CylPrimitive
noncomputable section
open Filter Set Metric
open scoped Topology ContDiff
namespace YeChenII.NILFUniform
open YeChenII.RtCylDataSpec YeChenII.RtTwoSpec YeChenII.RtTrackSpec
  YeChenII.RtInterpSpec YeChenII.RtStraightGraphSpec YeChenII.RtCapSpec
  YeChenII.RtImproveSpec YeChenII.LimitSpec YeChenII.RtInfiniteSpec
open YeChenII.DiskSpec (finiteChart sphereFinite HolomorphicOn)

def WindowConstruction (mStar : ℝ → ℝ) {ι : Type} (l : Filter ι) (r : ι → CylinderReturn)
    (θ : ι → ℝ) : Prop :=
  ∃ α > (0 : ℝ), ∃ (C : ι → CylinderData),
    CylinderPartOne l r C ∧ ImprovedCylinderBounds l r C ∧
    (∀ᶠ i in l,
      StoppedCylinderCurve (r i) α (C i).τ (C i).trajectory ∧
      CylinderStopEndpoints (r i) α (C i).τ (C i).trajectory ∧
      RtImproveSpec.StoppedWindowBounds (r i) (C i) α ∧
      CylinderCaps (C i) (mStar (C i).τ)) ∧
    ScaleIsLittleO l θ (fun i => mStar (C i).τ)

def rtCylWindowsFixed_type (mStar : ℝ → ℝ) : Prop :=
  ∀ (f : AffineReturnMap) (u : Option FreeUltrafilter)
    (r : ℕ → CylinderReturn) (θ : ℕ → ℝ),
    (∀ i, (r i).affineMap = f) →
    FixedReturnSetup f u (fun i => (r i).h) →
    CylinderInput (fixedReturnFilter u) r →
    (∀ᶠ i in fixedReturnFilter u, 0 < θ i) →
    Tendsto θ (fixedReturnFilter u) (𝓝 0) →
    WindowConstruction mStar (fixedReturnFilter u) r θ

def rtCylWindows_type (mStar : ℝ → ℝ) : Prop :=
  ∀ (f : ℕ → AffineReturnMap) (outer inner : FreeUltrafilter)
    (r : ℕ × ℕ → CylinderReturn) (θ : ℕ × ℕ → ℝ),
    (∀ i, (r i).affineMap = f i.1) →
    SuccessiveReturnSetup f outer inner (fun j n => (r (j, n)).h) →
    CylinderInput (successiveReturnFilter outer inner) r →
    (∀ᶠ i in successiveReturnFilter outer inner, 0 < θ i) →
    Tendsto θ (successiveReturnFilter outer inner) (𝓝 0) →
    WindowConstruction mStar (successiveReturnFilter outer inner) r θ


def PrimitiveCylinder (mStar : ℝ → ℝ) {ι : Type} (l : Filter ι) (r : ι → CylinderReturn)
    (θ : ι → ℝ) : Prop :=
  ∃ (C : ι → CylinderData),
    CylinderOutput l r θ mStar C ∧ ImprovedCylinderBounds l r C ∧
    ∃ α > (0 : ℝ), ∀ᶠ i in l,
      StoppedCylinderCurve (r i) α (C i).τ (C i).trajectory ∧
      CylinderStopEndpoints (r i) α (C i).τ (C i).trajectory ∧
      StoppedWindowBounds (r i) (C i) α

/-- Proposition 6.1 in the fixed-map limit, ordinary or along a free ultrafilter. -/
def cylPrimitiveFixed_type (mStar : ℝ → ℝ) : Prop :=
  ∀ (f : AffineReturnMap) (u : Option FreeUltrafilter)
    (r : ℕ → CylinderReturn) (θ : ℕ → ℝ),
    (∀ i, (r i).affineMap = f) →
    FixedReturnSetup f u (fun i => (r i).h) →
    CylinderInput (fixedReturnFilter u) r →
    (∀ᶠ i in fixedReturnFilter u, 0 < θ i) →
    Tendsto θ (fixedReturnFilter u) (𝓝 0) →
    PrimitiveCylinder mStar (fixedReturnFilter u) r θ

/-- Proposition 6.1 in the successive limits, with the map fixed in each inner limit. -/
def cylPrimitive_type (mStar : ℝ → ℝ) : Prop :=
  ∀ (f : ℕ → AffineReturnMap) (outer inner : FreeUltrafilter)
    (r : ℕ × ℕ → CylinderReturn) (θ : ℕ × ℕ → ℝ),
    (∀ i, (r i).affineMap = f i.1) →
    SuccessiveReturnSetup f outer inner (fun j n => (r (j, n)).h) →
    CylinderInput (successiveReturnFilter outer inner) r →
    (∀ᶠ i in successiveReturnFilter outer inner, 0 < θ i) →
    Tendsto θ (successiveReturnFilter outer inner) (𝓝 0) →
    PrimitiveCylinder mStar (successiveReturnFilter outer inner) r θ


open private prefixOnRadius holomorphicFinite from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtTrack
open private iterate_holomorphic from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.UniRadius

open private weakTestsAtHeight from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtCylWindows
open private windowGraph from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtCylWindows
open private existsDiagonal from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtCylWindows
open private graphCenters from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtCylWindows
open private heightsContain from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtCylWindows
open private windowCapTriple from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtCylWindows
open private capOffset from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtCylWindows
open private finiteCap from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtCylWindows
open private selectEventually from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtCylWindows
open private graphVelocity from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtCylWindows
open private firstVelocity from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtCylWindows
open private boundedWindowValues from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtCylWindows
open private boundedDerivatives from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtCylWindows
open private finiteTimeEndpoint from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtCylWindows
open private liftAtGraph from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtCylWindows
open private eventually_cylinder_end_limits from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.CylPrimitive
private theorem slowLongReturn (m : ℝ → ℝ) (hm : ∀ s : ℝ, 0 < s → s < 1 / 100 → IsCapBound s (m s)) {ι : Type} (l : Filter ι) (index : ι → ℕ)
    (hi : Tendsto index l atTop) (r : ι → CylinderReturn) (θ : ι → ℝ)
    (hr : TwoReturnInput l r) (hθ : ∀ᶠ i in l, 0 < θ i) (hlim : Tendsto θ l (𝓝 0)) :
    ∃ (τ : ι → ℝ),
      (∀ i, 0 < τ i ∧ τ i < 1 / 100) ∧ SlowLongReturn l r τ ∧
      ScaleIsLittleO l θ (m ∘ τ) := by
  let d := fun i => returnStep (r i).affineMap.map.val (r i).k (r i).p
  let M := fun i => normalizedReturn (r i).affineMap.map.val (r i).h (r i).p (d i)
  let U := fun i => normalizedReturnDomain (r i).affineMap.map.val (r i).h (r i).p (d i)
  have hM : TendstoLocallyUniformlyOn l dist U M univ id := hr.1
  have hhol (i : ι) : HolomorphicOn (U i) (M i) := by
    let v : ℂ → ℂ := fun u => (r i).p + d i * u
    have hv : Continuous v := by fun_prop
    have hf : ∀ u ∈ U i, DifferentiableAt ℂ (M i) u := by
      intro u hu
      have hg := holomorphicFinite (r i) (r i).h (v u) hu.2
      exact ((hg.comp u (by fun_prop : DifferentiableAt ℂ v u)).sub_const _).div_const _
    refine ⟨?_, hf⟩
    by_cases hd : d i = 0
    · have he : U i = ∅ := eq_empty_iff_forall_notMem.mpr fun u hu => hu.1 hd
      rw [he]
      exact isOpen_empty
    · have he : U i = (fun u => (r i).iterate (r i).h (v u)) ⁻¹' finiteChart.source :=
        Set.ext fun _ => ⟨fun h => h.2, fun h => ⟨hd, h⟩⟩
      rw [he]
      apply D12Complex.finiteChart_homeomorph.1.preimage
      have hcont : Continuous ((r i).affineMap.map.val^[(r i).h]) := by
        let F := RatdefsSpec.ratIterate (r i).affineMap.map (r i).h
        exact continuous_iff_continuousAt.mpr fun x =>
          (((Germs.holomorphic_iff (M := .sphere) (N := .sphere) univ F).mp
            (iterate_holomorphic (r i).affineMap.map (r i).h)).2 x (mem_univ x)).1
      exact hcont.comp (D12Complex.continuous_sphereFinite.comp hv)
  obtain ⟨τ, hτ, hτlim, hθτ, hsmall⟩ :=
    slowParameter l index hi θ M U hθ hlim hhol hM m hm
  refine ⟨τ, hτ, ⟨hτlim, .of_forall fun i => (hτ i).1, ?_⟩, hθτ⟩
  intro R ε hε
  let R' := max 1 R
  have hR' : 0 < R' := zero_lt_one.trans_le (le_max_left _ _)
  have hconv := hM.2 (closedBall 0 R') (isCompact_closedBall _ _) (subset_univ _) 1 zero_lt_one
  have hbound := (hsmall R' hR').2.def hε
  filter_upwards [hconv, hbound] with i hi hb u hu
  have hsub := closedBall_subset_closedBall (le_max_right 1 R) hu
  have hle : ‖M i u - u‖ ≤ diskError (M i) R' := by
    exact le_csSup ⟨1, by
      rintro _ ⟨z, hz, rfl⟩
      simpa [dist_eq_norm] using (hi z hz).le⟩ (mem_image_of_mem _ hsub)
  exact hle.trans ((le_abs_self _).trans (by
    simpa [Real.norm_eq_abs, abs_of_pos (hτ i).1] using hb))

private structure GraphStage (r : CylinderReturn) (T : CylinderTrajectory)
    (α τ E : ℝ) (C : CylinderData) : Prop where
  trajectory : C.trajectory = T
  tolerance : C.τ = τ
  stopped : StoppedWindowBounds r C α
  slope : ∀ y ∈ C.heights.withEnds, |derivWithin C.x₀ C.heights.withEnds y| ≤ E
  speed : ∀ t ∈ T.time.withEnds, |derivWithin C.heightAtTime T.time.withEnds t - 1| ≤ E
  windows : FixedCylinderWindows r C E
  endpoints : ∀ s : CylinderEnd, (C.heights.infinite s ↔ T.time.infinite s) ∧
    ∀ e : ℝ, T.time.endpoint s = (e : EReal) →
      C.heights.endpoint s = (C.heightAtTime e : EReal)

private theorem graphAtError {ι : Type} {l : Filter ι}
    {r : ι → CylinderReturn} {T : ι → CylinderTrajectory} {τ : ι → ℝ}
    {α E : ℝ} (hE : 0 < E) (hEα : E ≤ α) (hτ : ∀ i, 0 < τ i)
    (hT : ∀ᶠ i in l, StoppedCylinderCurve (r i) α (τ i) (T i) ∧
      CylinderStopEndpoints (r i) α (τ i) (T i))
    (hV : ∀ e > (0 : ℝ), ∀ᶠ i in l, NormalizedCylinderVelocity (r i) (T i) e) :
    ∀ᶠ i in l, ∃ C, GraphStage (r i) (T i) α (τ i) E C := by
  obtain ⟨e, he, hw⟩ := windowGraph E hE
  filter_upwards [hT, hV e he] with i hi hVi
  obtain ⟨C, hCT, hCτ, hCG, hW, hX, hH, hEnds⟩ :=
    hw _ _ _ _ hi.1 hi.2 hVi
  have hweak (y : ℝ) (hy : y ∈ C.heights.withEnds) := weakTestsAtHeight hCG (by simpa [hCT, hCτ] using hi.1)
    (by simpa [hCT, hCτ] using hi.2) hy
  have hW' : FixedCylinderWindows (r i) C α :=
    ⟨hW.1, fun y hy u hu => (hW.2.1 y hy u hu).trans hEα,
      fun y hy u hu => (hW.2.2.1 y hy u hu).trans hEα, hW.2.2.2⟩
  exact ⟨C, hCT, hCτ, ⟨by rw [hCτ]; exact hτ i, hCG, hW', hweak⟩, hX, hH, hW, hEnds⟩

private theorem installCaps {r : CylinderReturn} {C : CylinderData} {α E m : ℝ}
    (hG : GraphStage r C.trajectory α C.τ E C)
    (hE : E ≤ 1 / 4) (hτ' : C.τ < 1 / 100) (hcap : IsCapBound C.τ m)
    (hl : CylinderLiftOnStrip C) (heq : CylinderLiftEquations r C)
    (hspan : Icc (-3 : ℝ) 3 ⊆ C.heights.interior)
    (hEnd : CylinderStopEndpoints r α C.τ C.trajectory)
    (himp : ∀ y ∈ C.heights.withEnds, 0 < r.radius (C.center y) ∧
      ‖C.step r y‖ / r.radius (C.center y) < min α (1 / 200) ∧
      ‖deriv r.displacement (C.center y)‖ < α) :
    ∃ c : CylinderEnd → ℝ, CylinderCaps {C with capHeight := c} m := by
  have hg := hG.stopped.2.1
  have hh (s : CylinderEnd) (e : ℝ) (he : C.heights.endpoint s = (e : EReal)) :
      ∃ y ∈ C.heights.interior,
      capOffset s e y ∧
        ∀ x : ℝ, m ≤ ‖C.Δ ((x : ℂ) + (y : ℂ) * Complex.I)‖ := by
    obtain ⟨t, ht, ht'⟩ := finiteTimeEndpoint hg (hG.endpoints s).1 he
    have het : e = C.heightAtTime t := EReal.coe_injective (he.symm.trans ((hG.endpoints s).2 t ht))
    have hcenter := (graphCenters hg).2 t ht'
    have hy : e ∈ C.heights.withEnds := het ▸ hcenter.1
    have hcw : C.center e = C.trajectory.w t := het ▸ hcenter.2
    obtain ⟨hr, hrat, hder⟩ := himp e hy
    have hrα := (div_lt_iff₀ hr).mp (hrat.trans_le (min_le_left _ _))
    have hr200 := (div_lt_iff₀ hr).mp (hrat.trans_le (min_le_right _ _))
    -- The small radius ratio and derivative rule out the first two saturated tests.
    have hsat := (hEnd s t ht).2.2.2.2.2.2.2.2
    have hsat' : ∃ u ∈ closedBall (0 : ℂ) 100,
        ‖r.finiteIterate r.h (C.chart r e u) - C.chart r e u‖ =
          C.τ * ‖C.step r e‖ := by
      simp only [CylinderData.chart, CylinderData.step, hcw]
      rcases hsat with h | h | h
      · exact False.elim (hrα.ne (by simpa [CylinderData.step, CylinderTrajectory.d, hcw] using h))
      · exact False.elim (hder.ne (by simpa [hcw] using h))
      · exact h
    obtain ⟨P, hP, hB⟩ := windowCapTriple hτ' hg hG.windows hE hl heq hy
      (by linarith) (hG.stopped.2.2.2 e hy).2.2 hsat'
    exact finiteCap hcap hl hspan he hP hB
  classical
  let c (s : CylinderEnd) : ℝ :=
    if h : ∃ e : ℝ, C.heights.endpoint s = (e : EReal) then
      (hh s h.choose h.choose_spec).choose
    else 0
  refine ⟨c, hcap.1, ?_⟩
  intro s e he
  have h : ∃ e : ℝ, C.heights.endpoint s = (e : EReal) := ⟨e, he⟩
  have he' : h.choose = e := EReal.coe_injective (h.choose_spec.symm.trans he)
  have hc := (hh s h.choose h.choose_spec).choose_spec
  have hcy : c s = (hh s h.choose h.choose_spec).choose := by simp only [c, dite_eq_left h]
  have hco : capOffset s e (c s) := by rw [hcy, ← he']; exact hc.2.1
  have hci : c s ∈ C.heights.interior := hcy.symm ▸ hc.1
  have hcb : ∀ x : ℝ, m ≤ ‖C.Δ ((x : ℂ) + (c s : ℂ) * Complex.I)‖ := hcy.symm ▸ hc.2.2
  refine ⟨?_, hci, hcb⟩
  cases s <;> exact hco

private theorem construct (m : ℝ → ℝ) (hm : ∀ s : ℝ, 0 < s → s < 1 / 100 → IsCapBound s (m s)) {ι : Type} (l : Filter ι) (index : ι → ℕ)
    (hi : Tendsto index l atTop) (r : ι → CylinderReturn) (θ : ι → ℝ)
    (hInput : CylinderInput l r) (hθ : ∀ᶠ i in l, 0 < θ i)
    (hθlim : Tendsto θ l (𝓝 0))
    (hImprove : ∃ β > (0 : ℝ), ∀ C : ι → CylinderData,
      Tendsto (fun i => (C i).τ) l (𝓝 0) →
      (∀ᶠ i in l, StoppedWindowBounds (r i) (C i) β) →
      CylinderImprovement l r C) :
    WindowConstruction m l r θ := by
  classical
  obtain ⟨τ, hτ, hslow, hθm⟩ := slowLongReturn m hm l index hi r θ hInput.1 hθ hθlim
  obtain ⟨β, hβ, himp⟩ := hImprove
  obtain ⟨α₀, hα₀, htrack⟩ := RtTrack.stoppedTrack
  obtain ⟨K, b₀, hK, hb₀, hd⟩ := RtTrack.distortion
  obtain ⟨v, hv, hwin⟩ := windowGraph β hβ
  let α := min β (min (α₀ / 2) (min (b₀ / 2) (v / K)))
  have hα : 0 < α := by
    dsimp [α]
    exact lt_min hβ (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hαβ : α ≤ β := min_le_left _ _
  have hα₁ : α < α₀ := (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith))
  have hα₂ : α < b₀ := (min_le_right _ _).trans_lt
    ((min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith)))
  have hα₃ : K * α ≤ v := by
    have h := (min_le_right β _).trans ((min_le_right (α₀ / 2) _).trans
      (min_le_right (b₀ / 2) (v / K)))
    simpa [mul_comm] using (le_div_iff₀ hK).mp h
  obtain ⟨T, hT, htrack⟩ := htrack l r τ hInput.1 hslow α hα hα₁
  obtain ⟨C₀, h₀⟩ := selectEventually (P := fun i C =>
      C.trajectory = T i ∧ C.τ = τ i ∧ StoppedWindowBounds (r i) C β) (by
    filter_upwards [hT, firstVelocity hα hα₂ hα₃ hd hT] with i ht hvel
    obtain ⟨C, hCT, hCτ, hg, hw, _, _, _⟩ := hwin _ _ _ _ ht.1 ht.2 hvel
    refine ⟨C, hCT, hCτ, by rw [hCτ]; exact (hτ i).1, hg, hw, fun y hy => ?_⟩
    obtain ⟨hr, hd, hl⟩ := weakTestsAtHeight hg (by simpa [hCT, hCτ] using ht.1)
      (by simpa [hCT, hCτ] using ht.2) hy
    have hr' : 0 ≤ (r i).radius (C.center y) := by
      by_contra! hh
      exact (not_lt_of_ge ((norm_nonneg _).trans hr)) (mul_neg_of_pos_of_neg hα hh)
    exact ⟨hr.trans (mul_le_mul_of_nonneg_right hαβ hr'), hd.trans hαβ, hl⟩)
  -- Improvements in the moving charts depend only on the physical centers.
  -- They therefore give velocity bounds on the same stopped time interval.
  have hv' := graphVelocity (h₀.mono fun i h => ⟨h.1, h.2.2.2.1⟩)
    (himp C₀ (hslow.1.congr' (h₀.mono fun _ h => h.2.1.symm)) (h₀.mono fun _ h => h.2.2)).2.2.2
  let E (n : ℕ) := min (min α (1 / 4)) (1 / ((n : ℝ) + 1))
  have hE (n) : 0 < E n ∧ E n ≤ α ∧ E n ≤ 1 / 4 :=
    ⟨lt_min (lt_min hα (by norm_num)) (by positivity),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _)⟩
  -- Choose a single graph family with vanishing errors on the improved trajectory.
  have htE : Tendsto E atTop (𝓝 0) := by
    have hmin : 0 ≤ min α (1 / 4 : ℝ) := le_min hα.le (by norm_num)
    simpa only [E, min_eq_right hmin] using
      (tendsto_const_nhds.min tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun n : ℕ => min (min α (1 / 4)) (1 / ((n : ℝ) + 1))) atTop
          (𝓝 (min (min α (1 / 4)) 0)))
  have hmake (n : ℕ) := graphAtError (hE n).1 (hE n).2.1 (fun i => (hτ i).1) hT hv'
  obtain ⟨j, hj, hg⟩ := existsDiagonal hi hmake
  obtain ⟨C₁, h₁⟩ := selectEventually hg
  have h₁β : ∀ᶠ i in l, StoppedWindowBounds (r i) (C₁ i) β := by
    filter_upwards [h₁] with i h
    obtain ⟨hp, hg, hW, hs⟩ := h.stopped
    refine ⟨hp, hg, ⟨hW.1, fun y hy u hu => (hW.2.1 y hy u hu).trans hαβ,
      fun y hy u hu => (hW.2.2.1 y hy u hu).trans hαβ, hW.2.2.2⟩, fun y hy => ?_⟩
    obtain ⟨hr, hd, hl⟩ := hs y hy
    have hr' : 0 ≤ (r i).radius ((C₁ i).center y) := by
      by_contra! hh
      exact (not_lt_of_ge ((norm_nonneg _).trans hr)) (mul_neg_of_pos_of_neg hα hh)
    exact ⟨hr.trans (mul_le_mul_of_nonneg_right hαβ hr'), hd.trans hαβ, hl⟩
  have hτlim : Tendsto (fun i => (C₁ i).τ) l (𝓝 0) :=
    hslow.1.congr' (h₁.mono fun _ h => h.tolerance.symm)
  obtain ⟨⟨δ, hδ, hmargin⟩, hF, hG, hImp⟩ := himp C₁ hτlim h₁β
  have hspan (B : ℝ) (hB : 0 < B) : ∀ᶠ i in l, Icc (-B) B ⊆ (C₁ i).heights.interior := by
    have ht := htrack.1 (2 * B) (by positivity)
    filter_upwards [h₁, ht] with i h hi
    exact heightsContain h.stopped.2.1 (by simpa [h.trajectory] using h.speed)
      (hE (j i)).2.2 hB (by simpa [h.trajectory] using hi)
  have hratio := hImp.1 _ (lt_min hα (by norm_num : (0 : ℝ) < 1 / 200))
  have hder := hImp.2 α hα
  obtain ⟨out, hout⟩ := selectEventually (β := (ℂ → ℂ) × (CylinderEnd → ℝ))
    (P := fun i f =>
      let C := {C₁ i with Δ := f.1, capHeight := f.2}
      CylinderLiftOnStrip C ∧ CylinderLiftDerivativeBound C 2 ∧
      CylinderLiftEquations (r i) C ∧ CylinderCaps C (m C.τ)) (by
    filter_upwards [h₁, hT, hspan 3 (by norm_num), hratio, hder] with i hg ht hs hr hd
    have hτ' : (C₁ i).τ < 1 / 100 := by rw [hg.tolerance]; exact (hτ i).2
    obtain ⟨Δ, hL, hLd, hLe⟩ := liftAtGraph hg.stopped hg.windows (hE _).1.le (hE _).2.2 hτ'
    let C := {C₁ i with Δ := Δ}
    have hg' : GraphStage (r i) C.trajectory α C.τ (E (j i)) C :=
      ⟨rfl, rfl, hg.stopped, hg.slope, by simpa [C, hg.trajectory] using hg.speed,
        hg.windows, by simpa [C, hg.trajectory] using hg.endpoints⟩
    obtain ⟨c, hc⟩ := installCaps hg' (hE _).2.2 hτ' (hm _ hg.stopped.1 hτ') hL hLe hs
      (by simpa [C, hg.trajectory, hg.tolerance] using ht.2) (fun y hy =>
        ⟨(hr y hy).1, (hr y hy).2, hd y hy⟩)
    exact ⟨(Δ, c), hL, hLd, hLe, hc⟩)
  let C i := {C₁ i with Δ := (out i).1, capHeight := (out i).2}
  have hsmall (e : ℝ) (he : 0 < e) : ∀ᶠ i in l,
      FixedCylinderWindows (r i) (C i) e ∧
      (∀ y ∈ (C i).heights.withEnds, |derivWithin (C i).x₀ (C i).heights.withEnds y| ≤ e) ∧
      ∀ t ∈ (C i).trajectory.time.withEnds,
        |derivWithin (C i).heightAtTime (C i).trajectory.time.withEnds t - 1| ≤ e := by
    filter_upwards [h₁, ((htE.comp hj).eventually (gt_mem_nhds he))] with i h hi
    refine ⟨⟨h.windows.1, fun y hy u hu => (h.windows.2.1 y hy u hu).trans hi.le,
      fun y hy u hu => (h.windows.2.2.1 y hy u hu).trans hi.le, h.windows.2.2.2⟩,
      fun y hy => (h.slope y hy).trans hi.le, fun t ht => ?_⟩
    have hs' : |derivWithin (C i).heightAtTime (T i).time.withEnds t - 1| ≤ E (j i) :=
      h.speed t (by simpa [C, h.trajectory] using ht)
    exact (show _ ≤ E (j i) from by simpa [C, h.trajectory] using hs').trans hi.le
  refine ⟨α, hα, C, ?_, hImp, ?_, ?_⟩
  · refine ⟨?_, hτlim, ?_, ?_, ?_, ?_, ?_, ?_, hF, hG, ?_, ?_, ?_⟩
    · filter_upwards [h₁, hout] with i hg hl
      have hw : CylinderWindowsOn (C i) 8 := ⟨hg.windows.1.1, fun y hy =>
        let h := hg.windows.1.2 y hy
        ⟨(closedBall_subset_closedBall (by norm_num : (8 : ℝ) ≤ 10)).trans h.1,
          h.2.mono (closedBall_subset_closedBall (by norm_num : (8 : ℝ) ≤ 10))⟩⟩
      refine ⟨hg.stopped.1, hg.stopped.2.1, hw, fun y hy => ?_, hl.1, hl.2.2.1⟩
      simpa [C, CylinderData.step, CylinderData.center, CylinderData.graph] using (hg.stopped.2.2.2 y hy).2.2 0
        (mem_closedBall_self (by norm_num : (0 : ℝ) ≤ 100))
    · refine EReal.tendsto_nhds_bot_iff_real.mpr fun x => ?_
      have hB : 0 < |x| + 1 := by positivity
      filter_upwards [hspan _ hB] with i hi
      have hh := (hi (left_mem_Icc.mpr (by linarith))).1
      exact hh.trans (EReal.coe_lt_coe_iff.mpr (by linarith [neg_abs_le x]))
    · refine EReal.tendsto_nhds_top_iff_real.mpr fun x => ?_
      have hB : 0 < |x| + 1 := by positivity
      filter_upwards [hspan _ hB] with i hi
      have hh := (hi (right_mem_Icc.mpr (by linarith))).2
      exact (EReal.coe_lt_coe_iff.mpr (by linarith [le_abs_self x])).trans hh
    · intro e he
      exact (hsmall _ (half_pos he)).mono fun i h y hy => (h.2.1 y hy).trans_lt (half_lt_self he)
    · intro e he
      exact (hsmall _ (half_pos he)).mono fun i h t ht => (h.2.2 t ht).trans_lt (half_lt_self he)
    · intro e he
      exact (hsmall _ he).mono fun i h y hy u hu =>
        h.1.2.1 y hy u (closedBall_subset_closedBall (by norm_num : (8 : ℝ) ≤ 10) hu)
    · intro e he
      exact (hsmall _ he).mono fun i h y hy u hu =>
        h.1.2.2.1 y hy u (closedBall_subset_closedBall (by norm_num : (8 : ℝ) ≤ 10) hu)
    · exact ⟨δ, hδ, hmargin.mono fun _ h => h.2.1⟩
    · exact ⟨2, by norm_num, hout.mono fun _ h => h.2.1⟩
    · exact boundedDerivatives (h₁.mono fun _ h => h.windows.1)
        (boundedWindowValues htrack (h₁.mono fun _ h => ⟨h.trajectory, h.stopped.2.1⟩) hsmall)
  · filter_upwards [h₁, hT, hout] with i h ht hl
    exact ⟨by simpa [C, h.trajectory, h.tolerance] using ht.1,
      by simpa [C, h.trajectory, h.tolerance] using ht.2, h.stopped, hl.2.2.2⟩
  · refine ⟨?_, hθm.2.congr' EventuallyEq.rfl ?_⟩
    · exact (hout.mono fun _ h => h.2.2.2.1)
    · exact h₁.mono fun _ h => congrArg m h.tolerance.symm



theorem rtCylWindows_conditional (m : ℝ → ℝ) (hm : ∀ s : ℝ, 0 < s → s < 1 / 100 → IsCapBound s (m s)) (improve : rtImprove_type) : rtCylWindows_type m := by
  intro f outer inner r θ hf hsetup hinput hθ hθlim
  have hi : Tendsto (Prod.fst : ℕ × ℕ → ℕ) (successiveReturnFilter outer inner) atTop := by
    refine tendsto_atTop.2 fun n => Filter.eventually_curry_iff.mpr ?_
    have hn : ∀ᶠ i in freeFilter outer, n ≤ i := outer.property (eventually_ge_atTop n)
    exact hn.mono fun _ h => .of_forall fun _ => h
  apply construct m hm _ Prod.fst hi r θ hinput hθ hθlim
  obtain ⟨β, hβ, h⟩ := improve
  exact ⟨β, hβ, fun C => h f outer inner r C hf hsetup hinput⟩

theorem rtCylWindowsFixed_conditional (m : ℝ → ℝ) (hm : ∀ s : ℝ, 0 < s → s < 1 / 100 → IsCapBound s (m s)) (improve : rtImproveFixed_type) : rtCylWindowsFixed_type m := by
  intro f u r θ hf hsetup hinput hθ hθlim
  have hi : Tendsto (id : ℕ → ℕ) (fixedReturnFilter u) atTop := by
    cases u with
    | none => exact tendsto_id
    | some u => exact tendsto_id.mono_left u.property
  apply construct m hm _ id hi r θ hinput hθ hθlim
  obtain ⟨β, hβ, h⟩ := improve
  exact ⟨β, hβ, fun C => h f u r C hf hsetup hinput⟩

private theorem primitiveCylinder_of_windows {m : ℝ → ℝ} {ι : Type} {l : Filter ι}
    {r : ι → CylinderReturn} {θ : ι → ℝ}
    (hwindows : WindowConstruction m l r θ)
    (hzeros : ∀ C : ι → CylinderData, CylinderPartOne l r C →
      ∀ᶠ i in l, CylinderZeros (r i) (C i)) :
    PrimitiveCylinder m l r θ := by
  classical
  obtain ⟨α, hα, C, hone, himproved, hstopped, hscale⟩ := hwindows
  have hlimits := eventually_cylinder_end_limits hone himproved
    (hstopped.mono fun _ hi => hi.2.2.1)
  let IsEndLimit (i : ι) (s : CylinderEnd) (p : ℂ) : Prop :=
    Tendsto (C i).center ((C i).heights.atInfiniteEnd s) (𝓝 p) ∧
      (r i).iterate (r i).h p = sphereFinite p ∧ (r i).iterate (r i).k p = sphereFinite p
  let endPoint (i : ι) (s : CylinderEnd) : ℂ :=
    if h : ∃ p, IsEndLimit i s p then Classical.choose h else 0
  let D (i : ι) : CylinderData := { C i with endPoint := endPoint i }
  refine ⟨D, ⟨hone, ?_, hscale⟩, himproved, α, hα, ?_⟩
  · filter_upwards [hlimits, hstopped, hzeros C hone] with i hli hsi hzi
    refine ⟨hli.1, hsi.2.2.2, ?_, hzi⟩
    intro s hs
    have hex : ∃ p, IsEndLimit i s p := hli.2 s hs
    change IsEndLimit i s (endPoint i s)
    dsimp only [endPoint]
    rw [dite_eq_left hex]
    exact Classical.choose_spec hex
  · exact hstopped.mono fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1⟩

theorem cylPrimitiveFixed_conditional {m : ℝ → ℝ} (windows : rtCylWindowsFixed_type m) :
    cylPrimitiveFixed_type m := by
  intro f u r θ hmap hsetup hinput hθpos hθ
  apply primitiveCylinder_of_windows (windows f u r θ hmap hsetup hinput hθpos hθ)
  intro C hone
  exact cylinderZerosFixed f u r C hmap hsetup hone

theorem cylPrimitive_conditional {m : ℝ → ℝ} (windows : rtCylWindows_type m) : cylPrimitive_type m := by
  intro f outer inner r θ hmap hsetup hinput hθpos hθ
  apply primitiveCylinder_of_windows (windows f outer inner r θ hmap hsetup hinput hθpos hθ)
  intro C hone
  exact cylinderZerosSuccessive f outer inner r C (fun j n => hmap (j, n)) hsetup hone


/-- One function works for both versions and for all inputs. -/
theorem common_cap :
    ∃ m : ℝ → ℝ, (∀ s : ℝ, 0 < s → s < 1 / 100 → IsCapBound s (m s)) ∧
      cylPrimitiveFixed_type m ∧ cylPrimitive_type m := by
  obtain ⟨m, hm⟩ := capBounds
  exact ⟨m, hm, cylPrimitiveFixed_conditional (rtCylWindowsFixed_conditional m hm rtImproveFixed),
    cylPrimitive_conditional (rtCylWindows_conditional m hm rtImprove)⟩
/-- Reintroducing the original existential gives exactly the two
    library specifications, with no changes to the cylinder output. -/
theorem original_interfaces :
    CylPrimitiveSpec.cylPrimitiveFixed_type ∧ CylPrimitiveSpec.cylPrimitive_type := by
  obtain ⟨m, _, hf, hs⟩ := common_cap
  constructor
  · intro f u r θ hmap hsetup hinput hpos hlim
    exact ⟨m, hf f u r θ hmap hsetup hinput hpos hlim⟩
  · intro f outer inner r θ hmap hsetup hinput hpos hlim
    exact ⟨m, hs f outer inner r θ hmap hsetup hinput hpos hlim⟩
#print axioms common_cap
#print axioms original_interfaces
end YeChenII.NILFUniform

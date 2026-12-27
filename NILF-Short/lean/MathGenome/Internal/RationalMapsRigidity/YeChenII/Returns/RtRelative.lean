import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtRelative
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtExtendShort
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtConstantGenerator
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtGoodZoom
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtStrip
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtOrder

noncomputable section

open Set Filter Metric Function MeasureTheory
open scoped Topology

namespace YeChenII

open DiskSpec (S disk UnitPhase)
open RatdefsSpec (Rat)
local notation "ratIterate" => RatdefsSpec.ratIterate
open CoefficientSpec FieldsSpec LimitSpec GermSpec DegreeDefsSpec LagSpec RtLagChangeSpec
open RtOppDataSpec RtExtendShortSpec RtRelativeSpec
open private rect_antitone rect_move rect_open opposite_chart_univalent rat_prefix_holomorphic
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtEarliest
open private return_displacement_data mean_near from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtExtendShort

namespace RelativeReturnProof

private theorem mem_strip {lo hi : ℝ} {z : ℂ} :
    z ∈ RtStripSpec.strip lo hi ↔ lo < z.im ∧ z.im < hi := by
  simp [RtStripSpec.strip, RtEndChartSpec.strip, RtEndChartSpec.height]

private theorem period_segment {a : ℝ} (ha : 0 < a) {F : ℂ → ℂ}
    {lo hi M : ℝ} {u : ℂ}
    (hu : u ∈ RtStripSpec.strip lo hi)
    (hperiod : RtStripSpec.PeriodicOn a (RtStripSpec.strip lo hi) F)
    (hbound : ∀ t ∈ Icc (0 : ℝ) 1, ‖F (u + ((t * a : ℝ) : ℂ))‖ ≤ M) :
    ∀ z : ℂ, z.im = u.im → ‖F z‖ ≤ M := by
  intro z hz
  let G := fun t : ℝ => F (u + ((t * a : ℝ) : ℂ))
  have hp : Function.Periodic G 1 := by
    intro t
    have hs (s : ℝ) : u + (s : ℂ) ∈ RtStripSpec.strip lo hi := by
      simpa [mem_strip] using hu
    simpa only [G, add_mul, one_mul, Complex.ofReal_add, ← add_assoc] using
      hperiod _ (hs (t * a)) (by simpa only [Complex.ofReal_add, ← add_assoc] using hs (t * a + a))
  let t := (z.re - u.re) / a
  have ht : z = u + ((t * a : ℝ) : ℂ) := by
    apply Complex.ext
    · simp [t, div_mul_cancel₀ _ ha.ne']
    · simpa using hz
  have he : G t = G (Int.fract t) := by
    simpa only [zsmul_one, Int.fract, sub_add_cancel] using
      hp.zsmul ⌊t⌋ (Int.fract t)
  change ‖F z‖ ≤ M
  rw [ht]
  exact (congrArg norm he).le.trans (hbound (Int.fract t)
    ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩)

private theorem strip_estimate {A : OppositeChoice} {D : ℂ → ℂ} {m u v : ℂ}
    (ha : 0 < A.a) (hr₁ : Real.sqrt A.a ≤ 1)
    (hhol : DifferentiableOn ℂ D (oppositeRectangle A (4 * Real.sqrt A.a)))
    (hper : RtStripSpec.PeriodicOn A.a (oppositeRectangle A (4 * Real.sqrt A.a)) D)
    (hmean : ∀ z ∈ oppositeRectangle A (4 * Real.sqrt A.a),
      z + (A.a : ℂ) ∈ oppositeRectangle A (4 * Real.sqrt A.a) →
      m = RtStripSpec.mean A.a D z)
    (hu : ∀ t ∈ Icc (0 : ℝ) 1,
      u + ((t * A.a : ℝ) : ℂ) ∈ oppositeRectangle A (4 * Real.sqrt A.a) ∧
        ‖D (u + ((t * A.a : ℝ) : ℂ)) - m‖ ≤ ‖m‖)
    (hv : ∀ t ∈ Icc (0 : ℝ) 1,
      v + ((t * A.a : ℝ) : ℂ) ∈ oppositeRectangle A (4 * Real.sqrt A.a) ∧
        ‖D (v + ((t * A.a : ℝ) : ℂ)) - m‖ ≤ ‖m‖)
    (hy : u.im < v.im)
    (htrim : ∀ z ∈ oppositeRectangle A (10 * Real.sqrt A.a),
      u.im + Real.sqrt A.a ≤ z.im ∧ z.im + Real.sqrt A.a ≤ v.im) :
    ∀ z ∈ oppositeRectangle A (10 * Real.sqrt A.a),
      ‖D z - m‖ ≤ 4 * ‖m‖ * Real.exp (-(2 * Real.pi) / Real.sqrt A.a) := by
  let a := A.a
  let r := Real.sqrt a
  let X := 3 / 2 + 20 * r
  let lo := A.zMinus.im - 16 * r
  let hi := A.zPlus.im + 16 * r
  have hr : 0 < r := Real.sqrt_pos.mpr ha
  have hsq : r ^ 2 = a := Real.sq_sqrt ha.le
  have har : a ≤ r := by nlinarith [mul_le_mul_of_nonneg_left hr₁ hr.le]
  have hrect : RtStripSpec.rectangle (-X) X lo hi = oppositeRectangle A (4 * r) := by
    ext z
    change (z ∈ RtStripSpec.strip lo hi ∧ -X < z.re ∧ z.re < X) ↔
      |z.re| < 3 / 2 + 24 * r - 4 * r ∧
        A.zMinus.im - 20 * r + 4 * r < z.im ∧ z.im < A.zPlus.im + 20 * r - 4 * r
    rw [mem_strip, abs_lt]
    dsimp [X, lo, hi]
    constructor <;> rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩ <;>
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  let G : ℂ → ℂ := fun z => D z - m
  obtain ⟨F, hF, hFp, hEq, _⟩ :=
    periodicRectangleExtension a (-X) X lo hi G ha (by dsimp [X]; linarith)
      (by rw [hrect]; exact hhol.sub (differentiableOn_const m))
      (by rw [hrect]; exact fun z hz hw => congrArg (fun x : ℂ => x - m) (hper z hz hw))
  have hu₀ : u ∈ RtStripSpec.rectangle (-X) X lo hi := by
    rw [hrect]; simpa using (hu 0 (by norm_num)).1
  have hv₀ : v ∈ RtStripSpec.rectangle (-X) X lo hi := by
    rw [hrect]; simpa using (hv 0 (by norm_num)).1
  have hseg (w : ℂ) (hw : ∀ t ∈ Icc (0 : ℝ) 1,
      w + ((t * a : ℝ) : ℂ) ∈ oppositeRectangle A (4 * r) ∧
      ‖D (w + ((t * a : ℝ) : ℂ)) - m‖ ≤ ‖m‖) :
      ∀ t ∈ Icc (0 : ℝ) 1, ‖F (w + ((t * a : ℝ) : ℂ))‖ ≤ ‖m‖ := by
    intro t ht
    rw [hEq (hrect ▸ (hw t ht).1)]
    exact (hw t ht).2
  have hmax := periodicStripMaximum a lo hi u.im v.im ‖m‖ F ha
    (mem_strip.mp hu₀.1).1 hy (mem_strip.mp hv₀.1).2 hF hFp
    (fun z hz => hz.elim
      (period_segment ha hu₀.1 hFp (hseg u hu) z)
      (period_segment ha hv₀.1 hFp (hseg v hv) z))
  have hmeanF : RtStripSpec.mean a F u = 0 := by
    have hmap : MapsTo (fun t : ℝ => u + (t : ℂ)) (uIcc 0 a)
        (RtStripSpec.rectangle (-X) X lo hi) := by
      intro t ht
      rw [uIcc_of_le ha.le] at ht
      rw [hrect]
      have hta : t / a ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg ht.1 ha.le, (div_le_iff₀ ha).mpr (by simpa using ht.2)⟩
      have hs := (hu (t / a) hta).1
      change u + (((t / a) * a : ℝ) : ℂ) ∈ oppositeRectangle A (4 * r) at hs
      rwa [div_mul_cancel₀ _ ha.ne'] at hs
    have hDint : IntervalIntegrable (fun t : ℝ => D (u + (t : ℂ))) volume 0 a :=
      (hhol.continuousOn.comp (by fun_prop) (by simpa [hrect] using hmap)).intervalIntegrable
    have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    have hm := hmean u (hrect ▸ hu₀) (by simpa using (hu 1 (by norm_num)).1)
    unfold RtStripSpec.mean at hm ⊢
    rw [intervalIntegral.integral_congr (fun t ht => hEq (hmap ht)),
      intervalIntegral.integral_sub hDint intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, Complex.real_smul, mul_sub, ← hm,
      ← mul_assoc, inv_mul_cancel₀ haC, one_mul, sub_self]
  have hFs : DifferentiableOn ℂ F (RtStripSpec.strip u.im v.im) :=
    hF.mono fun z hz => mem_strip.mpr
      ⟨(mem_strip.mp hu₀.1).1.trans (mem_strip.mp hz).1,
        (mem_strip.mp hz).2.trans (mem_strip.mp hv₀.1).2⟩
  have hsub : RtStripSpec.strip u.im v.im ⊆ RtStripSpec.strip lo hi :=
    fun z hz => mem_strip.mpr
      ⟨(mem_strip.mp hu₀.1).1.trans (mem_strip.mp hz).1,
        (mem_strip.mp hz).2.trans (mem_strip.mp hv₀.1).2⟩
  intro z hz
  obtain ⟨hz₁, hz₂⟩ := htrim z hz
  have hzF : z ∈ RtStripSpec.strip u.im v.im :=
    mem_strip.mpr ⟨by linarith, by linarith⟩
  have hmz := periodicStripMean a lo hi F ha hF hFp z (hsub hzF) u hu₀.1
  have hdec := periodicStripDecay a u.im v.im ‖m‖ F ha hFs
    (fun w hw hw' => hFp w (hsub hw) (hsub hw'))
    (fun w hw => hmax w (mem_strip.mp hw).1.le (mem_strip.mp hw).2.le)
    r z har hz₁ hz₂
  have hratio : r / a = 1 / r := by
    apply (div_eq_div_iff ha.ne' hr.ne').2
    simpa [pow_two] using hsq
  rw [hmz, hmeanF, sub_zero, hEq (hrect ▸ rect_antitone A (by linarith : 4 * r ≤ 10 * r) hz),
    hratio, mul_one_div] at hdec
  exact hdec

open private mobius_conjugate_rat criticalUnderConjugacy conjugateJuliaField
  conjugateChartLimit finite_chart_univalent pull_eqOn_of_eqOn
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtOrder
open private l1_replace finite_charts generator_at_pair return_identity_of_displacement
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtConstantGenerator

private theorem constant_limit_in_omitting_charts {d : ℕ} {hd : 2 ≤ d} {f : Rat d}
    {μ : SphereCoefficient univ} (hμ : NormalizedJuliaField hd f μ)
    {c : S} (hc : c ∈ DegreeDefsSpec.criticalSet univ f.val) {p : ℕ → ℕ} (hp : ∀ n, 1 ≤ p n)
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) {Y : ℕ → ℂ → S} {W : ℕ → ℂ → ℂ}
    {ν : ℂ} (hν : ν ≠ 0) :
    let U := fun n => ball (0 : ℂ) (R n)
    (∀ᶠ n in atTop, DiskSpec.PlaneSphereUnivalentOn (U n) (Y n) ∧ c ∉ Y n '' U n) →
    CoefficientTendstoLocallyL1 atTop U (fun n => planeSphereBeltramiPull (Y n) μ)
      univ (fun _ => ν) →
    NearDiagonalSeparation atTop f U Y p →
    (∀ K : Set ℂ, IsCompact K → ∀ᶠ n in atTop, ∀ z ∈ K,
      z ∈ U n ∧ z + W n z ∈ U n ∧ ratIterate f (p n) (Y n z) = Y n (z + W n z)) →
    TendstoLocallyUniformlyOn atTop dist U W univ (fun _ => 0) →
    (∀ᶠ n in atTop, W n 1 = W n 0) →
    ∃ (θ : ℕ → ℝ) (φ : ℕ → ℕ) (v : ℂ),
      (∀ n, 0 < θ n) ∧ StrictMono φ ∧ ‖v‖ = 1 ∧
      TendstoLocallyUniformlyOn atTop dist (U ∘ φ)
        (fun n z => W (φ n) z / (θ (φ n) : ℂ)) univ (fun _ => v) := by
  intro U hY hL hsep hgraph hzero hperiod
  obtain ⟨M, hM, hpole⟩ := exists_mobius_pole c
  obtain ⟨g, hg⟩ := mobius_conjugate_rat f hM
  obtain ⟨β, hβ, hβeq⟩ := conjugateJuliaField hM hμ hg
  let H := D12Complex.Mobius.mobiusMap M
  have hH := D12Complex.Mobius.mobiusMap_holomorphic M hM
  have hI : Injective H := (D12Complex.Mobius.mobiusMap_bijective M hM).1
  have hsem : Semiconj H f.val g.val := by
    intro z
    rw [hg, comp_apply, comp_apply, (D12Complex.Mobius.mobiusMap_inverse M hM).1 z]
  have hinf := (criticalUnderConjugacy hM hg c).2 hc
  rw [hpole] at hinf
  let Z n := DiskSpec.finiteChart ∘ H ∘ Y n
  let Y' n := DiskSpec.sphereFinite ∘ Z n
  have hcharts : ∀ᶠ n in atTop,
      DiskSpec.UnivalentOn (U n) (Z n) ∧ EqOn (H ∘ Y n) (Y' n) (U n) := by
    filter_upwards [hY] with n hn
    have hfin : MapsTo (H ∘ Y n) (U n) DiskSpec.finiteChart.source :=
      fun z hz he => hn.2 ⟨z, hz, hI (he.trans hpole.symm)⟩
    have hU : DiskSpec.PlaneSphereUnivalentOn (U n) (H ∘ Y n) :=
      ⟨Germs.holomorphic_comp (M := .plane) (N := .sphere) (P := .sphere)
        hn.1.1 hH (mapsTo_univ _ _), hI.injOn.comp hn.1.2 (mapsTo_univ _ _)⟩
    exact ⟨finite_chart_univalent hU hfin, fun z hz => (DiskSpec.finiteChart.left_inv (hfin hz)).symm⟩
  have hL' : CoefficientTendstoLocallyL1 atTop U
      (fun n => planeSphereBeltramiPull (Y' n) β) univ (fun _ => ν) := by
    have hT := conjugateChartLimit hM hβeq (hY.mono fun _ hn => hn.1) hL
    refine l1_replace hT hL.1 EventuallyEq.rfl ?_
    filter_upwards [hcharts] with n hn
    filter_upwards [ae_restrict_mem (show MeasurableSet (U n) from isOpen_ball.measurableSet)] with z hz
    exact pull_eqOn_of_eqOn (μ := (β : S → ℂ)) isOpen_ball hn.2 hz
  have graph (n i : ℕ) (he : EqOn (H ∘ Y n) (Y' n) (U n))
      {z w : ℂ} (hz : z ∈ U n) (hw : w ∈ U n) :
      ratIterate g i (Y' n z) = Y' n w ↔ ratIterate f i (Y n z) = Y n w := by
    rw [← he hz, ← he hw, comp_apply, comp_apply]
    exact ⟨fun h => hI ((hsem.iterate_right i (Y n z)).trans h),
      fun h => (hsem.iterate_right i (Y n z)).symm.trans (congrArg H h)⟩
  have hs' : NearDiagonalSeparation atTop g U Y' p := by
    intro K hK
    obtain ⟨δ, hδ, hs⟩ := hsep K hK
    refine ⟨δ, hδ, ?_⟩
    filter_upwards [hs, hcharts] with n hs hn i z w hz hj
    exact hs i z w hz ⟨hj.1, hj.2.1, hj.2.2.1,
      (graph n i hn.2 hj.2.1 hj.2.2.1).1 hj.2.2.2⟩
  have hg' : ∀ K : Set ℂ, IsCompact K → ∀ᶠ n in atTop, ∀ z ∈ K,
      z ∈ U n ∧ z + W n z ∈ U n ∧ ratIterate g (p n) (Y' n z) = Y' n (z + W n z) := by
    intro K hK
    filter_upwards [hgraph K hK, hcharts] with n hK' hn z hz
    obtain ⟨hu, hw, he⟩ := hK' z hz
    exact ⟨hu, hw, (graph n (p n) hn.2 hu hw).2 he⟩
  have hZ := hcharts.mono fun _ hn => hn.1
  have hid := return_identity_of_displacement hg' hzero
  obtain ⟨θ, φ, v, hθ, _, _, hφ, hv, hlim⟩ :=
    generator_at_pair hβ hν (finite_charts hZ) hL' hg' hperiod
      (genCompactUnivalent g p hd hinf hp R Z hR hZ hs' hid).2
  exact ⟨θ, φ, v, hθ, hφ, hv, hlim⟩

private theorem center_in_trim {A : OppositeChoice} {u : ℂ} {r : ℝ} (hr : 0 < r)
    (h : disk u (7 * r) ⊆ oppositeRectangle A 0) :
    u ∈ oppositeRectangle A (6 * r) := by
  have hb (w : ℂ) (hw : ‖w‖ = 6 * r) : u + w ∈ oppositeRectangle A 0 := by
    apply h
    change dist (u + w) u < 7 * r
    rw [dist_eq_norm, add_sub_cancel_left, hw]
    linarith
  have hx := hb (6 * r : ℝ) (by simp [Complex.norm_real, abs_of_nonneg hr.le])
  have hx' := hb (-(6 * r : ℝ) : ℂ) (by simp [Complex.norm_real, abs_of_nonneg hr.le])
  have hy := hb ((6 * r : ℝ) * Complex.I) (by simp [Complex.norm_real, abs_of_nonneg hr.le])
  have hy' := hb (-((6 * r : ℝ) * Complex.I)) (by simp [Complex.norm_real, abs_of_nonneg hr.le])
  have hx₁ : |(u + (6 * r : ℝ)).re| < 3 / 2 + 24 * Real.sqrt A.a := by
    simpa using hx.1
  have hx₂ : |(u + (-(6 * r : ℝ) : ℂ)).re| < 3 / 2 + 24 * Real.sqrt A.a := by
    simpa using hx'.1
  have hy₁ : (u + (6 * r : ℝ) * Complex.I).im < A.zPlus.im + 20 * Real.sqrt A.a := by
    simpa using hy.2.2
  have hy₂ : A.zMinus.im - 20 * Real.sqrt A.a < (u + (-((6 * r : ℝ) * Complex.I))).im := by
    simpa using hy'.2.1
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.neg_re, Complex.neg_im,
    Complex.mul_im, Complex.ofReal_im, Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero]
    at hx₁ hx₂ hy₁ hy₂
  exact ⟨abs_lt.mpr ⟨by linarith [(abs_lt.mp hx₂).1], by linarith [(abs_lt.mp hx₁).2]⟩,
    by linarith, by linarith⟩

private theorem height_geometry {I : OppositeInitialData} {A : OppositeChoice} {u v : ℂ}
    (ha : 0 < A.a) (hm : A.zMinus.im < A.zPlus.im)
    (hu : IsRelativeHeight I A false u) (hv : IsRelativeHeight I A true v) :
    u.im < v.im ∧ ∀ z ∈ oppositeRectangle A (10 * Real.sqrt A.a),
      u.im + Real.sqrt A.a ≤ z.im ∧ z.im + Real.sqrt A.a ≤ v.im := by
  have hr := Real.sqrt_pos.mpr ha
  have hu' := Complex.abs_im_le_norm (u - (A.zMinus - (12 * Real.sqrt A.a : ℝ) * Complex.I))
  have hv' := Complex.abs_im_le_norm (v - (A.zPlus + (12 * Real.sqrt A.a : ℝ) * Complex.I))
  have hu₁ := hu.1
  have hv₁ := hv.1
  simp only [Bool.false_eq_true, ite_false, ite_true, DiskSpec.disk, mem_ball, dist_eq_norm] at hu₁ hv₁
  have hU := abs_lt.mp (hu'.trans_lt hu₁)
  have hV := abs_lt.mp (hv'.trans_lt hv₁)
  simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero] at hU hV
  refine ⟨by linarith [hU.2, hV.1], fun z hz => ?_⟩
  simp only [oppositeRectangle] at hz
  exact ⟨by linarith [hz.2.1, hU.2], by linarith [hz.2.2, hV.1]⟩

private theorem sqrt_scale {a : ℕ → ℝ} (ha : ∀ᶠ n in atTop, 0 < a n)
    (hzero : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun n => Real.sqrt (a n)) atTop (𝓝 0) ∧
    Tendsto (fun n => Real.sqrt (a n) / a n) atTop atTop := by
  have hr : Tendsto (fun n => Real.sqrt (a n)) atTop (𝓝 0) :=
    by simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hzero
  have hpos := ha.mono fun _ hn => Real.sqrt_pos.2 hn
  refine ⟨hr, (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hr, hpos⟩)).congr' ?_⟩
  filter_upwards [ha] with n hn
  change (Real.sqrt (a n))⁻¹ = Real.sqrt (a n) / a n
  apply (eq_div_iff hn.ne').2
  have hrn := (Real.sqrt_pos.2 hn).ne'
  calc
    (Real.sqrt (a n))⁻¹ * a n =
        (Real.sqrt (a n))⁻¹ * (Real.sqrt (a n) * Real.sqrt (a n)) :=
      congrArg _ (by simpa only [pow_two] using (Real.sq_sqrt hn.le).symm)
    _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hrn, one_mul]

private theorem relative_error_from_segment {a ε : ℝ} {u m c : ℂ}
    {V : Set ℂ} {D : ℂ → ℂ} (han : 0 < a) (hε : 0 < ε) (hc : 0 < ‖c‖)
    (hDj : DifferentiableOn ℂ D V)
    (hm : ∀ z ∈ V, z + (a : ℂ) ∈ V →
      m = (a : ℂ)⁻¹ * ∫ t in (0 : ℝ)..a, D (z + (t : ℂ)))
    (hs : ∀ t ∈ Icc (0 : ℝ) 1, u + ((t * a : ℝ) : ℂ) ∈ V ∧
      ‖D (u + ((t * a : ℝ) : ℂ)) - c‖ ≤ min (1 / 4) (ε / 4) * ‖c‖) :
    m ≠ 0 ∧ ∀ t ∈ Icc (0 : ℝ) 1, ‖D (u + ((t * a : ℝ) : ℂ)) / m - 1‖ < ε := by
  let δ := min (1 / 4) (ε / 4)
  have hm' : ‖m - c‖ ≤ δ * ‖c‖ := by
    rw [hm (u) (by simpa using (hs 0 (by norm_num)).1)
      (by simpa using (hs 1 (by norm_num)).1)]
    refine mean_near (z := u) (c := c) han hDj ?_
    intro t ht
    rw [uIcc_of_le han.le] at ht
    have hx : t / a ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg ht.1 han.le, (div_le_iff₀ han).2 (by simpa using ht.2)⟩
    simpa only [div_mul_cancel₀ _ han.ne'] using hs _ hx
  have hmlo : ‖c‖ / 2 < ‖m‖ := by
    rw [norm_sub_rev] at hm'
    linarith [norm_le_norm_sub_add c (m), mul_le_mul_of_nonneg_right
      (show δ ≤ 1 / 4 from min_le_left _ _) hc.le]
  have hmpos : 0 < ‖m‖ := (half_pos hc).trans hmlo
  have hne := norm_pos_iff.mp hmpos
  refine ⟨hne, fun t ht => ?_⟩
  rw [← div_self hne, ← sub_div, norm_div, div_lt_iff₀ hmpos]
  have hcm : ‖c - m‖ ≤ δ * ‖c‖ := by rw [norm_sub_rev]; exact hm'
  have he := (norm_sub_le_norm_sub_add_norm_sub _ c _).trans (add_le_add (hs t ht).2 hcm)
  nlinarith [mul_le_mul_of_nonneg_right (show δ ≤ ε / 4 from min_le_right _ _) hc.le,
    mul_lt_mul_of_pos_left hmlo hε]

private theorem zoom_return_relative {d : ℕ} {hd : 2 ≤ d} {f : Rat d}
    {μ : SphereCoefficient univ} {ν : UnitPhase} {I : ℕ → OppositeInitialData}
    {A : ℕ → OppositeChoice} {p : ℕ → ℕ} {m u : ℕ → ℂ} {C : ℝ}
    (hI : OppositeInitialSequence hd f μ atTop ν I)
    (hA : ∀ᶠ n in atTop, IsOppositeChoice f (I n) (A n))
    (hp : ∀ n, 1 ≤ p n) :
    let a := fun n => (A n).a
    let r := fun n => Real.sqrt (a n)
    let U := fun n => oppositeChartDomain (I n) (A n)
    let P := fun n => oppositeChart (I n) (A n)
    let V := fun n => oppositeRectangle (A n) (4 * r n)
    let D := fun n z => chartInverse (U n) (P n) (ratIterate f (p n) (P n z)) - z
    (∀ᶠ n in atTop, PropagatedReturn f (U n) (P n) (V n) (a n) C (p n) (m n)) →
    (∀ᶠ n in atTop, ∀ l, 0 < l → l < p n →
      ∀ z : chartReturnDomain f l (U n) (P n), z.val ∈ V n →
        oppositeReturnGamma * a n / 2 < ‖chartReturnDisplacement f l (U n) (P n) z‖) →
    (∀ᶠ n in atTop, Disjoint (P n '' oppositeRectangle (A n) (2 * r n))
      (DegreeDefsSpec.criticalSet univ f.val)) →
    (∀ᶠ n in atTop, disk (u n) (7 * r n) ⊆ oppositeRectangle (A n) 0 ∧
      (A n).change (u n) ∈ RtRectangleDefSpec.trimmedRectangle 5 5 0 \ (I n).exceptional) →
    Tendsto (fun n => ‖m n‖ / a n) atTop (𝓝 0) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, m (φ n) ≠ 0 ∧ ∀ t ∈ Icc (0 : ℝ) 1,
        ‖D (φ n) (u (φ n) + ((t * a (φ n) : ℝ) : ℂ)) / m (φ n) - 1‖ < ε := by
  intro a r U P V D hprop hsep homit hu hm
  have ha : ∀ᶠ n in atTop, 0 < a n := hA.mono fun _ hn => hn.1
  have ha₀ : Tendsto a atTop (𝓝 0) := by
    apply squeeze_zero' (ha.mono fun _ hn => hn.le) ?_ hI.2.2.2.1
    filter_upwards [hI.2.2.1, hA] with n hi hc
    change (A n).a ≤ (I n).b₀
    linarith [hc.1, hc.2.1, hi.2.2.1]
  obtain ⟨hr₀, hR⟩ := sqrt_scale ha ha₀
  let B := fun n => ball (0 : ℂ) (r n / a n)
  let L := fun n z => u n + (a n : ℂ) * z
  let Y := fun n z => P n (L n z)
  let W := fun n z => D n (L n z) / (a n : ℂ)
  have hL : ∀ᶠ n in atTop, MapsTo (L n) (B n) (V n) := by
    filter_upwards [ha, hu] with n han hn w hw
    have hrn : 0 < r n := Real.sqrt_pos.2 han
    have hw' : ‖w‖ < r n / a n := by simpa [B, mem_ball, dist_zero_right] using hw
    have hdist : ‖L n w - u n‖ ≤ r n := by
      simpa [L, norm_mul, Complex.norm_real, Real.norm_of_nonneg han.le, mul_comm (a n)] using ((lt_div_iff₀ han).mp hw').le
    exact rect_antitone (A n) (by linarith : 4 * r n ≤ 6 * r n - r n)
      (rect_move (center_in_trim hrn hn.1) hdist)
  have hP : ∀ᶠ n in atTop, DiskSpec.PlaneSphereUnivalentOn (U n) (P n) := by
    filter_upwards [hI.2.2.1, hA] with n hi hn
    exact opposite_chart_univalent (I n) (A n) hi.1 hn.2.2.2.2.2.2.2.1
  obtain ⟨c, _, _, hc, _⟩ := rat_exists_two_critical hd f
  have hY : ∀ᶠ n in atTop, DiskSpec.PlaneSphereUnivalentOn (B n) (Y n) ∧ c ∉ Y n '' B n := by
    filter_upwards [hP, hprop, hL, ha, homit] with n hpn hpr hln han hm
    have hLU : MapsTo (L n) (B n) (U n) := fun z hz => (hpr.1 (hln hz)).1
    have hlhol : Holomorphic (M := .plane) (N := .plane) (B n) (L n) :=
      ⟨isOpen_ball, fun z hz => by dsimp [L]; fun_prop⟩
    refine ⟨⟨Germs.holomorphic_comp (M := .plane) (N := .plane) (P := .sphere)
      (f := L n) (g := P n) hlhol hpn.1 hLU, hpn.2.comp ?_ hLU⟩, ?_⟩
    · have hne : (a n : ℂ) ≠ 0 := by exact_mod_cast han.ne'
      intro z hz w hw eq
      exact mul_left_cancel₀ hne (add_left_cancel eq)
    · rintro ⟨z, hz, hzc⟩
      have hv := rect_antitone (A n) (by linarith [Real.sqrt_nonneg (a n)] : 2 * r n ≤ 4 * r n) (hln hz)
      exact Set.disjoint_left.1 hm ⟨L n z, hv, hzc⟩ hc
  have hcomp (K : Set ℂ) (hK : IsCompact K) : ∀ᶠ n in atTop, K ⊆ B n := by
    obtain ⟨N, hN⟩ := hK.isBounded.subset_ball (0 : ℂ)
    exact (hR.eventually (eventually_ge_atTop N)).mono fun _ hn => hN.trans (ball_subset_ball hn)
  have hL1 : CoefficientTendstoLocallyL1 atTop B (fun n => planeSphereBeltramiPull (Y n) μ)
      univ (fun _ => (ν : ℂ)) := by
    have h := goodCenterStepZoom hI hA hu
    exact ⟨fun K hK _ => hcomp K hK, h.2⟩
  have hSep : NearDiagonalSeparation atTop f B Y p := by
    intro K _
    refine ⟨oppositeReturnGamma / 2, by norm_num [RtOppDataSpec.oppositeReturnGamma], ?_⟩
    filter_upwards [hsep, hL, hP, hprop, ha] with n hsn hln hpn hpr han l z w hz hj
    obtain ⟨⟨hl, hlp⟩, hzb, hwb, he⟩ := hj
    have hwu : L n w ∈ U n := (hpr.1 (hln hwb)).1
    have hret : L n z ∈ chartReturnDomain f l (U n) (P n) :=
      ⟨(hpr.1 (hln hzb)).1, ⟨L n w, hwu, he.symm⟩⟩
    have hh := hsn l hl hlp ⟨_, hret⟩ (hln hzb)
    change oppositeReturnGamma * a n / 2 <
      ‖chartInverse (U n) (P n) (ratIterate f l (Y n z)) - L n z‖ at hh
    rw [he, show chartInverse (U n) (P n) (Y n w) = L n w from hpn.2.leftInvOn_invFunOn hwu,
      show L n w - L n z = (a n : ℂ) * (w - z) by dsimp [L]; ring,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg han.le] at hh
    exact (lt_of_mul_lt_mul_left (by linarith : a n * (oppositeReturnGamma / 2) <
      a n * ‖w - z‖) han.le).le
  have hW : TendstoLocallyUniformlyOn atTop dist B W univ (fun _ => 0) := by
    refine ⟨fun K hK _ => hcomp K hK, ?_⟩
    intro K hK _ ε hε
    have hsmall := (hm.add (tendsto_const_nhds.mul hr₀)).eventually
      (gt_mem_nhds (show (0 : ℝ) + C * 0 < ε by simpa))
    filter_upwards [hsmall, hcomp K hK, ha, hL, hprop] with n hn hk han hln hpr z hz
    have hrn : 0 < r n := Real.sqrt_pos.2 han
    have hsq : r n ^ 2 = a n := Real.sq_sqrt han.le
    have hnorm : ‖D n (L n z)‖ ≤ ‖D n (L n z) - m n‖ + ‖m n‖ := by
      simpa only [sub_add_cancel] using norm_add_le (D n (L n z) - m n) (m n)
    have hbound := hpr.2.2.1 (L n z) (hln (hk hz))
    change ‖D n (L n z) - m n‖ ≤ C * a n ^ 2 / r n at hbound
    have hb : C * a n ^ 2 / r n = a n * (C * r n) := by
      apply (div_eq_iff hrn.ne').2
      rw [← hsq]
      ring
    rw [hb] at hbound
    rw [dist_zero_right, norm_div, Complex.norm_real, Real.norm_of_nonneg han.le]
    apply (div_lt_iff₀ han).2
    change ‖m n‖ / a n + C * r n < ε at hn
    have hcalc := (div_lt_iff₀ han).1 (show ‖m n‖ / a n < ε - C * r n by linarith)
    nlinarith
  have hgraph (K : Set ℂ) (hK : IsCompact K) : ∀ᶠ n in atTop, ∀ z ∈ K,
      z ∈ B n ∧ z + W n z ∈ B n ∧ ratIterate f (p n) (Y n z) = Y n (z + W n z) := by
    obtain ⟨N, hN⟩ := hK.isBounded.subset_ball (0 : ℂ)
    filter_upwards [hcomp K hK, hW.2 K hK (subset_univ _) 1 one_pos, hL, hprop, ha,
      hR.eventually (eventually_ge_atTop (N + 1))] with n hk hw hln hpr han hrad z hz
    refine ⟨hk hz, ?_, ?_⟩
    · have hzn := hN hz
      rw [mem_ball, dist_zero_right] at hzn ⊢
      exact (norm_add_le _ _).trans_lt (by simp only [dist_zero_right] at hw; linarith [hw z hz])
    · have hret := (hpr.1 (hln (hk hz))).2
      have he := (surjOn_image (P n) (U n)).rightInvOn_invFunOn hret
      have hne : (a n : ℂ) ≠ 0 := by exact_mod_cast han.ne'
      have he' : L n (z + W n z) = chartInverse (U n) (P n)
          (ratIterate f (p n) (Y n z)) := by
        dsimp only [L, W, D, Y]
        field_simp
        ring
      change ratIterate f (p n) (Y n z) = P n (L n (z + W n z))
      rw [he']
      exact he.symm
  have hperiod : ∀ᶠ n in atTop, W n 1 = W n 0 := by
    filter_upwards [hcomp {0} isCompact_singleton, hcomp {1} isCompact_singleton,
      hL, hprop] with n h₀ h₁ hl hpr
    have he : L n 1 = L n 0 + (a n : ℂ) := by simp [L]
    have hh := hpr.2.1 (L n 0) (hl (h₀ (mem_singleton _))) (he ▸ hl (h₁ (mem_singleton _)))
    simpa only [W, he] using congrArg (fun x : ℂ => x / (a n : ℂ)) hh
  have hν : (ν : ℂ) ≠ 0 := by
    intro h
    have hn := ν.property
    simp [h] at hn
  obtain ⟨θ, φ, v, hθ, hφ, hv, hlim⟩ :=
    constant_limit_in_omitting_charts hI.2.1 hc hp hR hν hY hL1 hSep hgraph hW hperiod
  refine ⟨φ, hφ, ?_⟩
  intro ε hε
  let δ := min (1 / 4) (ε / 4)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let K : Set ℂ := (fun t : ℝ => (t : ℂ)) '' Icc 0 1
  have hK : IsCompact K := isCompact_Icc.image Complex.continuous_ofReal
  have hφt := hφ.tendsto_atTop
  filter_upwards [hlim.2 K hK (subset_univ _) δ hδ, hφt.eventually ha, hφt.eventually hP,
    hφt.eventually hprop, hφt.eventually (hcomp K hK), hφt.eventually hL]
    with n hw han hpn hpr hk hl
  let j := φ n
  let b := (a j : ℂ) * (θ j : ℂ)
  let c := b * v
  have hab : (a j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr han.ne'
  have htb : (θ j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hθ j).ne'
  have hbc : ‖c‖ = ‖b‖ := by rw [show c = b * v from rfl, norm_mul, hv, mul_one]
  have hc : 0 < ‖c‖ := by rw [hbc]; exact norm_pos_iff.mpr (mul_ne_zero hab htb)
  have hs (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      u j + ((t * a j : ℝ) : ℂ) ∈ V j ∧ ‖D j (u j + ((t * a j : ℝ) : ℂ)) - c‖ ≤ δ * ‖c‖ := by
    have hx : (t : ℂ) ∈ K := ⟨t, ht, rfl⟩
    have he : L j (t : ℂ) = u j + ((t * a j : ℝ) : ℂ) := by simp [L, mul_comm]
    rw [← he]
    refine ⟨hl (hk hx), ?_⟩
    have hid : D j (L j (t : ℂ)) - c = (W j (t : ℂ) / (θ j : ℂ) - v) * b := by
      dsimp only [W, c, b]
      field_simp
    rw [hid, norm_mul, hbc]
    exact mul_le_mul_of_nonneg_right (by simpa only [dist_eq_norm] using (hw _ hx).le) (norm_nonneg _)
  have hsub : V j ⊆ U j := fun z hz => (hpr.1 hz).1
  have hDj : DifferentiableOn ℂ (D j) (V j) :=
    return_displacement_data hpn (rat_prefix_holomorphic f (p j) hpn.1)
      (rect_open _ _) hsub (fun z hz => (hpr.1 hz).2)
  exact relative_error_from_segment (D := D j) (u := u j) (m := m j)
    han hε hc hDj hpr.2.2.2 hs

end RelativeReturnProof

open RelativeReturnProof

open private mark_bounds a₀_small from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtGoodZoom

set_option maxHeartbeats 1000000 in
theorem relative_opposite_returns : relative_opposite_returns_type := by
  classical
  intro d hd f μ ν I A s b₁ hI hA a r U P R hS
  obtain ⟨C, δ, hC, hδ, hext⟩ := extend_short_opposite_returns
  have ha : ∀ᶠ n in atTop, 0 < a n := hA.mono fun _ hn => hn.1
  have hsmall : Tendsto (fun n => (I n).a₀) atTop (𝓝 0) := by
    apply squeeze_zero' (hI.2.2.1.mono fun _ hn => hn.2.1.le) ?_ hI.2.2.2.1
    exact hI.2.2.1.mono fun _ hn => by linarith [hn.2.1, hn.2.2.1]
  have ha₀ : Tendsto a atTop (𝓝 0) :=
    squeeze_zero' (ha.mono fun _ hn => hn.le) (hA.mono fun _ hn => hn.2.1) hsmall
  obtain ⟨hr₀, _⟩ := sqrt_scale ha ha₀
  have hlim : ∀ᶠ n in atTop, (I n).a₀ ≤ δ :=
    hsmall.eventually (ge_mem_nhds hδ)
  let Outcome (n : ℕ) (q p : ℕ) (m : ℂ) : Prop :=
    IsEarliestSmallReturn f (U n) (P n) (a n) q p ∧
    PropagatedReturn f (U n) (P n) (R n (4 * r n)) (a n) C p m ∧
    ‖m‖ ≤ 2 * oppositeReturnGamma * a n ∧
    (∀ l, 0 < l → l < p → ∀ z : chartReturnDomain f l (U n) (P n),
      z.val ∈ R n (4 * r n) →
      oppositeReturnGamma * a n / 2 < ‖chartReturnDisplacement f l (U n) (P n) z‖) ∧
    Disjoint (P n '' R n (2 * r n)) (DegreeDefsSpec.criticalSet univ f.val)
  have hex : ∀ᶠ n in atTop, ∃ q p m, Outcome n q p m := by
    filter_upwards [hI.2.2.1, hA, hS, hlim] with n hi hj hs hn
    obtain ⟨q, p, hq, _, _, ho, hp, _, ⟨m, hm, hmag⟩, hsep⟩ :=
      hext hd f μ ν (I n) (A n) (s n) (b₁ n) hi hj hn hs.1 hs.2.1 hs.2.2.1 hs.2.2.2
    refine ⟨q, p, m, hp, hm, hmag, hsep, ?_⟩
    simpa only [P, R, r, a, Function.comp_def, RatdefsSpec.ratIterate, iterate_zero, id_eq] using ho 0 hq
  let result (n : ℕ) : ℕ × ℕ × ℂ :=
    if h : ∃ x : ℕ × ℕ × ℂ, Outcome n x.1 x.2.1 x.2.2 then h.choose else (1, 1, 0)
  let q n := (result n).1
  let p n := (result n).2.1
  let m n := (result n).2.2
  have hout : ∀ᶠ n in atTop, Outcome n (q n) (p n) (m n) := by
    filter_upwards [hex] with n hn
    have hh : ∃ x : ℕ × ℕ × ℂ, Outcome n x.1 x.2.1 x.2.2 := by
      obtain ⟨j, k, v, he⟩ := hn
      exact ⟨⟨j, k, v⟩, he⟩
    simpa only [q, p, m, result, dite_eq_left hh] using hh.choose_spec
  have hp (n : ℕ) : 1 ≤ p n := by
    by_cases h : ∃ x : ℕ × ℕ × ℂ, Outcome n x.1 x.2.1 x.2.2
    · simpa only [p, result, dite_eq_left h] using (Nat.succ_le_of_lt h.choose_spec.1.1.1)
    · simp only [p, result, dite_eq_right h, le_refl]
  let D := fun n z => chartInverse (U n) (P n) (ratIterate f (p n) (P n z)) - z
  have hcenters (upper : Bool) : ∃ u : ℕ → ℂ,
      ∀ᶠ n in atTop, IsRelativeHeight (I n) (A n) upper (u n) := by
    let u n := if h : ∃ z, IsRelativeHeight (I n) (A n) upper z then h.choose else 0
    refine ⟨u, ?_⟩
    filter_upwards [goodCentersAtHeights hI hA] with n hn
    have h : ∃ z, IsRelativeHeight (I n) (A n) upper z := (hn upper).2.2
    simpa only [u, dite_eq_left h] using h.choose_spec
  have hsegments {upper : Bool} {u : ℕ → ℂ}
      (hu : ∀ᶠ n in atTop, IsRelativeHeight (I n) (A n) upper (u n)) :
      ∀ᶠ n in atTop, ∀ t ∈ Icc (0 : ℝ) 1, u n + ((t * a n : ℝ) : ℂ) ∈ R n (4 * r n) := by
    filter_upwards [ha, hu, hr₀.eventually (ge_mem_nhds (show (0 : ℝ) < 1 by norm_num))]
      with n han hn hrn t ht
    have hrp : 0 < r n := Real.sqrt_pos.mpr han
    have har : a n ≤ r n := by
      have hsq : r n ^ 2 = a n := Real.sq_sqrt han.le
      nlinarith [mul_le_mul_of_nonneg_left hrn hrp.le]
    have hnorm : ‖u n + ((t * a n : ℝ) : ℂ) - u n‖ ≤ r n := by
      rw [add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg ht.1 han.le)]
      exact (mul_le_of_le_one_left han.le ht.2).trans har
    exact rect_antitone (A n) (by linarith : 4 * r n ≤ 6 * r n - r n)
      (rect_move (center_in_trim hrp hn.2.2) hnorm)
  have hrel (upper : Bool) (u : ℕ → ℂ)
      (hu : ∀ᶠ n in atTop, IsRelativeHeight (I n) (A n) upper (u n))
      (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in atTop, m n ≠ 0 ∧ ∀ t ∈ Icc (0 : ℝ) 1,
        ‖D n (u n + ((t * a n : ℝ) : ℂ)) / m n - 1‖ < ε := by
    by_contra! hbad
    obtain ⟨ψ, hψ, hb⟩ := extraction_of_frequently_atTop hbad
    have hψt := hψ.tendsto_atTop
    have hmean₀ : Tendsto (fun n => ‖m (ψ n)‖ / a (ψ n)) atTop (𝓝 0) := by
      have hupper : Tendsto (fun n => C * r (ψ n) / ε) atTop (𝓝 0) := by
        simpa only [mul_zero, zero_div, Function.comp_def] using
          ((tendsto_const_nhds (x := C)).mul (hr₀.comp hψt)).div_const ε
      apply squeeze_zero' (hψt.eventually (ha.mono fun _ hn => div_nonneg (norm_nonneg _) hn.le))
        ?_ hupper
      filter_upwards [hψt.eventually ha, hψt.eventually hout, hψt.eventually (hsegments hu)]
        with n hn ho hseg
      have hrn : 0 < r (ψ n) := Real.sqrt_pos.2 hn
      have hsq : r (ψ n) ^ 2 = a (ψ n) := Real.sq_sqrt hn.le
      by_cases he : m (ψ n) = 0
      · simpa [he] using (show 0 ≤ C * r (ψ n) / ε by positivity)
      · obtain ⟨t, ht, hbl⟩ := hb n he
        let z := u (ψ n) + ((t * a (ψ n) : ℝ) : ℂ)
        have heq : D (ψ n) z / m (ψ n) - 1 = (D (ψ n) z - m (ψ n)) / m (ψ n) := by
          field_simp
        change ε ≤ ‖D (ψ n) z / m (ψ n) - 1‖ at hbl
        rw [heq, norm_div] at hbl
        have htop := ((le_div_iff₀ (norm_pos_iff.2 he)).1 hbl).trans (ho.2.1.2.2.1 z (hseg t ht))
        have hcalc : C * a (ψ n) ^ 2 / r (ψ n) = a (ψ n) * (C * r (ψ n)) := by
          apply (div_eq_iff hrn.ne').2
          rw [← hsq]
          ring
        rw [hcalc] at htop
        apply (div_le_iff₀ hn).2
        have hh := (le_div_iff₀ hε).2
          (show ‖m (ψ n)‖ * ε ≤ a (ψ n) * (C * r (ψ n)) by linarith)
        exact hh.trans_eq (by ring)
    have hI' : OppositeInitialSequence hd f μ atTop ν (I ∘ ψ) :=
      ⟨inferInstance, hI.2.1, hψt.eventually hI.2.2.1, hI.2.2.2.1.comp hψt,
        hI.2.2.2.2.1.comp hψt, hI.2.2.2.2.2.1.comp hψt, hI.2.2.2.2.2.2.1.comp hψt,
        (fun K hK hsub => hψt.eventually (hI.2.2.2.2.2.2.2.1 K hK hsub)),
        fun K hK hsub => by
          obtain ⟨hi, he, ht⟩ := hI.2.2.2.2.2.2.2.2 K hK hsub
          exact ⟨hi, hψt.eventually he, ht.comp hψt⟩⟩
    have hug : ∀ᶠ n in atTop, disk (u n) (7 * r n) ⊆ R n 0 ∧
        (A n).change (u n) ∈ RtRectangleDefSpec.trimmedRectangle 5 5 0 \ (I n).exceptional :=
      hu.mono fun _ hn => ⟨hn.2.2, hn.2.1⟩
    obtain ⟨φ, hφ, hφok⟩ :=
      zoom_return_relative (u := u ∘ ψ) (p := p ∘ ψ) (m := m ∘ ψ) hI' (hψt.eventually hA) (fun n => hp (ψ n))
        (hψt.eventually (hout.mono fun _ hn => hn.2.1))
        (hψt.eventually (hout.mono fun _ hn => hn.2.2.2.1))
        (hψt.eventually (hout.mono fun _ hn => hn.2.2.2.2))
        (hψt.eventually hug) hmean₀
    obtain ⟨n, hn⟩ := (hφok ε hε).exists
    obtain ⟨t, ht, hbad⟩ := hb (φ n) hn.1
    exact (not_lt_of_ge hbad) (hn.2 t ht)
  refine ⟨q, p, m, C, 4, 2 * Real.pi, hC, by norm_num, by positivity,
    hout.mono (fun _ hn => ⟨hn.1, hn.2.1, hn.2.2.1, hn.2.2.2.1⟩),
    hcenters, fun upper u hu ε hε => (hrel upper u hu ε hε).mono fun _ hn => hn.2, ?_⟩
  obtain ⟨u, hu⟩ := hcenters false
  obtain ⟨v, hv⟩ := hcenters true
  filter_upwards [ha, hu, hv, hsegments hu, hsegments hv, hout, hI.2.2.1, hA,
    a₀_small hI, hrel false u hu 1 one_pos, hrel true v hv 1 one_pos,
    hr₀.eventually (ge_mem_nhds (show (0 : ℝ) < 1 by norm_num))]
    with n han hun hvn hsu hsv ho hi hAn hsmall hru hrv hrn
  have hP := opposite_chart_univalent (I n) (A n) hi.1 hAn.2.2.2.2.2.2.2.1
  have hhol := return_displacement_data hP (rat_prefix_holomorphic f (p n) hP.1)
    (rect_open _ _) (fun _ hz => (ho.2.1.1 hz).1) (fun z hz => (ho.2.1.1 hz).2)
  obtain ⟨_, _, hmin, hmax⟩ := mark_bounds hi hAn hsmall
  have hheight := height_geometry han (by linarith [(abs_lt.mp hmin).2, (abs_lt.mp hmax).1]) hun hvn
  have herror (w : ℂ) (hw : ‖D n w / m n - 1‖ < 1) : ‖D n w - m n‖ ≤ ‖m n‖ := by
    have h : D n w - m n = (D n w / m n - 1) * m n := by field_simp [hru.1]
    rw [h, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hw.le)
  exact ⟨hru.1, strip_estimate han hrn hhol ho.2.1.2.1 ho.2.1.2.2.2
    (fun t ht => ⟨hsu t ht, herror _ (hru.2 t ht)⟩)
    (fun t ht => ⟨hsv t ht, herror _ (hrv.2 t ht)⟩) hheight.1 hheight.2⟩

end YeChenII

import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.AreaExterior
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.GreenFormula
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch05.UnivalentHolomorphicInverse
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Fourier.AddCircle
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.InnerRotation
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Batteries.Tactic.OpenPrivate

noncomputable section

open Set Filter MeasureTheory Complex Real
open scoped Topology ComplexConjugate InnerProductSpace ContDiff

namespace YeChenII

private def exteriorWeights (b : ℕ → ℂ) (r : ℝ) (n : ℕ) : ℝ :=
  ((n : ℝ) + 1) * ‖b n‖ ^ 2 * r⁻¹ ^ (2 * (n + 1))

/-- Take the boundary limit on each finite sum before summing all coefficients. -/
private theorem areaExterior_of_radial_bounds (b : ℕ → ℂ)
    (h : ∀ r : ℝ, 1 < r → ∀ N : ℕ,
      (∑ n ∈ Finset.range N, exteriorWeights b r n) ≤ r ^ 2) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) * ‖b n‖ ^ 2) ∧
      (∑' n : ℕ, ((n : ℝ) + 1) * ‖b n‖ ^ 2) ≤ 1 := by
  have hn (n : ℕ) : 0 ≤ ((n : ℝ) + 1) * ‖b n‖ ^ 2 := by positivity
  have hs (N : ℕ) : (∑ n ∈ Finset.range N, ((n : ℝ) + 1) * ‖b n‖ ^ 2) ≤ 1 := by
    have hc : ContinuousAt (fun r : ℝ => ∑ n ∈ Finset.range N, exteriorWeights b r n) 1 := by
      generalize Finset.range N = S
      induction S using Finset.induction_on with
      | empty => simpa using (continuousAt_const : ContinuousAt (fun _ : ℝ => (0 : ℝ)) 1)
      | insert n S hn ih =>
        simp only [Finset.sum_insert hn]
        exact ContinuousAt.add
          (continuousAt_const.mul ((continuousAt_id.inv₀ one_ne_zero).pow _)) ih
    have h₁ := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (1 : ℝ)))
    have h₂ : Tendsto (fun r : ℝ => r ^ 2) (𝓝[>] 1) (𝓝 (1 ^ 2)) :=
      ((continuousAt_id (x := (1 : ℝ))).pow 2).tendsto.mono_left nhdsWithin_le_nhds
    simpa [exteriorWeights] using
      le_of_tendsto_of_tendsto h₁ h₂ (eventually_nhdsWithin_of_forall fun r hr => h r hr N)
  exact ⟨summable_of_sum_range_le hn hs, Real.tsum_le_of_sum_range_le hn hs⟩

open Metric
open scoped ENNReal NNReal
open private taylorCoeff taylorSeries polarDiskIntegral weightedTaylorSum_energy
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.InnerRotation

private theorem diskMass {s : ℝ} (hs : 0 < s) (a : ℝ) :
    (∫ _ in ball (0 : ℂ) s, a) = π * s ^ 2 * a := by
  rw [setIntegral_const, smul_eq_mul, Measure.real, Complex.volume_ball,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hs.le,
    ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi,
    ENNReal.toReal_ofReal Real.pi_nonneg, mul_comm (s ^ 2)]

private theorem annular_image_cost {J : ℂ → ℂ}
    (hJ : DiskSpec.UnivalentOn (ball (0 : ℂ) 1 \ {0}) J)
    {d s : ℝ} (hd : 0 < d) (hds : d < s) (hs : s < 1) :
    (∫ z in ball (0 : ℂ) s \ ball 0 d,
        ((1 - d ^ 2 * ‖J z‖ ^ 2) * ‖deriv J z‖ ^ 2 -
         (1 - d ^ 2 * ‖z⁻¹‖ ^ 2) * ‖deriv (fun x : ℂ => x⁻¹) z‖ ^ 2)) ≤
      π * (s⁻¹) ^ 2 := by
  let A := ball (0 : ℂ) s \ ball 0 d
  let K := closedBall (0 : ℂ) s \ ball 0 d
  let U := ball (0 : ℂ) 1 \ {0}
  let L : ℂ → ℂ := fun z => z⁻¹
  let W : ℂ → ℝ := fun w => 1 - d ^ 2 * ‖w‖ ^ 2
  have hW : Continuous W := by unfold W; fun_prop
  have hA : MeasurableSet A := measurableSet_ball.diff measurableSet_ball
  have hK : IsCompact K := (isCompact_closedBall _ _).diff isOpen_ball
  have hAK : A ⊆ K := fun z h => ⟨ball_subset_closedBall h.1, h.2⟩
  have hKU : K ⊆ U := by
    intro z hz
    refine ⟨closedBall_subset_ball hs hz.1, ?_⟩
    intro h
    have hz0 : z = 0 := h
    subst z
    exact hz.2 (mem_ball_self hd)
  have hL : DiskSpec.UnivalentOn U L :=
    ⟨⟨hJ.1.1, fun z h => (hasDerivAt_inv (show z ≠ 0 from h.2)).differentiableAt⟩,
      inv_injective.injOn⟩
  have hchg (F : ℂ → ℂ) (hF : DiskSpec.UnivalentOn U F) :
      Integrable ((F '' A).indicator W) ∧
      IntegrableOn (fun z => W (F z) * ‖deriv F z‖ ^ 2) A ∧
      (∫ w, (F '' A).indicator W w) = ∫ z in A, W (F z) * ‖deriv F z‖ ^ 2 := by
    have hc : ContinuousOn F K := fun z hz =>
      (hF.1.2 z (hKU hz)).continuousAt.continuousWithinAt
    have hm := hA.image_of_continuousOn_injOn (hc.mono hAK) (hF.2.mono (hAK.trans hKU))
    have hi : IntegrableOn W (F '' A) :=
      (hW.continuousOn.integrableOn_compact (hK.image_of_continuousOn hc)).mono_set
        (image_mono hAK)
    refine ⟨hi.integrable_indicator hm, ?_⟩
    rw [integral_indicator hm]
    exact D12Complex.ConformalArea.integral_real_changeOfVariables U A F
      hF.1 hF.2 hA.nullMeasurableSet (hAK.trans hKU) W hi
  obtain ⟨hi, hi', ei⟩ := hchg J hJ
  obtain ⟨hj, hj', ej⟩ := hchg L hL
  let D := closedBall (0 : ℂ) s⁻¹
  have hs0 := hd.trans hds
  have hD : IntegrableOn (fun _ : ℂ => (1 : ℝ)) D :=
    integrableOn_const measure_closedBall_lt_top.ne
  change (∫ z in A, (W (J z) * ‖deriv J z‖ ^ 2 - W (L z) * ‖deriv L z‖ ^ 2)) ≤ _
  rw [integral_sub hi' hj', ← ei, ← ej, sub_le_iff_le_add]
  have eD : (∫ w, D.indicator (fun _ => (1 : ℝ)) w) = π * (s⁻¹) ^ 2 := by
    rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real, Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (inv_pos.mpr hs0).le, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi,
      ENNReal.toReal_ofReal Real.pi_nonneg,
      mul_comm]
  rw [← eD, ← integral_add (hD.integrable_indicator measurableSet_closedBall) hj]
  apply integral_mono hi ((hD.integrable_indicator measurableSet_closedBall).add hj)
  intro w
  have hnon : 0 ≤ (L '' A).indicator W w := by
    by_cases hw : w ∈ L '' A
    · rw [indicator_of_mem hw]
      obtain ⟨z, hz, rfl⟩ := hw
      have hz' : d ≤ ‖z‖ := le_of_not_gt fun h => hz.2 (by simpa [mem_ball] using h)
      have he : d * ‖z⁻¹‖ ≤ 1 := by
        rw [norm_inv, ← div_eq_mul_inv, div_le_iff₀ (hd.trans_le hz'), one_mul]
        exact hz'
      change 0 ≤ 1 - d ^ 2 * ‖z⁻¹‖ ^ 2
      rw [← mul_pow]
      nlinarith [show 0 ≤ d * ‖z⁻¹‖ by positivity]
    · simp only [indicator_of_notMem hw, le_refl]
  rw [Pi.add_apply]
  by_cases hw : w ∈ J '' A
  · rw [indicator_of_mem hw]
    by_cases hwD : w ∈ D
    · rw [indicator_of_mem hwD]
      exact (sub_le_self _ (by positivity : 0 ≤ d ^ 2 * ‖w‖ ^ 2)).trans
        (le_add_of_nonneg_right hnon)
    rw [indicator_of_notMem hwD, zero_add]
    by_cases hwpos : 0 < W w
    · have hw' : s⁻¹ < ‖w‖ := lt_of_not_ge fun h => hwD (by simpa [D, mem_closedBall] using h)
      have hp := (inv_pos.mpr hs0).trans hw'
      have hh : d * ‖w‖ ≤ 1 := by unfold W at hwpos; nlinarith [sq_nonneg (d * ‖w‖ - 1)]
      have hwA : w⁻¹ ∈ A := by
        simp only [A, Set.mem_sdiff, mem_ball, dist_zero_right, norm_inv, not_lt]
        refine ⟨(inv_lt_comm₀ hp hs0).mpr hw', ?_⟩
        rwa [← one_div, le_div_iff₀ hp]
      simp only [indicator_of_mem (show w ∈ L '' A from ⟨_, hwA, inv_inv w⟩), le_refl]
    exact (le_of_not_gt hwpos).trans hnon
  rw [indicator_of_notMem hw]
  exact add_nonneg (by by_cases hwD : w ∈ D <;> simp [hwD]) hnon

private theorem pole_energy {u : ℂ → ℂ} (hu : DifferentiableOn ℂ u (ball 0 1))
    {d s : ℝ} (hd : 0 < d) (hds : d < s) (hs : s < 1) {k : ℕ} (hk : 0 < k) :
    IntegrableOn (fun z => ‖u z - (z ^ k)⁻¹‖ ^ 2 - ‖(z ^ k)⁻¹‖ ^ 2)
      (ball (0 : ℂ) s \ ball 0 d) ∧
    (∫ z in ball (0 : ℂ) s \ ball 0 d, (‖u z - (z ^ k)⁻¹‖ ^ 2 - ‖(z ^ k)⁻¹‖ ^ 2)) =
      ∫ z in ball (0 : ℂ) s \ ball 0 d, ‖u z‖ ^ 2 := by
  let A := ball (0 : ℂ) s \ ball 0 d
  let h : ℂ → ℂ := fun z => z ^ k * u z
  let a (r : ℝ) := (-2 : ℝ) / (max d r ^ k) ^ 2
  let m (z : ℂ) := a ‖z‖ * (h z).re
  have hh : DifferentiableOn ℂ h (ball 0 1) := (differentiableOn_id.pow _).mul hu
  have ha : Continuous a :=
    continuous_const.div (((continuous_const.max continuous_id).pow _).pow _)
      (fun r => by have := hd.trans_le (le_max_left d r); positivity)
  have hm : ContinuousOn m (closedBall 0 s) :=
    (ha.comp continuous_norm).continuousOn.mul
      (Complex.continuous_re.comp_continuousOn
        (hh.continuousOn.mono (closedBall_subset_ball hs)))
  have hzero (R : ℝ) (hr : 0 < R) (hr' : R ≤ s) :
      (∫ z in ball (0 : ℂ) R, m z) = 0 := by
    rw [polarDiskIntegral hr (hm.mono (closedBall_subset_closedBall hr'))]
    refine Eq.trans (intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) ?_) (by simp)
    intro r hri
    rw [Set.uIcc_of_le hr.le] at hri
    have hb : closedBall (0 : ℂ) |r| ⊆ ball 0 1 :=
      closedBall_subset_ball (by rw [abs_of_nonneg hri.1]; exact (hri.2.trans hr').trans_lt hs)
    have hv : InnerProductSpace.HarmonicOnNhd (fun z => (h z).re) (closedBall 0 |r|) :=
      fun z hz => (hh.analyticAt (isOpen_ball.mem_nhds (hb hz))).harmonicAt_re
    have hm' : Real.circleAverage m 0 r = a r • Real.circleAverage (fun z => (h z).re) 0 r := by
      rw [← Real.circleAverage_fun_smul]
      apply Real.circleAverage_congr_sphere
      intro z hz
      rw [mem_sphere, dist_zero_right, abs_of_nonneg hri.1] at hz
      simp only [m, hz, smul_eq_mul]
    dsimp only
    rw [hm', hv.circleAverage_eq]
    simp [h, zero_pow hk.ne']
  have hA : MeasurableSet A := measurableSet_ball.diff measurableSet_ball
  have hi : IntegrableOn m (ball 0 s) :=
    (hm.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hi' : IntegrableOn m A := hi.mono_set sdiff_subset
  have hu' : IntegrableOn (fun z => ‖u z‖ ^ 2) A :=
    (((hu.continuousOn.norm.pow 2).mono (closedBall_subset_ball hs)).integrableOn_compact
      (isCompact_closedBall _ _)).mono_set (sdiff_subset.trans ball_subset_closedBall)
  have he : EqOn (fun z => ‖u z - (z ^ k)⁻¹‖ ^ 2 - ‖(z ^ k)⁻¹‖ ^ 2)
      (fun z => ‖u z‖ ^ 2 + m z) A := by
    intro z hz
    have hz' : d ≤ ‖z‖ := le_of_not_gt fun h => hz.2 (by simpa [mem_ball] using h)
    dsimp only [m, a, h]
    rw [max_eq_right hz', ← norm_pow z k]
    set x := z ^ k
    have hx : x ≠ 0 := pow_ne_zero _ (norm_pos_iff.mp (hd.trans_le hz'))
    have hn := norm_pos_iff.mpr hx
    have he (w : ℂ) : ‖w - 1‖ ^ 2 = ‖w‖ ^ 2 + 1 - 2 * w.re := by
      simp [Complex.sq_norm, Complex.normSq_apply]
      ring
    have hw : ‖u z - x⁻¹‖ ^ 2 * ‖x‖ ^ 2 = ‖x * u z - 1‖ ^ 2 := by
      rw [← mul_pow, ← norm_mul, sub_mul, inv_mul_cancel₀ hx, mul_comm (u z)]
    rw [he, norm_mul, mul_pow] at hw
    rw [norm_inv]
    have balance {P N U V : ℝ} (hp : 0 < N) (e : P * N ^ 2 = N ^ 2 * U + 1 - 2 * V) :
        P - N⁻¹ ^ 2 = U + -2 / N ^ 2 * V := by
      field_simp
      nlinarith
    exact balance hn hw
  refine ⟨(hu'.add hi').congr_fun he.symm hA, ?_⟩
  rw [setIntegral_congr_fun hA he, integral_add hu' hi', setIntegral_sdiff measurableSet_ball hi
    (ball_subset_ball hds.le), hzero s (hd.trans hds) le_rfl, hzero d hd hds.le, sub_zero,
    add_zero]

private theorem regular_energy {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (hf0 : f 0 = 0)
    (hJ : DiskSpec.UnivalentOn (ball (0 : ℂ) 1 \ {0}) (fun z => z⁻¹ + f z))
    {s : ℝ} (hs0 : 0 < s) (hs : s < 1) :
    (∫ z in ball (0 : ℂ) s, ‖deriv f z‖ ^ 2) ≤ π * (s⁻¹) ^ 2 := by
  let q := dslope f 0
  have hq : DifferentiableOn ℂ q (ball 0 1) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).mpr hf
  have hqf : (fun z => z * q z) = f := funext fun z => by
    simpa [q, hf0, smul_eq_mul] using sub_smul_dslope f 0 z
  let v (z : ℂ) := deriv q z + f z * deriv f z
  have hu := hf.deriv isOpen_ball
  have hv : DifferentiableOn ℂ v (ball 0 1) := (hq.deriv isOpen_ball).add (hf.mul hu)
  have hc := hu.continuousOn.mono (closedBall_subset_ball hs)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) s).exists_bound_of_continuousOn hc
  have hi : IntegrableOn (fun z => ‖deriv f z‖ ^ 2) (ball 0 s) :=
    ((hc.norm.pow 2).integrableOn_compact (isCompact_closedBall _ _)).mono_set
      ball_subset_closedBall
  have hj : IntegrableOn (fun z => ‖v z‖ ^ 2) (ball 0 s) :=
    (((hv.continuousOn.norm.pow 2).mono (closedBall_subset_ball hs)).integrableOn_compact
      (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  let V := ∫ z in ball (0 : ℂ) s, ‖v z‖ ^ 2
  have ht : Tendsto (fun d : ℝ => π * (s⁻¹) ^ 2 + d ^ 2 * (V + π * M ^ 2))
      (𝓝[>] 0) (𝓝 (π * (s⁻¹) ^ 2)) := by
    have hc' : Continuous (fun d : ℝ => π * (s⁻¹) ^ 2 + d ^ 2 * (V + π * M ^ 2)) := by
      fun_prop
    simpa using ((hc'.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))
  apply le_of_tendsto_of_tendsto tendsto_const_nhds ht
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hs0)]
    with d hd hds
  change 0 < d at hd
  change d < s at hds
  let A := ball (0 : ℂ) s \ ball 0 d
  let J (z : ℂ) := z⁻¹ + f z
  let P (k : ℕ) (u : ℂ → ℂ) (z : ℂ) := ‖u z - (z ^ k)⁻¹‖ ^ 2 - ‖(z ^ k)⁻¹‖ ^ 2
  have he : EqOn (fun z => (1 - d ^ 2 * ‖J z‖ ^ 2) * ‖deriv J z‖ ^ 2 -
        (1 - d ^ 2 * ‖z⁻¹‖ ^ 2) * ‖deriv (fun x : ℂ => x⁻¹) z‖ ^ 2)
      (fun z => P 2 (deriv f) z - d ^ 2 * P 3 v z) A := by
    intro z hz
    have hz0 : z ≠ 0 := by
      rintro rfl
      exact hz.2 (mem_ball_self hd)
    have hz1 := isOpen_ball.mem_nhds (ball_subset_ball hs.le hz.1)
    have hdj : deriv J z = deriv f z - (z ^ 2)⁻¹ := by
      rw [show deriv J z = _ from ((hasDerivAt_inv hz0).add
        (hf.differentiableAt hz1).hasDerivAt).deriv]
      ring
    have hdf := ((hasDerivAt_id z).mul (hq.differentiableAt hz1).hasDerivAt).deriv
    change deriv (fun x => x * q x) z = 1 * q z + z * deriv q z at hdf
    rw [hqf] at hdf
    have hfz : f z = z * q z := (congrFun hqf z).symm
    have hm : J z * deriv J z = v z - (z ^ 3)⁻¹ := by
      rw [hdj]
      dsimp only [J, v]
      rw [hdf, hfz]
      field_simp
      ring
    have hm' := congrArg (fun w : ℂ => ‖w‖ ^ 2) hm
    rw [norm_mul, mul_pow, hdj] at hm'
    dsimp only [P]
    rw [(hasDerivAt_inv hz0).deriv, norm_neg, hdj, ← hm']
    simp only [norm_inv, norm_pow, ← inv_pow]
    ring
  have hcost := annular_image_cost hJ hd hds hs
  obtain ⟨h2, e2⟩ := pole_energy hu hd hds hs (k := 2) (by decide)
  obtain ⟨h3, e3⟩ := pole_energy hv hd hds hs (k := 3) (by decide)
  rw [setIntegral_congr_fun (measurableSet_ball.diff measurableSet_ball) he] at hcost
  unfold P at hcost
  rw [integral_sub h2 (Integrable.const_mul h3 (d ^ 2)), integral_const_mul, e2, e3,
    setIntegral_sdiff measurableSet_ball hi (ball_subset_ball hds.le)] at hcost
  have small : (∫ z in ball (0 : ℂ) d, ‖deriv f z‖ ^ 2) ≤ π * d ^ 2 * M ^ 2 := by
    rw [← diskMass hd]
    apply setIntegral_mono_on (hi.mono_set (ball_subset_ball hds.le))
      (integrableOn_const measure_ball_lt_top.ne) measurableSet_ball
    intro z hz
    exact pow_le_pow_left₀ (norm_nonneg _)
      (hM z (ball_subset_closedBall (ball_subset_ball hds.le hz))) _
  have tail : (∫ z in A, ‖v z‖ ^ 2) ≤ V :=
    setIntegral_mono_set hj (ae_of_all _ fun _ => sq_nonneg _)
      (ae_of_all _ fun _ hz => hz.1)
  linarith [mul_le_mul_of_nonneg_left tail (sq_nonneg d)]

private theorem regular_part {G : ℂ → ℂ} {b₀ : ℂ} {b : ℕ → ℂ}
    (hg : DiskSpec.UnivalentOn {w : ℂ | 1 < ‖w‖} G)
    (h : ∀ w : ℂ, 1 < ‖w‖ →
      HasSum (fun n : ℕ => b n * w⁻¹ ^ (n + 1)) (G w - w - b₀)) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) ∧ f 0 = 0 ∧
      DiskSpec.UnivalentOn (ball (0 : ℂ) 1 \ {0}) (fun z => z⁻¹ + f z) ∧
      ∀ n, taylorCoeff f (n + 1) = b n := by
  let c : ℕ → ℂ
    | 0 => 0
    | n + 1 => b n
  have hc (n : ℕ) : c (n + 1) = b n := rfl
  have h0 : c 0 = 0 := rfl
  have hι (z : ℂ) (hz : ‖z‖ < 1) (hne : z ≠ 0) : 1 < ‖z⁻¹‖ := by
    rw [norm_inv]
    exact (one_lt_inv₀ (norm_pos_iff.mpr hne)).mpr hz
  let f (z : ℂ) := if z = 0 then 0 else G z⁻¹ - z⁻¹ - b₀
  have hs (z : ℂ) (hz : ‖z‖ < 1) : HasSum (fun n => c n * z ^ n) (f z) := by
    unfold f
    apply (hasSum_nat_add_iff' 1).mp
    simp only [Finset.sum_range_one, hc, h0, zero_mul, sub_zero]
    by_cases hne : z = 0
    · subst z
      simp
    · simpa only [inv_inv, ite_eq_right hne] using h z⁻¹ (hι z hz hne)
  have hp (R : ℝ≥0) (hR : 0 < R) (h1 : (R : ℝ) < 1) :
      HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ c) 0 R := by
    refine ⟨?_, by exact_mod_cast hR, ?_⟩
    · have he : ‖((R : ℝ) : ℂ)‖ = (R : ℝ) := Complex.norm_of_nonneg R.2
      have ht := (hs ((R : ℝ) : ℂ) (by rwa [he])).summable.tendsto_atTop_zero.norm
      apply (FormalMultilinearSeries.ofScalars ℂ c).le_radius_of_tendsto (l := 0)
      simpa only [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow, he,
        norm_zero] using ht
    · intro z hz
      rw [Metric.eball_coe, mem_ball, dist_zero_right] at hz
      simpa only [zero_add, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
        using hs z (hz.trans h1)
  have hf : DifferentiableOn ℂ f (ball 0 1) := by
    intro z hz
    rw [mem_ball, dist_zero_right] at hz
    obtain ⟨r, hr, hr1⟩ := exists_between hz
    let R : ℝ≥0 := ⟨r, (norm_nonneg z).trans hr.le⟩
    have hR : 0 < R := (show (0 : ℝ) < r from (norm_nonneg z).trans_lt hr)
    have he : z ∈ Metric.eball (0 : ℂ) (R : ℝ≥0∞) := by
      rw [Metric.eball_coe, mem_ball, dist_zero_right]
      exact hr
    exact ((hp R hR hr1).analyticAt_of_mem he).differentiableAt.differentiableWithinAt
  refine ⟨f, hf, by simp [f], ?_, ?_⟩
  · have hj (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1 \ {0}) : z⁻¹ + f z = G z⁻¹ - b₀ := by
      unfold f
      rw [ite_eq_right (show z ≠ 0 from hz.2)]
      ring
    refine ⟨⟨isOpen_ball.sdiff isClosed_singleton, fun z hz =>
      (hasDerivAt_inv (show z ≠ 0 from hz.2)).differentiableAt.add
        (hf.differentiableAt (isOpen_ball.mem_nhds hz.1))⟩, ?_⟩
    intro z hz w hw heq
    change z⁻¹ + f z = w⁻¹ + f w at heq
    rw [hj z hz, hj w hw, sub_left_inj] at heq
    exact inv_injective (hg.2 (hι z (by simpa [mem_ball] using hz.1) hz.2)
      (hι w (by simpa [mem_ball] using hw.1) hw.2) heq)
  · intro n
    let R : ℝ≥0 := ⟨1 / 2, by norm_num⟩
    have hR : 0 < R := by change (0 : ℝ) < 1 / 2; norm_num
    have h1 : (R : ℝ) < 1 := by change (1 : ℝ) / 2 < 1; norm_num
    have hco := (taylorSeries hf hR h1).hasFPowerSeriesAt.eq_formalMultilinearSeries
      (hp R hR h1).hasFPowerSeriesAt
    simpa only [FormalMultilinearSeries.coeff_ofScalars, hc] using
      congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p.coeff (n + 1)) hco

theorem areaExterior : AreaExteriorSpec.areaExterior_type := by
  intro G b₀ b hg h
  obtain ⟨f, hf, hf0, hJ, hc⟩ := regular_part hg h
  apply areaExterior_of_radial_bounds b
  intro r hr N
  have h0 := zero_lt_one.trans hr
  have hs := inv_pos.mpr h0
  have hs1 := inv_lt_one_of_one_lt₀ hr
  have he := regular_energy hf hf0 hJ hs hs1
  have hw := weightedTaylorSum_energy hf r⁻¹ hs hs1 (Finset.range N) he
  simpa only [exteriorWeights, hc, inv_inv] using hw


end YeChenII

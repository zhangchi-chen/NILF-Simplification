import Mathlib.Analysis.Complex.Periodic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/- Independent research lemma. This does not import the NILF project.
   Rotate the right half-plane by writing V = 1/2 - i z. The function P below
   is the pre-Schwarzian in that coordinate; its period is real. -/

open Filter Metric Set Function.Periodic
open scoped Real Topology

namespace SinglePeriod

theorem decay {P : ℂ → ℂ} {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1)
    (hp : Function.Periodic P (t : ℂ))
    (hd : ∀ z : ℂ, 0 < z.im → DifferentiableAt ℂ P z)
    (hb : ∀ z : ℂ, 0 < z.im → ‖P z‖ ≤ 4 / (z.im + 1/2))
    (w : ℂ) (hw : 1/2 ≤ w.im) :
    ‖P w‖ ≤ 8 * Real.exp (-Real.pi) := by
  have hu : Tendsto Complex.im (comap Complex.im atTop) atTop := tendsto_comap
  have hu' := hu.eventually (eventually_gt_atTop 0)
  have hzero : Filter.ZeroAtFilter (comap Complex.im atTop) P := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (hu'.mono fun z hz => hb z hz)
      (tendsto_const_nhds.div_atTop (hu.atTop_add tendsto_const_nhds))
  let g := cuspFunction t P
  have hg : g 0 = 0 := cuspFunction_zero_of_zero_at_inf ht hzero
  have hg0 : DifferentiableAt ℂ g 0 :=
    differentiableAt_cuspFunction_zero ht hp (hu'.mono fun z hz => hd z hz) hzero.boundedAtFilter
  have hdisc : ∀ q ∈ ball (0 : ℂ) 1, DifferentiableAt ℂ g q ∧ ‖g q‖ ≤ 8 := by
    intro q hq
    by_cases he : q = 0
    · subst q
      exact ⟨hg0, by rw [hg]; norm_num⟩
    let z := invQParam t q
    have hz : qParam t z = q := qParam_right_inv ht.ne' he
    have hz' : 0 < z.im := by
      apply (norm_qParam_lt_iff ht 0 z).mp
      simpa [hz] using mem_ball_zero_iff.mp hq
    rw [← hz]
    refine ⟨differentiableAt_cuspFunction ht.ne' hp (hd z hz'), ?_⟩
    rw [show g (qParam t z) = P z from eq_cuspFunction ht.ne' hp z]
    exact (hb z hz').trans ((div_le_iff₀ (by linarith)).mpr (by linarith))
  have hgd : DifferentiableOn ℂ g (ball (0 : ℂ) 1) :=
    fun q hq => (hdisc q hq).1.differentiableWithinAt
  have hgm : MapsTo g (ball 0 1) (closedBall (g 0) 8) := by
    rw [hg]
    exact fun q hq => mem_closedBall_zero_iff.mpr (hdisc q hq).2
  have he := Complex.dist_le_div_mul_dist_of_mapsTo_ball hgd hgm
    (mem_ball_zero_iff.mpr (norm_qParam_lt_one ht (show 0 < w.im by linarith)))
  rw [show g (qParam t w) = P w from eq_cuspFunction ht.ne' hp w, hg, dist_zero_right,
    dist_zero_right, div_one, norm_qParam] at he
  refine he.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
  apply (div_le_iff₀ ht).mpr
  nlinarith [mul_le_mul_of_nonneg_left (show t ≤ 2 * w.im by linarith) Real.pi_pos.le]

private theorem exp_bound : Real.exp (-Real.pi) ≤ 1/21 := by
  rw [Real.exp_neg, one_div, inv_le_inv₀ (Real.exp_pos _) (by norm_num)]
  have h : (2.71 : ℝ)^3 ≤ Real.exp 3 := by
    have h1 : (2.71 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    convert pow_le_pow_left₀ (by norm_num) h1 3 using 1
    rw [← Real.exp_nat_mul]
    norm_num
  have h2 : (1.1 : ℝ) ≤ Real.exp (1/10) := by linarith [Real.add_one_le_exp (1/10)]
  have h3 := mul_le_mul h h2 (by norm_num) (Real.exp_pos _).le
  rw [← Real.exp_add] at h3
  exact le_trans (by norm_num : (21 : ℝ) ≤ 2.71^3 * 1.1)
    (h3.trans (Real.exp_le_exp.mpr (by linarith [Real.pi_gt_d2])))

/-- Given the real logarithmic derivative along the segment, a single period
suffices for a gain exceeding 0.2 percent. -/
theorem gain {P : ℂ → ℂ} {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1)
    (hp : Function.Periodic P (t : ℂ))
    (hd : ∀ z : ℂ, 0 < z.im → DifferentiableAt ℂ P z)
    (hb : ∀ z : ℂ, 0 < z.im → ‖P z‖ ≤ 4 / (z.im + 1/2))
    (L : ℝ → ℝ)
    (hL : ∀ x ∈ Icc (1 : ℝ) 1.01,
      HasDerivAt L (P (((x - 1/2 : ℝ) : ℂ) * Complex.I)).re x) :
    1.002 < 1.01 * Real.exp (2 * (L 1.01 - L 1)) := by
  obtain ⟨x, hx, h⟩ := exists_hasDerivAt_eq_slope L
    (fun u => (P (((u - 1/2 : ℝ) : ℂ) * Complex.I)).re)
    (by norm_num : (1 : ℝ) < 1.01)
    (fun y hy => (hL y hy).continuousAt.continuousWithinAt)
    (fun y hy => hL y (Ioo_subset_Icc_self hy))
  let z := ((x - 1/2 : ℝ) : ℂ) * Complex.I
  have hz : 1/2 ≤ z.im := by simp [z]; linarith [hx.1]
  have hn := (decay ht ht' hp hd hb z hz).trans
    (mul_le_mul_of_nonneg_left exp_bound (by norm_num))
  change (P z).re = _ at h
  have h' := (eq_div_iff (by norm_num : (1.01 : ℝ) - 1 ≠ 0)).mp h
  linarith [neg_le_abs (P z).re, Complex.abs_re_le_norm (P z),
    Real.add_one_le_exp (2 * (L 1.01 - L 1))]

end SinglePeriod

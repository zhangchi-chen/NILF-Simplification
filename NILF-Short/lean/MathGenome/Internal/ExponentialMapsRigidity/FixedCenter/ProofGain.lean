import MathGenome.Internal.ExponentialMapsRigidity.FixedCenter.SinglePeriod
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Koebe
import Mathlib.Analysis.Complex.OpenMapping
import Batteries.Tactic.OpenPrivate

/- A local analytic step for the proposed short stretch, tested outside the candidate. -/
open Set Filter Metric
open scoped Topology
namespace SinglePeriod

open D12Complex
open Specs.YeChenExp.Base (UnivalentOn)
open private normalized_affine deriv_holomorphic univalent_deriv_ne real_deriv_log_norm from
  MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Koebe

abbrev H := {z : ℂ | 0 < z.re}

private theorem disk_at {F : ℂ → ℂ} (hF : UnivalentOn H F) {z : ℂ} (_hz : 0 < z.re) :
    UnivalentOn (ball z z.re) F := by
  have hs : ball z z.re ⊆ H := by
    intro w hw
    rw [mem_ball, dist_eq_norm] at hw
    have h := (Complex.abs_re_le_norm (w - z)).trans_lt hw
    rw [Complex.sub_re] at h
    exact show 0 < w.re by linarith [(abs_lt.mp h).1]
  exact ⟨⟨isOpen_ball, fun w hw => hF.1.2 w (hs hw)⟩, hF.2.mono hs⟩

private theorem ps_bound {F : ℂ → ℂ} (hF : UnivalentOn H F) {z : ℂ} (hz : 0 < z.re) :
    ‖deriv (deriv F) z / deriv F z‖ ≤ 4 / z.re := by
  obtain ⟨hf, hdf⟩ := normalized_affine hz (disk_at hF hz)
  let T := fun w : ℂ => z + (z.re : ℂ) * w
  let f := fun w => (F (T w) - F z) / ((z.re : ℂ) * deriv F z)
  have h2 := YeChenExp.second_coefficient_bound f hf.1 hf.2.1 hf.2.2
  have hT : HasDerivAt T (z.re : ℂ) 0 := by
    simpa [T] using (((hasDerivAt_id (0 : ℂ)).const_mul (z.re : ℂ)).const_add z)
  have hd := (((deriv_holomorphic hF.1).2 (T 0) (by simpa [T, H] using hz)).hasDerivAt.comp 0 hT).div_const (deriv F z)
  have he : deriv f =ᶠ[𝓝 0] (fun w => deriv F (T w) / deriv F z) := by
    filter_upwards [ball_mem_nhds (0 : ℂ) zero_lt_one] with w hw
    exact hdf w hw
  have hdd := (hd.congr_of_eventuallyEq he).deriv
  rw [show T 0 = z by simp [T], mul_div_right_comm] at hdd
  rw [hdd, norm_div, norm_mul, Complex.norm_of_nonneg hz.le, Complex.norm_ofNat] at h2
  exact (le_div_iff₀ hz).mpr (by linarith)

/-- The period assumption is the real derivative-ratio identity obtained from
equality of the two continuous unit line fields. -/
theorem univalent_gain {F : ℂ → ℂ} (hF : UnivalentOn H F)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1)
    (hphase : ∀ z ∈ H, (deriv F (z - (t : ℂ) * Complex.I) / deriv F z).im = 0) :
    1.002 < (1.01 : ℝ) * ‖deriv F 1.01 / deriv F 1‖ ^ 2 := by
  have hn (z : ℂ) (hz : z ∈ H) : deriv F z ≠ 0 :=
    univalent_deriv_ne hz (disk_at hF hz) (mem_ball_self hz)
  have hD := deriv_holomorphic hF.1
  have hDD := deriv_holomorphic hD
  let a := (t : ℂ) * Complex.I
  have hs (z : ℂ) (hz : z ∈ H) : z - a ∈ H := by simpa [a, H] using hz
  let R := fun z => deriv F (z - a) / deriv F z
  have dr : DifferentiableOn ℂ R H := by
    intro z hz
    have d := (hD.2 (z - a) (hs z hz)).comp z (differentiableAt_id.sub_const a)
    exact (d.div (hD.2 z hz) (hn z hz)).differentiableWithinAt
  have hH : IsConnected H := (convex_halfSpace_gt Complex.reLm.isLinear (0 : ℝ)).isConnected
    ⟨1, by simp⟩
  obtain ⟨c, hc⟩ := (dr.analyticOnNhd hF.1.1).eq_const_of_im_eq_const hphase hF.1.1 hH
  let B := fun z => deriv (deriv F) z / deriv F z
  have per (z : ℂ) (hz : z ∈ H) : B (z - a) = B z := by
    have hlin (w : ℂ) (hw : w ∈ H) : deriv F (w - a) = c * deriv F w :=
      (div_eq_iff (hn w hw)).mp (hc w hw)
    have he : (fun w => deriv F (w - a)) =ᶠ[𝓝 z] fun w => c * deriv F w :=
      Filter.mem_of_superset (hF.1.1.mem_nhds hz) fun w hw => hlin w hw
    have hleft := (hD.2 (z - a) (hs z hz)).hasDerivAt.comp z ((hasDerivAt_id z).sub_const a)
    have hd := (hleft.congr_of_eventuallyEq he.symm).unique ((hD.2 z hz).hasDerivAt.const_mul c)
    have hne : c ≠ 0 := by
      intro h
      exact hn _ (hs z hz) (by rw [hlin z hz, h, zero_mul])
    dsimp only [B]
    rw [mul_one] at hd
    rw [hd, hlin z hz, mul_div_mul_left _ _ hne]
  let T : ℂ → ℂ := fun z => 1/2 - z * Complex.I
  have hT (z : ℂ) : (T z).re = z.im + 1/2 := by simp [T]; ring
  let P : ℂ → ℂ := fun z => if 0 < z.im then B (T z) else 0
  have hp : Function.Periodic P (t : ℂ) := by
    intro z
    by_cases hz : 0 < z.im
    · have he : T (z+t) = T z - a := by dsimp [T, a]; ring
      simp only [P, Complex.add_im, Complex.ofReal_im, add_zero, ite_eq_left hz, he]
      exact per (T z) (show 0 < (T z).re by rw [hT]; linarith)
    · simp [P, hz]
  have hd (z : ℂ) (hz : 0 < z.im) : DifferentiableAt ℂ P z := by
    have hs' : T z ∈ H := show 0 < (T z).re by rw [hT]; linarith
    have d : DifferentiableAt ℂ T z := by unfold T; fun_prop
    have db : DifferentiableAt ℂ B (T z) := (hDD.2 _ hs').div (hD.2 _ hs') (hn _ hs')
    refine (db.comp z d).congr_of_eventuallyEq ?_
    filter_upwards [Complex.continuous_im.continuousAt.eventually (lt_mem_nhds hz)] with w hw
    exact ite_eq_left hw
  have hb (z : ℂ) (hz : 0 < z.im) : ‖P z‖ ≤ 4 / (z.im + 1/2) := by
    dsimp only [P]
    rw [ite_eq_left hz, ← hT]
    exact ps_bound hF (by rw [hT]; linarith)
  let L := fun x : ℝ => Real.log ‖deriv F x‖
  have hL (x : ℝ) (hx : x ∈ Icc (1 : ℝ) 1.01) :
      HasDerivAt L (P (((x - 1/2 : ℝ) : ℂ) * Complex.I)).re x := by
    have hx' : (x : ℂ) ∈ H := show 0 < (x : ℂ).re by simpa using (show 0 < x by linarith [hx.1])
    have he : T (((x - 1/2 : ℝ) : ℂ) * Complex.I) = x := by
      simp [T, mul_assoc]
    have hi : 0 < (((x - 1/2 : ℝ) : ℂ) * Complex.I).im := by simp; linarith [hx.1]
    dsimp only [P]
    rw [ite_eq_left hi, he]
    exact real_deriv_log_norm (hD.2 _ hx').hasDerivAt.comp_ofReal (hn _ hx')
  have h1 := norm_pos_iff.mpr (hn 1 (by simp [H]))
  have h2 := norm_pos_iff.mpr (hn 1.01 (by norm_num [H]))
  have h := gain ht ht' hp hd hb L hL
  dsimp only [L] at h
  rw [show ((1.01 : ℝ) : ℂ) = 1.01 by norm_num, Complex.ofReal_one] at h
  rw [← Real.log_div h2.ne' h1.ne', two_mul, Real.exp_add, Real.exp_log (div_pos h2 h1)] at h
  rw [norm_div, pow_two]
  exact h

end SinglePeriod

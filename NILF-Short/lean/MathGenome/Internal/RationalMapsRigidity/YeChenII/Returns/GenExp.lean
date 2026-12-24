import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.GenExp
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtCriticalTargets
import Mathlib.Analysis.Real.Pi.Bounds

noncomputable section

open Filter Set Function
open scoped Topology

namespace YeChenII

open private targetCenterExp stepError iterateComponentwiseNonconstant
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtCriticalTargets
open private critical_closed from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Proper

private theorem target_centers_separated (v : ℂ) {i j : ℤ} (h : i ≠ j) :
    4 < dist
      (Complex.I * (((2 * (i : ℝ) + 1) * Real.pi - v.arg : ℝ) : ℂ))
      (Complex.I * (((2 * (j : ℝ) + 1) * Real.pi - v.arg : ℝ) : ℂ)) := by
  have hi : (1 : ℝ) ≤ |(i : ℝ) - (j : ℝ)| := by
    have hint : (1 : ℤ) ≤ |i - j| := Int.one_le_abs (sub_ne_zero.mpr h)
    exact_mod_cast hint
  rw [dist_eq_norm, ← mul_sub, norm_mul, Complex.norm_I, one_mul,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have heq : (2 * (i : ℝ) + 1) * Real.pi - v.arg -
      ((2 * (j : ℝ) + 1) * Real.pi - v.arg) =
      (2 * Real.pi) * ((i : ℝ) - (j : ℝ)) := by ring
  rw [heq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
  nlinarith [Real.pi_gt_three, mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 2 * Real.pi)]

theorem genExp : GenExpSpec.genExp_type := by
  intro ι d l hl f y s hs p ε v m hdata hjoins hε hlim hv hexp
  classical
  have hc : (DegreeDefsSpec.criticalSet univ f.val).Finite := by
    have hf : GermSpec.Holomorphic (M := .sphere) (N := .sphere) univ f.val := rat_holomorphic f
    have hn : GermSpec.ComponentwiseNonconstant (univ : Set DiskSpec.S) f.val := by
      simpa using iterateComponentwiseNonconstant f 1
    have hclosed : IsClosed (GermSpec.criticalPoints (M := .sphere) (N := .sphere) univ f.val) := by
      have h := (isClosed_univ : IsClosed (univ : Set DiskSpec.S)).isClosedMap_subtype_val _
        (critical_closed hf hn)
      simpa only [Subtype.image_preimage_coe, univ_inter] using h
    exact hclosed.isCompact.finite (Germs.discrete_critical hf hn).1
  let C := hc.toFinset
  let N := C.card + 1
  let a (j : Fin N) : ℂ :=
    Complex.I * (((2 * ((j : ℕ) : ℝ) + 1) * Real.pi - v.arg : ℝ) : ℂ)
  let R : ℝ := (∑ j : Fin N, ‖a j‖) + 3
  have hR (j : Fin N) {w : ℂ} (hw : dist w (a j) < 3) :
      w ∈ Metric.closedBall (0 : ℂ) R := by
    have hs' : ‖a j‖ ≤ ∑ k : Fin N, ‖a k‖ :=
      Finset.single_le_sum (fun k _ => norm_nonneg (a k)) (Finset.mem_univ j)
    rw [Metric.mem_closedBall]
    have hh := dist_triangle w (a j) 0
    simp only [dist_zero_right] at hh ⊢
    dsimp [R]
    linarith
  have htargets := criticalTargets l f y s hs p ε v m hdata hε hlim hv hexp
  have hall : ∀ᶠ n in l, ∀ j : Fin N,
      ∃ c ∈ DegreeDefsSpec.criticalSet univ f.val, ∃ t : ℕ, 1 ≤ t ∧
        t ≤ p n * ⌊2 / ε n⌋₊ ∧
        RatdefsSpec.ratIterate f t c ∈
          (fun z : ℂ => DiskSpec.sphereFinite (y n + s n * z)) ''
            Metric.ball (a j) (1 / 10 : ℝ) := by
    rw [eventually_all]
    intro j
    simpa [a] using htargets ((j : ℕ) : ℤ)
  have hev := hexp (Metric.closedBall (0 : ℂ) R) (isCompact_closedBall _ _) (1/1000000) (by norm_num)
  suffices hfalse : ∀ᶠ n in l, False from hfalse.exists.elim (fun _ h => h)
  filter_upwards [hall, hε, hlim.eventually_lt_const one_pos, hev, hjoins R]
    with n hn hen hsn hret hjoin
  let L := ⌊2 / ε n⌋₊
  let Y (z : ℂ) := DiskSpec.sphereFinite (y n + s n * z)
  -- The real part of the model moves left. The transverse error stays small
  -- throughout the whole hitting interval, so no time subdivision is needed.
  have stay (j : Fin N) {z : ℂ} (hz : z ∈ Metric.ball (a j) (1/10 : ℝ))
      (k : ℕ) (hk : k ≤ L) :
      ∃ w : ℂ, dist w (a j) < 3 ∧ RatdefsSpec.ratIterate f (p n*k) (Y z) = Y w := by
    have bound {k : ℕ} (h : k ≤ L) : (k:ℝ) * ε n ≤ 2 :=
      (le_div_iff₀ hen).mp ((Nat.cast_le.mpr h).trans (Nat.floor_le (by positivity)))
    have small {t : ℝ} {u : ℂ} {i : ℕ} (hi : i ≤ L) (ht : -(i:ℝ)*ε n ≤ t)
        (ht' : t ≤ 0) (hu : ‖u‖ ≤ 1/10 + i*ε n / 1000) : dist (a j + t + u) (a j) < 3 := by
      rw [dist_eq_norm, add_assoc, add_sub_cancel_left]
      refine (norm_add_le _ _).trans_lt ?_
      rw [Complex.norm_real, Real.norm_of_nonpos ht']
      linarith [bound hi]
    suffices aux : ∃ (t : ℝ) (u : ℂ), -(k:ℝ)*ε n ≤ t ∧ t ≤ 0 ∧
        ‖u‖ ≤ 1/10 + k*ε n / 1000 ∧
        RatdefsSpec.ratIterate f (p n*k) (Y z) = Y (a j + t + u) by
      obtain ⟨t,u,hl,hr,hu,he⟩ := aux
      exact ⟨_,small hk hl hr hu,he⟩
    induction k with
    | zero =>
      have hu : ‖z - a j‖ < 1/10 := by rw [← dist_eq_norm]; exact hz
      exact ⟨0,z-a j,by simpa [RatdefsSpec.ratIterate] using hu.le⟩
    | succ k ih =>
      have hi := Nat.le_of_succ_le hk
      obtain ⟨t,u,hl,hr,hu,he⟩ := ih hi
      let h := ε n * Real.exp t
      have hn' : 0 ≤ h := by dsimp [h]; positivity
      have hh : h ≤ ε n := mul_le_of_le_one_right hen.le (Real.exp_le_one_iff.mpr hr)
      obtain ⟨hA,he'⟩ := hret _ (hR j (small hi hl hr hu))
      have hz' := stepError (a := a j) (z := u) (t := t) (h := h) (ε := ε n)
        (w := m n (a j + t + u)) (targetCenterExp v hv ((j:ℕ):ℤ)) rfl hn'
        (hh.trans hsn.le) (by linarith [bound hi]) (by linarith)
      refine ⟨t-h, m n (a j+t+u) - (a j + ((t-h:ℝ):ℂ)), ?_, by linarith, ?_, ?_⟩
      · push_cast; linarith
      · push_cast at hz' ⊢; linarith [mul_nonneg hn' (norm_nonneg u)]
      · rw [add_sub_cancel, Nat.mul_succ, Nat.add_comm (p n * k), RatdefsSpec.ratIterate,
          iterate_add_apply]
        change RatdefsSpec.ratIterate f (p n) (RatdefsSpec.ratIterate f (p n*k) (Y z)) = _
        rw [he]
        exact (affineLagChart (y n) (s n) (hs n)).symm_apply_eq.mp hA
  choose crit hcrit time _htime hbound hhit using hn
  choose point hpoint hhit using hhit
  change ∀ j, Y (point j) = RatdefsSpec.ratIterate f (time j) (crit j) at hhit
  have hgap {i j : Fin N} (hne : i ≠ j) (hc : crit i = crit j)
      (ht : time i ≤ time j) : False := by
    let diff := time j - time i
    let q := diff / p n
    let r := diff % p n
    have hp : 0 < p n := hdata.2.2.2 n
    have hq : q ≤ L :=
      Nat.div_le_of_le_mul (show diff ≤ p n * L from (Nat.sub_le _ _).trans (hbound j))
    have hr : r < p n := Nat.mod_lt _ hp
    have hdecomp : time j = r + (p n * q + time i) := by
      have hmod : r + p n * q = diff := Nat.mod_add_div _ _
      omega
    obtain ⟨w,hw,hw'⟩ := stay i (hpoint i) q hq
    have hlink : RatdefsSpec.ratIterate f r (Y w) = Y (point j) := by
      calc
        _ = RatdefsSpec.ratIterate f r
            (RatdefsSpec.ratIterate f (p n * q) (Y (point i))) := by
          rw [hw']
        _ = RatdefsSpec.ratIterate f (time j) (crit j) := by
          rw [hhit i, hc, hdecomp]
          simp only [RatdefsSpec.ratIterate, iterate_add_apply]
        _ = Y (point j) := (hhit j).symm
    by_cases hr0 : r = 0
    · rw [hr0] at hlink
      have hY : Injective Y := by
        intro x w heq
        apply OnePoint.coe_injective
        apply (affineLagChart (y n) (s n) (hs n)).injective
        exact heq
      have heq := hY (show Y w = Y (point j) from hlink)
      have hi := hw
      rw [heq] at hi
      have hj : dist (point j) (a j) < 1 / 10 := hpoint j
      have hsep := target_centers_separated v
        (show ((i : ℕ) : ℤ) ≠ ((j : ℕ) : ℤ) from fun he => hne (Fin.ext (by exact_mod_cast he)))
      have htri := dist_triangle (a i) (point j) (a j)
      change 4 < dist (a i) (a j) at hsep
      rw [dist_comm (a i) (point j)] at htri
      linarith
    · have hj : dist (point j) (a j) < 3 := by
        have hh : dist (point j) (a j) < 1 / 10 := hpoint j
        linarith
      exact hjoin r _ _ (hR i hw) (hR j hj)
        ⟨⟨Nat.pos_of_ne_zero hr0, hr⟩, mem_univ _, mem_univ _, hlink⟩
  let pack (j : Fin N) : C := ⟨crit j, hc.mem_toFinset.mpr (hcrit j)⟩
  have inj : Injective pack := by
    intro i j hij
    have he : crit i = crit j := congrArg Subtype.val hij
    by_contra hne
    rcases le_total (time i) (time j) with h | h
    · exact hgap hne he h
    · exact hgap (Ne.symm hne) he.symm h
  have hN : N ≤ C.card := by simpa using Fintype.card_le_of_injective pack inj
  exact Nat.not_succ_le_self _ hN

end YeChenII

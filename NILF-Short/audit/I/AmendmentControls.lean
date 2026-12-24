import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CWidthDef
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CPuzzle
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.ExpLaws
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Real.Pi.Bounds

/- Tests for the two amended sentences of Part I. The counterexample is an
   additional theorem for the audit, outside the frozen 969-module project.
   Only the conclusion about inclusion of branch images is contradicted. -/

noncomputable section
namespace PartIAmendments
open Function Set YeChenExp

/-- Section 7.1. Count missing values in the indicated target piece. -/
theorem relativeOmissions {c x : ℂ} {Γ : Set ℂ} {q m i j : ℕ}
    (hΓ : PuzzleBoundary c Γ) (hadm : PuzzleAdmissible c Γ x q m)
    (hji : j < i) (hiq : i ≤ q) :
    (lagPiece c Γ x q m j \ ((f c)^[i-j] '' lagPiece c Γ x q m i)).Subsingleton := by
  classical
  let U := lagPiece c Γ x q m
  change (U j \ ((f c)^[i-j] '' U i)).Subsingleton
  have h := lagPiece_iterate_image hΓ hadm hji hiq
  by_cases ha : ∃ k : ℕ, k ∈ Ico j i ∧ 0 ∈ U k
  · let k := Nat.find ha
    have hk : k ∈ Ico j i ∧ 0 ∈ U k := Nat.find_spec ha
    have hfirst : ∀ l ∈ Ico j k, 0 ∉ U l := by
      intro l hl hz
      exact Nat.find_min ha hl.2 ⟨⟨hl.1, hl.2.trans hk.1.2⟩, hz⟩
    have he : (f c)^[i-j] '' U i = U j \ {a c (k-j)} :=
      (h.2 k hk.1 hk.2 hfirst).2
    rw [he]
    have hone : ∀ z ∈ U j \ (U j \ {a c (k-j)}), z = a c (k-j) := by
      intro z hz
      by_contra hne
      exact hz.2 ⟨hz.1, hne⟩
    exact fun z hz w hw => (hone z hz).trans (hone w hw).symm
  · have he : (f c)^[i-j] '' U i = U j :=
      h.1 (fun k hk hz => ha ⟨k,hk,hz⟩)
    rw [he]
    exact fun _ hz _ _ => (hz.2 hz.1).elim

/-- The rightward ray beginning at 1. -/
def ray : Set ℂ := {z | 1 ≤ z.re ∧ z.im = 0}

theorem rayBoundary : PuzzleBoundary 1 ray := by
  have h1 : (1 : ℂ) ∈ ray := by simp [ray]
  have h0 : (0 : ℂ) ∈ rayᶜ := by simp [ray]
  have hclosed : IsClosed ray :=
    (isClosed_le continuous_const Complex.continuous_re).inter
      (isClosed_eq Complex.continuous_im continuous_const)
  have hmap : MapsTo (f 1) ray ray := by
    intro z hz
    change 1 ≤ z.re ∧ z.im = 0 at hz
    change 1 ≤ (1 * Complex.exp z).re ∧ (1 * Complex.exp z).im = 0
    rw [one_mul, Complex.exp_re, Complex.exp_im, hz.2, Real.cos_zero, Real.sin_zero,
      mul_one, mul_zero]
    exact ⟨Real.one_le_exp_iff.mpr (zero_le_one.trans hz.1), rfl⟩
  have hstar : StarConvex ℝ (0 : ℂ) rayᶜ := by
    intro z hz a b ha hb hab h
    change 1 ≤ (a • (0 : ℂ) + b • z).re ∧ (a • (0 : ℂ) + b • z).im = 0 at h
    simp only [smul_zero, zero_add, Complex.smul_re, Complex.smul_im, smul_eq_mul] at h
    have hbn : b ≠ 0 := by
      intro he
      have := h.1
      rw [he, zero_mul] at this
      norm_num at this
    apply hz
    refine ⟨?_, (mul_eq_zero.mp h.2).resolve_left hbn⟩
    have hbl : b ≤ 1 := by linarith
    by_contra! hsmall
    exact (not_lt_of_ge h.1) ((mul_lt_mul_of_pos_left hsmall (lt_of_le_of_ne hb hbn.symm)).trans_le
      (by simpa using hbl))
  refine ⟨one_ne_zero, ⟨1, h1⟩, hclosed, hmap, h0, ?_⟩
  intro z hz
  rw [(hstar.isPathConnected h0).isConnected.isPreconnected.connectedComponentIn hz]
  let : ContractibleSpace (↥(rayᶜ)) := hstar.contractibleSpace ⟨0, h0⟩
  exact inferInstanceAs (SimplyConnectedSpace (↥(rayᶜ)))

theorem zeroOnCut : (0 : ℂ) ∈ puzzleBoundaryAt 1 ray 1 := by
  change (1 : ℂ) * Complex.exp 0 ∈ ray
  simp [ray]

/-- An attracting periodic point would have zero imaginary part, by
    |Im exp(z)| ≤ |exp(z)| |Im z| and the derivative product. Real orbits
    grow at least linearly. No global statement on hyperbolicity is used. -/
theorem oneNotHyperbolic : ¬ Hyperbolic ⟨1, one_ne_zero⟩ := by
  rintro ⟨p,z,⟨hp,he⟩,hd⟩
  change (f 1)^[p] z = z at he
  change ‖deriv ((f 1)^[p]) z‖ < 1 at hd
  rw [(hasDerivAt_iterate 1 p z).deriv] at hd
  have hs (n : ℕ) : (f 1)^[n+1] z = Complex.exp ((f 1)^[n] z) := by
    rw [iterate_succ_apply']
    exact one_mul _
  have himag (n : ℕ) :
      |((f 1)^[n] z).im| ≤ ‖∏ j ∈ Finset.range n, (f 1)^[j+1] z‖ * |z.im| := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ, norm_mul, hs n, Complex.exp_im, abs_mul,
        abs_of_pos (Real.exp_pos _), Complex.norm_exp, mul_comm _ (Real.exp _), mul_assoc]
      exact mul_le_mul_of_nonneg_left (Real.abs_sin_le_abs.trans ih) (Real.exp_pos _).le
  have hz : z.im = 0 := by
    by_contra hne
    have ht := himag p
    rw [he] at ht
    have hf := mul_lt_mul_of_pos_right hd (abs_pos.mpr hne)
    rw [one_mul] at hf
    exact (not_lt_of_ge ht) hf
  have horbit (n : ℕ) : z.re + n ≤ ((f 1)^[n] z).re ∧ ((f 1)^[n] z).im = 0 := by
    induction n with
    | zero => simp [hz]
    | succ n ih =>
      rw [hs n, Complex.exp_re, Complex.exp_im, ih.2, Real.cos_zero, Real.sin_zero,
        mul_one, mul_zero, Nat.cast_succ]
      exact ⟨by linarith [ih.1, Real.add_one_le_exp ((f 1)^[n] z).re], rfl⟩
  have ht := (horbit p).1
  rw [he] at ht
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
  linarith

/-- In the original formulation of Corollary 13.4, even fixing q = m = 1
    and the legal cut ray, there is no radius δ and smallness threshold ε
    that guarantee inclusion. No regularity of an inverse h is needed for
    the contradiction. The branch identity alone forces a hit on Γ₂. -/
theorem obstruction (b δ ε : ℝ) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ x : ℂ, PuzzleAdmissible 1 ray x 1 1 ∧
      0 < ‖f 1 x‖ ∧ ‖f 1 x‖ < ε ∧ Real.exp b * ‖f 1 x‖ ≤ ‖x‖ ∧
      ∀ h : ℂ → ℂ, EqOn (f 1 ∘ h) (fun v => f 1 x * (1+v)) (Metric.ball 0 δ) →
        ¬ MapsTo h (Metric.ball 0 δ) (lagPiece 1 ray x 1 1 1) := by
  let v (t : ℝ) : ℂ := Complex.exp (-((t : ℂ) * Complex.I)) - 1
  have hcont : ContinuousAt v 0 := by unfold v; fun_prop
  obtain ⟨η, hη, hv⟩ := Metric.continuousAt_iff.mp hcont δ hδ
  obtain ⟨r, hr, hr'⟩ := exists_between (show (0 : ℝ) <
      min η (min ε (min 1 (min (Real.exp (-1)) (Real.exp (-b))))) by
      exact lt_min hη (lt_min hε (lt_min zero_lt_one
        (lt_min (Real.exp_pos _) (Real.exp_pos _)))))
  obtain ⟨hrη,hr'⟩ := lt_min_iff.mp hr'
  obtain ⟨hrε,hr'⟩ := lt_min_iff.mp hr'
  obtain ⟨hr1,hr'⟩ := lt_min_iff.mp hr'
  obtain ⟨hrlog,hrb⟩ := lt_min_iff.mp hr'
  have hv0 : v 0 = 0 := by simp [v]
  have hvr : v r ∈ Metric.ball (0 : ℂ) δ := by
    have ht : dist r 0 < η := by simpa [Real.dist_eq, abs_of_pos hr] using hrη
    simpa only [Metric.mem_ball, hv0] using hv ht
  let x : ℂ := (Real.log r : ℂ) + (r : ℂ) * Complex.I
  have hxr : x.re = Real.log r := by simp [x]
  have hxi : x.im = r := by simp [x]
  have hy : ‖f 1 x‖ = r := by
    rw [f, one_mul, Complex.norm_exp, hxr, Real.exp_log hr]
  have hyim : 0 < (f 1 x).im := by
    rw [f, one_mul, Complex.exp_im, hxi]
    exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi hr
      (by linarith [Real.pi_gt_three]))
  have hyπ : (f 1 x).im < Real.pi :=
    (le_abs_self _).trans_lt ((Complex.abs_im_le_norm _).trans_lt
      (by rw [hy]; linarith [Real.pi_gt_three]))
  have hpos : 0 < (f 1 (f 1 x)).im := by
    change 0 < ((1 : ℂ) * Complex.exp (f 1 x)).im
    rw [one_mul, Complex.exp_im]
    exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi hyim hyπ)
  have hadm : PuzzleAdmissible 1 ray x 1 1 := by
    apply (puzzleAdmissible_iff 1 ray x 1 1).mpr
    change f 1 (f 1 x) ∉ ray
    exact fun h => hpos.ne' h.2
  have hs : Real.exp b * r < 1 := by
    have ht := mul_lt_mul_of_pos_left hrb (Real.exp_pos b)
    rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at ht
  have hx : 1 ≤ ‖x‖ := by
    have ht : Real.log r < -1 := (Real.log_lt_iff_lt_exp hr).mpr hrlog
    have hneg := neg_le_abs x.re
    rw [hxr] at hneg
    have hh := Complex.abs_re_le_norm x
    rw [hxr] at hh
    linarith
  refine ⟨x, hadm, by rw [hy]; exact hr, by rw [hy]; exact hrε,
    by rw [hy]; exact hs.le.trans hx, ?_⟩
  intro h hbranch hmaps
  have hhit : f 1 (h (v r)) = (r : ℂ) := by
    have he : f 1 (h (v r)) = f 1 x * (1 + v r) := hbranch hvr
    rw [he]
    have hv' : 1 + v r = Complex.exp (-((r : ℂ) * Complex.I)) := by
      unfold v
      abel
    have hry : f 1 x = (r : ℂ) * Complex.exp ((r : ℂ) * Complex.I) := by
      rw [f, one_mul]
      unfold x
      rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hr]
    rw [hv', hry, mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
  have hon : h (v r) ∈ puzzleBoundaryAt 1 ray 2 := by
    change f 1 (f 1 (h (v r))) ∈ ray
    rw [hhit]
    change 1 ≤ (1 * Complex.exp (r : ℂ)).re ∧ (1 * Complex.exp (r : ℂ)).im = 0
    rw [one_mul, ← Complex.ofReal_exp, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨Real.one_le_exp_iff.mpr hr.le, rfl⟩
  have hoff : h (v r) ∈ (puzzleBoundaryAt 1 ray 2)ᶜ :=
    connectedComponentIn_subset (puzzleBoundaryAt 1 ray 2)ᶜ x (hmaps hvr)
  exact hoff hon

#print axioms relativeOmissions
#print axioms rayBoundary
#print axioms zeroOnCut
#print axioms oneNotHyperbolic
#print axioms obstruction
end PartIAmendments


namespace PartIControl
open Function Set Specs.YeChenExp
open Specs.YeChenExp.Base Specs.YeChenExp.CPuzzleDef Specs.YeChenExp.CWidthDef

/- Same quantifiers and conclusions as the specification M134, deleting
   just the zero-avoidance hypothesis. No access to the main results. -/
def NoBoundaryGuard : Prop :=
  ∀ b : ℝ, 0 < b →
    ∃ δ a ε : ℝ, 0 < δ ∧ 0 < a ∧ 0 < ε ∧
      ∀ (c : Exp.Parameter), ¬ Exp.Hyperbolic c →
      ∃ εp : Set ℂ → ℕ → ℝ,
        (∀ Γ m, 0 < εp Γ m) ∧
        ∀ (x : ℂ) (q : ℕ),
          let y := lagPoint c x q
          let r := ‖y 0‖
          0 < r → r < ε →
          (∀ i, 1 ≤ i → i ≤ q → Real.exp b * r ≤ ‖y i‖) →
          ∃ h : ℕ → ℂ → ℂ,
            (∀ i, 1 ≤ i → i ≤ q →
              h i 0 = y i ∧ UnivalentOn (disk 0 δ) (h i) ∧
              EqOn ((Exp.f c)^[i] ∘ h i) (relativeTerminal (y 0)) (disk 0 δ)) ∧
            (∀ i, 1 ≤ i → i ≤ q → ∀ j, 1 ≤ j → j ≤ q → i ≠ j →
              Disjoint (h i '' disk 0 δ) (h j '' disk 0 δ)) ∧
            ∀ Γ m, PuzzleBoundary c Γ → 
              PuzzleAdmissible c Γ x q m → r < εp Γ m →
              ∀ i, 1 ≤ i → i ≤ q →
                MapsTo (h i) (disk 0 δ) (lagPiece c Γ x q m i) ∧
                a ≤ relativeWidth c Γ x q m i

theorem false_without_boundary_guard : ¬ NoBoundaryGuard := by
  intro hall
  obtain ⟨δ, a, ε, hδ, _, hε, params⟩ := hall 1 zero_lt_one
  obtain ⟨εp, hp, use⟩ :=
    params ⟨1, one_ne_zero⟩ PartIAmendments.oneNotHyperbolic
  obtain ⟨x, hadm, hpos, hsmall, hdrop, hbad⟩ :=
    PartIAmendments.obstruction 1 δ (min ε (εp PartIAmendments.ray 1))
      hδ (lt_min hε (hp _ _))
  obtain ⟨hεx,hpx⟩ := lt_min_iff.mp hsmall
  have lower : ∀ i : ℕ, 1 ≤ i → i ≤ 1 →
      Real.exp 1 * ‖lagPoint 1 x 1 0‖ ≤ ‖lagPoint 1 x 1 i‖ := by
    intro i hi he
    have : i = 1 := le_antisymm he hi
    subst i
    exact hdrop
  obtain ⟨h,hbranch,_,hpiece⟩ := use x 1 hpos hεx lower
  exact hbad (h 1) (hbranch 1 le_rfl le_rfl).2.2
    (hpiece PartIAmendments.ray 1 PartIAmendments.rayBoundary hadm hpx 1 le_rfl le_rfl).1

/- With the project's zero extension of green outside its domain, the
   relative width itself vanishes for the same one-step counterexample. -/
theorem vanishing_width (x : ℂ) :
    relativeWidth 1 PartIAmendments.ray x 1 1 1 = 0 := by
  have hz : (0 : ℂ) ∉ lagPiece 1 PartIAmendments.ray x 1 1 0 := by
    intro hm
    exact (connectedComponentIn_subset (puzzleBoundaryAt 1 PartIAmendments.ray 1)ᶜ
      (lagPoint 1 x 1 0) hm) PartIAmendments.zeroOnCut
  have hh : CHeightDef.lagHeight 1 PartIAmendments.ray x 1 1 0 = 0 := by
    unfold CHeightDef.lagHeight Geometry.green
    exact ite_eq_left hz
  unfold relativeWidth
  rw [hh, ENNReal.toReal_zero, zero_mul]

#print axioms vanishing_width
#print axioms false_without_boundary_guard
#print axioms YeChenExp.puzzlePiece_iterate_image_compl_nontrivial
end PartIControl

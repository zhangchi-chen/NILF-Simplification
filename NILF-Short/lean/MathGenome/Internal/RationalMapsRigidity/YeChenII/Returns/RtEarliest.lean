import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.CompactConvergence
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtEarliest
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Maps
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Analysis.Complex.Liouville

noncomputable section

namespace YeChenII

open Set Filter
open scoped Topology
open GermSpec
open RtEarliestSpec
open RtOppDataSpec
open DiskSpec (S PlaneSphereUnivalentOn)
open RatdefsSpec (Rat)
local notation "ratIterate" => RatdefsSpec.ratIterate

open private componentwiseNonconstant_of_injOn degree_one_of_injOn inverse_holomorphic from
  MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.CompactConvergence

private theorem bounded_approximation (a b₁ : ℝ) (ha : 0 < a)
    (hlo : a ≤ b₁) (hhi : b₁ ≤ 2 * a) :
    ∃ m k : ℕ, 0 < m ∧ m ≤ 400000000 ∧ k ≤ 800000001 ∧
      |(m : ℝ) * (b₁ / a) - k| ≤ oppositeReturnGamma / 4 := by
  obtain ⟨k, m, hm, hmN, herr⟩ :=
    Real.exists_int_int_abs_mul_sub_le (b₁ / a) (n := 400000000) (by decide)
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  have hmNR : (m : ℝ) ≤ 400000000 := by exact_mod_cast hmN
  have hfrac₁ : 1 ≤ b₁ / a := (le_div_iff₀ ha).mpr (by simpa using hlo)
  have hfrac₂ : b₁ / a ≤ 2 := (div_le_iff₀ ha).mpr (by simpa [mul_comm] using hhi)
  have hlow := mul_le_mul_of_nonneg_left hfrac₁ (by linarith : 0 ≤ (m : ℝ))
  have hupp := mul_le_mul_of_nonneg_left hfrac₂ (by linarith : 0 ≤ (m : ℝ))
  have hk : 0 ≤ k := by
    have : (0 : ℝ) ≤ (k : ℝ) := by linarith [(abs_le.mp herr).2]
    exact_mod_cast this
  have hkN : k ≤ 800000001 := by
    have : (k : ℝ) ≤ 800000001 := by linarith [(abs_le.mp herr).1]
    exact_mod_cast this
  refine ⟨m.toNat, k.toNat, by omega, by omega, by omega, ?_⟩
  have hm' : (m.toNat : ℝ) = (m : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hm.le
  have hk' : (k.toNat : ℝ) = (k : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hk
  rw [hm', hk']
  exact herr.trans (by norm_num [oppositeReturnGamma, RtOppDataSpec.oppositeReturnGamma])

theorem balanced_step_approximation : balanced_step_approximation_type := by
  intro a b₁ ha h₁ h₂
  obtain ⟨m, k, hm, hN, _, h⟩ := bounded_approximation a b₁ ha h₁ h₂
  have hN' : (m : ℝ) ≤ 400000000 := by exact_mod_cast hN
  refine ⟨m, k, hm, ?_, h⟩
  exact hN'.trans (by norm_num [oppositeReturnGamma, RtOppDataSpec.oppositeReturnGamma])

private theorem rect_antitone (A : OppositeChoice) : Antitone (oppositeRectangle A) := by
  intro s t hst z hz
  simp only [oppositeRectangle, mem_ofPred_eq] at hz ⊢
  exact ⟨by linarith [hz.1], by linarith [hz.2.1], by linarith [hz.2.2]⟩

private theorem rect_move {A : OppositeChoice} {s L : ℝ} {z w : ℂ}
    (hz : z ∈ oppositeRectangle A s) (h : ‖w - z‖ ≤ L) :
    w ∈ oppositeRectangle A (s - L) := by
  have hre := (Complex.abs_re_le_norm (w - z)).trans h
  have him := (Complex.abs_im_le_norm (w - z)).trans h
  rw [Complex.sub_re] at hre
  rw [Complex.sub_im] at him
  have hrew : |w.re| ≤ L + |z.re| := calc
    |w.re| = |(w.re - z.re) + z.re| := by ring_nf
    _ ≤ |w.re - z.re| + |z.re| := abs_add_le _ _
    _ ≤ _ := add_le_add_left hre _
  simp only [oppositeRectangle, mem_ofPred_eq] at hz ⊢
  exact ⟨by linarith [hz.1], by linarith [hz.2.1, (abs_le.mp him).1],
    by linarith [hz.2.2, (abs_le.mp him).2]⟩

private theorem rect_open (A : OppositeChoice) (s : ℝ) :
    IsOpen (oppositeRectangle A s) := by
  exact (isOpen_lt Complex.continuous_re.abs continuous_const).inter
    ((isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt Complex.continuous_im continuous_const))

private theorem rect_convex (A : OppositeChoice) (s : ℝ) :
    Convex ℝ (oppositeRectangle A s) := by
  let r := Real.sqrt A.a
  change Convex ℝ {z : ℂ | |z.re| < 3 / 2 + 24 * r - s ∧
    A.zMinus.im - 20 * r + s < z.im ∧ z.im < A.zPlus.im + 20 * r - s}
  simp only [abs_lt]
  exact ((convex_Ioo _ _).linear_preimage Complex.reCLM.toLinearMap).inter
    ((convex_Ioo _ _).linear_preimage Complex.imCLM.toLinearMap)

private theorem iterate_add_apply {d : ℕ} (f : Rat d) (j k : ℕ) (x : S) :
    ratIterate f (j + k) x = ratIterate f j (ratIterate f k x) :=
  Function.iterate_add_apply f.val j k x

private theorem repeat_with_margin {d : ℕ} {f : Rat d} {j : ℕ} {U V K : Set ℂ}
    {P : ℂ → S} {L e : ℝ} {v : ℂ}
    (h : ChartPowerNearTranslation f j U P V v e)
    (hL : 0 ≤ L) (hv : ‖v‖ + e ≤ L) (n : ℕ)
    (hK : ∀ z ∈ K, ∀ w : ℂ, ‖w - z‖ ≤ (n : ℝ) * L → w ∈ V) :
    ChartPowerNearTranslation f (n * j) U P K ((n : ℂ) * v) ((n : ℝ) * e) := by
  induction n with
  | zero =>
    have hsub : K ⊆ V := fun z hz => hK z hz z (by simp)
    exact ⟨hsub.trans h.1, fun z hz => ⟨z, h.1 (hsub hz),
      by rw [Nat.zero_mul]; rfl, by simp⟩⟩
  | succ n ih =>
    have hk := ih fun z hz w hw => hK z hz w (by rw [Nat.cast_succ]; linarith)
    refine ⟨hk.1, fun z hz => ?_⟩
    obtain ⟨y, _, heq, herr⟩ := hk.2 z hz
    have hy : y ∈ V := by
      apply hK z hz
      have ht := norm_le_norm_sub_add (y - z) ((n : ℂ) * v)
      rw [norm_mul, Complex.norm_natCast] at ht
      rw [Nat.cast_succ]
      linarith [mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg n)]
    obtain ⟨w, hw, hit, he⟩ := h.2 y hy
    refine ⟨w, hw, ?_, ?_⟩
    · rw [Nat.succ_mul, Nat.add_comm (n * j), iterate_add_apply, heq, hit]
    · rw [Nat.cast_succ, Nat.cast_succ, show w - z - ((n : ℂ) + 1) * v =
        (w - y - v) + (y - z - (n : ℂ) * v) by ring]
      exact (norm_add_le _ _).trans (by linarith)

/-- A bound on the length of each step controls the available margin, while
the displacement errors add with no loss from composition. -/
private theorem repeat_step {d : ℕ} {f : Rat d} {U : Set ℂ} {P : ℂ → S}
    {A : OppositeChoice} {j : ℕ} {s t L e : ℝ} {v : ℂ}
    (h : ChartPowerNearTranslation f j U P (oppositeRectangle A s) v e)
    (hL : 0 ≤ L) (hv : ‖v‖ + e ≤ L) (n : ℕ) (hmargin : s ≤ t - n * L)
    {z : ℂ} (hz : z ∈ oppositeRectangle A t) :
    ∃ w ∈ oppositeRectangle A (t - n * L),
      ratIterate f (n * j) (P z) = P w ∧ ‖w - z - (n : ℂ) * v‖ ≤ n * e := by
  have hg := repeat_with_margin (K := oppositeRectangle A t) h hL hv n
    (fun _ hx _ hw => rect_antitone A hmargin (rect_move hx hw))
  obtain ⟨w, _, hw, he⟩ := hg.2 z hz
  refine ⟨w, rect_move hz ?_, hw, he⟩
  have ht := norm_le_norm_sub_add (w - z) ((n : ℂ) * v)
  rw [norm_mul, Complex.norm_natCast] at ht
  linarith [mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg n)]

private theorem coord_return_holomorphic {U V : Set ℂ} {P F : ℂ → S} {M : ℂ → ℂ}
    (hP : PlaneSphereUnivalentOn U P) (hF : DiskSpec.PlaneSphereHolomorphicOn V F)
    (hM : MapsTo M V U) (heq : EqOn F (P ∘ M) V) :
    DiskSpec.HolomorphicOn V M := by
  have hc : DiskSpec.HolomorphicOn V (LimitSpec.chartInverse U P ∘ F) :=
    Germs.holomorphic_comp (M := .plane) (N := .sphere) (P := .plane) hF
      (inverse_holomorphic (M := .plane) (N := .sphere) hP.1 hP.2)
      (fun x hx => ⟨M x, hM hx, (heq hx).symm⟩)
  refine ⟨hc.1, fun z hz => (hc.2 z hz).congr_of_eventuallyEq ?_⟩
  filter_upwards [hc.1.mem_nhds hz] with x hx
  change M x = Function.invFunOn P U (F x)
  rw [heq hx]
  exact (hP.2.leftInvOn_invFunOn (hM hx)).symm

private theorem rat_prefix_holomorphic {d : ℕ} (f : Rat d) (l : ℕ)
    {V : Set ℂ} {P : ℂ → S} (hP : DiskSpec.PlaneSphereHolomorphicOn V P) :
    DiskSpec.PlaneSphereHolomorphicOn V (ratIterate f l ∘ P) := by
  obtain ⟨t, ht⟩ := rat_iterate f l
  rw [← ht]
  exact Germs.holomorphic_comp (M := .plane) (N := .sphere) (P := .sphere)
    hP (rat_holomorphic t) (mapsTo_univ _ _)

private theorem cauchy_univalent {A : OppositeChoice} {r E : ℝ} {M : ℂ → ℂ}
    (hr : 0 < r) (hsmall : E < r)
    (hM : DiskSpec.HolomorphicOn (oppositeRectangle A r) M)
    (hE : ∀ z ∈ oppositeRectangle A r, ‖M z - z‖ ≤ E) :
    InjOn M (oppositeRectangle A (2 * r)) := by
  let D : ℂ → ℂ := fun z => M z - z
  have hD : ∀ z ∈ oppositeRectangle A r, DifferentiableAt ℂ D z :=
    fun z hz => (hM.2 z hz).sub differentiableAt_id
  have hb : ∀ z ∈ oppositeRectangle A (2 * r), Metric.closedBall z r ⊆ oppositeRectangle A r := by
    intro z hz w hw
    have hh := rect_move hz (by simpa [Metric.mem_closedBall, dist_eq_norm] using hw : ‖w-z‖ ≤ r)
    simpa only [two_mul, add_sub_cancel_right] using hh
  have hder : ∀ z ∈ oppositeRectangle A (2 * r), ‖deriv D z‖ ≤ E / r := by
    intro z hz
    apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
    · apply DifferentiableOn.diffContOnCl
      rw [closure_ball _ hr.ne']
      exact fun w hw => (hD w (hb z hz hw)).differentiableWithinAt
    · exact fun w hw => hE w (hb z hz (Metric.sphere_subset_closedBall hw))
  intro x hx y hy hxy
  have hLip := (rect_convex A (2*r)).norm_image_sub_le_of_norm_deriv_le
    (fun z hz => hD z (rect_antitone A (by linarith) hz)) hder hx hy
  have he : D y - D x = x - y := by dsimp [D]; rw [hxy]; ring
  rw [he, norm_sub_rev] at hLip
  by_contra hne
  have hpos : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne))
  have hc : E / r < 1 := (div_lt_iff₀ hr).2 (by simpa using hsmall)
  exact (not_lt_of_ge hLip) (mul_lt_of_lt_one_left hpos hc)

private theorem critical_omission {d : ℕ} (f : Rat d) {P : ℂ → S}
    {V : Set ℂ} {q : ℕ}
    (hpref : ∀ l ≤ q, PlaneSphereUnivalentOn V (ratIterate f l ∘ P)) :
    ∀ l < q, Disjoint ((ratIterate f l ∘ P) '' V) (DegreeDefsSpec.criticalSet univ f.val) := by
  intro l hl
  rw [Set.disjoint_left]
  rintro _ ⟨z, hz, rfl⟩ hc
  let F := ratIterate f l ∘ P
  have hF : PlaneSphereUnivalentOn V F := hpref l hl.le
  have hF' : Holomorphic (M := .plane) (N := .sphere) V F := hF.1
  have hV := ((Germs.holomorphic_iff (M := .plane) (N := .sphere) V F).mp hF').1
  have hn := componentwiseNonconstant_of_injOn (M := .plane) (N := .sphere) hV hF.2
  have hf : Holomorphic (M := .sphere) (N := .sphere) univ f.val := rat_holomorphic f
  have hnf : ComponentwiseNonconstant (univ : Set S) f.val := by
    intro x _ he
    rw [isPreconnected_univ.connectedComponentIn (mem_univ x)] at he
    exact rat_nonconstant f ⟨f.val x, funext (fun y => he (mem_univ y))⟩
  have he : f.val ∘ F = ratIterate f (l + 1) ∘ P := by
    ext x
    change f.val (F x) = ratIterate f (l + 1) (P x)
    rw [add_comm, iterate_add_apply]
    rfl
  have hG : PlaneSphereUnivalentOn V (f.val ∘ F) := he ▸ hpref (l + 1) (by omega)
  have hG' : Holomorphic (M := .plane) (N := .sphere) V (f.val ∘ F) := hG.1
  have hdeg := degree_one_of_injOn (M := .plane) (N := .sphere) hG' hG.2 hz
  rw [Germs.degree_comp (M := .plane) (N := .sphere) (P := .sphere)
    hF' hf (mapsTo_univ _ _) hn hnf hz,
    degree_one_of_injOn (M := .plane) (N := .sphere) hF' hF.2 hz, one_mul] at hdeg
  have hc' : 1 < degree (M := .sphere) (N := .sphere) f.val (F z) := hc.2
  exact hc'.ne hdeg.symm

private theorem opposite_chart_univalent (I : OppositeInitialData) (A : OppositeChoice)
    (hI : PlaneSphereUnivalentOn I.domain I.chart)
    (hA : DiskSpec.UnivalentOn A.changeDomain A.change) :
    PlaneSphereUnivalentOn (oppositeChartDomain I A) (oppositeChart I A) := by
  let U := oppositeChartDomain I A
  have hmaps : MapsTo A.change U I.domain := fun _ h => h.2
  have hsub : U ⊆ A.changeDomain := inter_subset_left
  have hcont : ContinuousOn A.change A.changeDomain :=
    fun z hz => (hA.1.2 z hz).continuousAt.continuousWithinAt
  have hU : IsOpen U := hcont.isOpen_inter_preimage hA.1.1 hI.1.1
  have hc : Holomorphic (M := .plane) (N := .plane) U A.change :=
    ⟨hU, fun z hz => hA.1.2 z (hsub hz)⟩
  exact ⟨Germs.holomorphic_comp (M := .plane) (N := .plane) (P := .sphere) hc hI.1 hmaps,
    hI.2.comp (hA.2.mono hsub) hmaps⟩

private theorem zero_in_trim {d : ℕ} {f : Rat d} {μ : CoefficientSpec.SphereCoefficient univ}
    {ν : DiskSpec.UnitPhase} {I : OppositeInitialData} {A : OppositeChoice}
    (hI : IsOppositeInitialData f μ ν I) (hA : IsOppositeChoice f I A)
    (hδ : I.a₀ ≤ 1 / 10) : 0 ∈ oppositeRectangle A (4 * Real.sqrt A.a) := by
  rcases hA with ⟨ha, _, hab, _, _, _, _, _, _, hz₁, hz₂, he₁, he₂, hbudget, _⟩
  rcases hI with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hcm, hcp, _⟩
  have closeMark (z : ℂ) (hz : z ∈ oppositeRectangle A 0) : ‖A.change z - z‖ ≤ 1 / 10 := by
    have hneg : -(8 * A.b + 5 * Real.sqrt A.a) ≤ 0 := by linarith [Real.sqrt_nonneg A.a]
    exact ((le_max_left _ _).trans (hbudget z (rect_antitone A hneg hz))).trans (by linarith)
  have hclose₁ := closeMark _ hz₁
  have hclose₂ := closeMark _ hz₂
  have hm := hcm.1
  have hp := hcp.1
  change dist I.cMinus (-Complex.I) < 1 / 100 at hm
  change dist I.cPlus Complex.I < 1 / 100 at hp
  rw [dist_eq_norm] at hm hp
  rw [he₁] at hclose₁
  rw [he₂] at hclose₂
  have hm' := (Complex.abs_im_le_norm (I.cMinus - -Complex.I)).trans hm.le
  have hp' := (Complex.abs_im_le_norm (I.cPlus - Complex.I)).trans hp.le
  have hz₁ := (Complex.abs_im_le_norm (I.cMinus - A.zMinus)).trans hclose₁
  have hz₂ := (Complex.abs_im_le_norm (I.cPlus - A.zPlus)).trans hclose₂
  simp only [Complex.sub_im, Complex.neg_im, Complex.I_im] at hm' hp' hz₁ hz₂
  have hr := Real.sqrt_nonneg A.a
  simpa only [oppositeRectangle, mem_ofPred_eq, Complex.zero_re, abs_zero, Complex.zero_im] using
    (show (0 : ℝ) < 3 / 2 + 24 * Real.sqrt A.a - 4 * Real.sqrt A.a ∧
      A.zMinus.im - 20 * Real.sqrt A.a + 4 * Real.sqrt A.a < 0 ∧
      0 < A.zPlus.im + 20 * Real.sqrt A.a - 4 * Real.sqrt A.a from
      ⟨by linarith, by linarith [(abs_le.mp hm').2, (abs_le.mp hz₁).1],
        by linarith [(abs_le.mp hp').1, (abs_le.mp hz₂).2]⟩)

set_option maxHeartbeats 800000 in
theorem earliest_opposite_return : earliest_opposite_return_type := by
  classical
  refine ⟨1 / 10^24, by norm_num, ?_⟩
  intro d f μ ν I A s b₁ hI hA hδ hs hb₁ hb₂
  dsimp only
  intro hS
  let r := Real.sqrt A.a
  let U := oppositeChartDomain I A
  let P := oppositeChart I A
  have hzero₄ := zero_in_trim hI hA (hδ.trans (by norm_num))
  have hP := opposite_chart_univalent I A hI.1 hA.2.2.2.2.2.2.2.1
  rcases hA with ⟨ha, haa, hab, _, hsign, ht, _, _, _, _, _, _, _, _, hT, _⟩
  have hr : 0 < r := Real.sqrt_pos.2 ha
  have haδ := haa.trans hδ
  have ha1 : A.a ≤ 1 := by linarith
  have hr2 : r ^ 2 = A.a := Real.sq_sqrt ha.le
  have hrδ : r ≤ 1 / 10^12 := by
    by_contra! h
    nlinarith [sq_nonneg (r - 1 / 10^12)]
  have hmargin : (400000000 + 800000001 : ℝ) * (3 * A.a) ≤ r := by
    have h : 3600000003 * r ≤ 1 := by linarith
    nlinarith [mul_le_mul_of_nonneg_right h hr.le]
  have hγ : 0 < oppositeReturnGamma := by norm_num [oppositeReturnGamma]
  have hγ₁ : oppositeReturnGamma ≤ 1 := by norm_num [oppositeReturnGamma]
  have herrpow : A.a ^ 6 ≤ A.a ^ 2 := pow_le_pow_of_le_one ha.le ha1 (by decide)
  have herror : (400000000 : ℝ) * (2 * A.a^6) ≤ oppositeReturnGamma * A.a / 4 := by
    have hh : (800000000 : ℝ) * A.a ≤ oppositeReturnGamma / 4 := by
      norm_num [oppositeReturnGamma] at *
      linarith
    nlinarith [mul_le_mul_of_nonneg_right hh ha.le]
  obtain ⟨m, k, hmpos, hmN, hkN, happrox⟩ := bounded_approximation A.a b₁ ha hb₁ hb₂
  have hmR : (m : ℝ) ≤ 400000000 := by exact_mod_cast hmN
  have hkR : (k : ℝ) ≤ 800000001 := by exact_mod_cast hkN
  let L := 3 * A.a
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hmk : 0 ≤ r - (m : ℝ) * L - (k : ℝ) * L := by
    linarith [mul_le_mul_of_nonneg_right hmR hL, mul_le_mul_of_nonneg_right hkR hL]
  have hmtrim : 0 ≤ r - (m : ℝ) * L := by linarith [mul_nonneg (show (0 : ℝ) ≤ (k : ℝ) by positivity) hL]
  let T := ((A.sign * A.a : ℝ) : ℂ)
  let B := (-(A.sign * b₁ : ℝ) : ℂ)
  have hsign' : |A.sign| = 1 := by rcases hsign with h | h <;> simp [h]
  have hTb : ‖T‖ + 0 ≤ L := by
    dsimp [T, L]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, hsign', abs_of_pos ha]
    linarith
  have hSb : ‖B‖ + 2 * A.a ^ 6 ≤ L := by
    dsimp [B, L]
    rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_mul, hsign',
      abs_of_pos (lt_of_lt_of_le ha hb₁)]
    have hhalf : A.a ≤ 1 / 2 := by linarith
    nlinarith [mul_le_mul_of_nonneg_right hhalf ha.le]
  have hnearT : ChartPowerNearTranslation f A.exactTime U P
      (oppositeRectangle A (-(6 * A.b + 4 * r))) T 0 := by
    refine ⟨hT.1, ?_⟩
    intro z hz
    exact ⟨z + T, hT.2.1 hz, hT.2.2 z hz, by simp⟩
  have hnegT : -(6 * A.b + 4 * r) ≤ 0 := by linarith
  have hnegS : -(A.b + r) ≤ 0 := by linarith
  have hU : oppositeRectangle A 0 ⊆ U := (rect_antitone A hnegT).trans hT.1
  have hzero := rect_antitone A (by linarith : r ≤ 4 * r) hzero₄
  have hdisp : ‖(k : ℂ) * T + (m : ℂ) * B‖ ≤ oppositeReturnGamma * A.a / 4 := by
    have hscaled : |(m : ℝ) * b₁ - k * A.a| ≤ oppositeReturnGamma / 4 * A.a := calc
      |(m : ℝ) * b₁ - k * A.a| = |((m : ℝ) * (b₁ / A.a) - k) * A.a| := by
        field_simp
      _ = |(m : ℝ) * (b₁ / A.a) - k| * A.a := by rw [abs_mul, abs_of_pos ha]
      _ ≤ _ := mul_le_mul_of_nonneg_right happrox ha.le
    have he : (k : ℂ) * T + (m : ℂ) * B =
        ((A.sign * (-((m : ℝ) * b₁ - k * A.a)) : ℝ) : ℂ) := by
      simp only [T, B, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_neg,
        Complex.ofReal_natCast]
      ring
    rw [he, Complex.norm_real, Real.norm_eq_abs, abs_mul, hsign', one_mul, abs_neg]
    linarith
  let q := k * A.exactTime + m * s
  have hq : 0 < q := by dsimp [q]; positivity
  let E := oppositeReturnGamma * A.a / 2
  have hnear : ChartPowerNearTranslation f q U P (oppositeRectangle A r) 0 E := by
    refine ⟨(rect_antitone A hr.le).trans hU, ?_⟩
    intro z hz
    obtain ⟨y, hy, hey, hyE⟩ :=
      repeat_step hS hL hSb m (hnegS.trans hmtrim) hz
    obtain ⟨w, hw, hew, hwE⟩ :=
      repeat_step hnearT hL hTb k (hnegT.trans hmk) hy
    refine ⟨w, hU (rect_antitone A hmk hw), ?_, ?_⟩
    · dsimp only [q]
      rw [iterate_add_apply, hey, hew]
    · have he0 : w - y - (k : ℂ) * T = 0 := norm_le_zero_iff.mp (by simpa using hwE)
      have he : w - z - (0 : ℂ) =
          (y - z - (m : ℂ) * B) + ((k : ℂ) * T + (m : ℂ) * B) := by
        linear_combination he0
      rw [he]
      calc
        _ ≤ ‖y - z - (m : ℂ) * B‖ + ‖(k : ℂ) * T + (m : ℂ) * B‖ := norm_add_le _ _
        _ ≤ E := by
          dsimp [E]
          have hmE := mul_le_mul_of_nonneg_right hmR (show 0 ≤ 2 * A.a ^ 6 by positivity)
          linarith
  let M := LimitSpec.chartInverse U P ∘ (ratIterate f q ∘ P)
  have hM (z : ℂ) (hz : z ∈ oppositeRectangle A r) :
      M z ∈ U ∧ ratIterate f q (P z) = P (M z) ∧ ‖M z - z‖ ≤ E := by
    obtain ⟨w, hw, he, hb⟩ := hnear.2 z hz
    have he' : M z = w := by
      change Function.invFunOn P U (ratIterate f q (P z)) = w
      rw [he]
      exact hP.2.leftInvOn_invFunOn hw
    exact ⟨he' ▸ hw, by rw [he']; exact he, by simpa [he'] using hb⟩
  have hPsmall : ∀ t, r ≤ t → DiskSpec.PlaneSphereHolomorphicOn (oppositeRectangle A t) P := by
    intro t ht'
    exact ⟨rect_open A t, fun z hz => hP.1.2 z (hnear.1 (rect_antitone A ht' hz))⟩
  have hMh : DiskSpec.HolomorphicOn (oppositeRectangle A r) M :=
    coord_return_holomorphic hP (rat_prefix_holomorphic f q (hPsmall r le_rfl))
      (fun z hz => (hM z hz).1) (fun z hz => (hM z hz).2.1)
  have hE : E < r := by
    have haR : A.a ≤ r := by linarith
    have hγa := mul_le_mul_of_nonneg_right hγ₁ ha.le
    dsimp [E]
    linarith
  have hi := cauchy_univalent hr hE hMh (fun z hz => (hM z hz).2.2)
  have hr' : r ≤ 2 * r := by linarith
  have hqinj : InjOn (ratIterate f q ∘ P) (oppositeRectangle A (2 * r)) := by
    intro x hx y hy he
    have hx' := hM x (rect_antitone A hr' hx)
    have hy' := hM y (rect_antitone A hr' hy)
    exact hi hx hy (hP.2 hx'.1 hy'.1 (hx'.2.1.symm.trans (he.trans hy'.2.1)))
  have hpref : ∀ l ≤ q, PlaneSphereUnivalentOn (oppositeRectangle A (2 * r))
      (ratIterate f l ∘ P) := by
    intro l hl
    refine ⟨rat_prefix_holomorphic f l (hPsmall _ hr'), ?_⟩
    intro x hx y hy he
    apply hqinj hx hy
    change ratIterate f q (P x) = ratIterate f q (P y)
    rw [← Nat.sub_add_cancel hl, iterate_add_apply, iterate_add_apply]
    exact congrArg (ratIterate f (q - l)) he
  have hhit : q ∈ smallReturnTimes f U P A.a q := by
    refine ⟨hq, le_rfl, hnear.1 hzero, M 0, ⟨?_, (hM 0 hzero).1⟩, (hM 0 hzero).2.1.symm⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    have h := (hM 0 hzero).2.2
    have hpos := mul_nonneg hγ.le ha.le
    dsimp [E] at h
    linarith
  let hex : ∃ p, p ∈ smallReturnTimes f U P A.a q := ⟨q, hhit⟩
  exact ⟨q, Nat.find hex, hq, hnear, hpref, critical_omission f hpref,
    Nat.find_spec hex, fun _ h => Nat.find_min' hex h⟩

end YeChenII

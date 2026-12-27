import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiSectors
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiDiscreteAffine
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch06.DiskAutomorphisms
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Convex.Contractible

import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiAction
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiInnerDisk
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiReflection
noncomputable section

namespace YeChenII
open Set Filter Metric D12Complex HiSectorsSpec HiActionSpec HiDiscreteAffineSpec
open scoped Topology
open D12Complex.HalfplaneAutomorphisms (pair_comp pair_symm)

local notation "D" => DiskSpec.unitDisk
local notation "H" => upperHalfPlane

private def affinePerm (a : ℝ) (b : ℂ) (ha : a ≠ 0) : Equiv.Perm ℂ where
  toFun z := (a : ℂ) * z + b
  invFun z := (a : ℂ)⁻¹ * (z - b)
  left_inv z := by
    have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
    change (a : ℂ)⁻¹ * ((a : ℂ) * z + b - b) = z
    rw [add_sub_cancel_right, ← mul_assoc, inv_mul_cancel₀ ha', one_mul]
  right_inv z := by
    have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
    change (a : ℂ) * ((a : ℂ)⁻¹ * (z - b)) + b = z
    rw [← mul_assoc, mul_inv_cancel₀ ha', one_mul, sub_add_cancel]

private def coefficientGroup (Γ : Set (ℝ × ℂ))
    (hi : (1, 0) ∈ Γ)
    (hm : ∀ p ∈ Γ, ∀ q ∈ Γ, (p.1 * q.1, (p.1 : ℂ) * q.2 + p.2) ∈ Γ)
    (hv : ∀ p ∈ Γ, (p.1⁻¹, -(p.1 : ℂ)⁻¹ * p.2) ∈ Γ) : AffinePermGroup where
  carrier := {g | ∃ p ∈ Γ, ∀ z, g z = (p.1 : ℂ) * z + p.2}
  one_mem' := ⟨(1, 0), hi, by simp⟩
  mul_mem' := by
    rintro g k ⟨p, hp, hg⟩ ⟨q, hq, hk⟩
    refine ⟨_, hm p hp q hq, fun z => ?_⟩
    change g (k z) = _
    rw [hg, hk, Complex.ofReal_mul]
    ring
  inv_mem' := by
    rintro g ⟨p, hp, hg⟩
    refine ⟨_, hv p hp, fun z => ?_⟩
    have h := hg (g⁻¹ z)
    rw [show g (g⁻¹ z) = z from g.apply_symm_apply z] at h
    have ha : (p.1 : ℂ) ≠ 0 := by
      intro he
      have hz : g 0 = g 1 := by simp [hg, he]
      exact zero_ne_one (g.injective hz)
    rw [Complex.ofReal_inv]
    field_simp
    linear_combination -h

private lemma domain_of_pair {U : Set ℂ} {ψ φ : ℂ → ℂ}
    (h : BiholomorphicPair D U ψ φ) :
    DiskSpec.IsDomain U ∧ IsSimplyConnected U ∧ U ≠ univ := by
  rcases h with ⟨hψ, hφ, hm, hn, hl, hr⟩
  have e : D ≃ₜ U :=
    { toEquiv := ⟨fun z => ⟨ψ z, hm z.property⟩, fun z => ⟨φ z, hn z.property⟩,
        fun z => Subtype.ext (hl z.property), fun z => Subtype.ext (hr z.property)⟩
      continuous_toFun := (continuousOn_iff_continuous_domRestrict.mp
        (fun z hz => (hψ.2 z hz).continuousAt.continuousWithinAt)).subtype_mk _
      continuous_invFun := (continuousOn_iff_continuous_domRestrict.mp
        (fun z hz => (hφ.2 z hz).continuousAt.continuousWithinAt)).subtype_mk _ }
  have hc : Convex ℝ D := convex_ball _ _
  have : ContractibleSpace D := hc.contractibleSpace ⟨0, by simp [DiskSpec.unitDisk, DiskSpec.disk]⟩
  have hs : IsSimplyConnected U := e.symm.toHomotopyEquiv.simplyConnectedSpace
  refine ⟨⟨hs.nonempty, hφ.1, hs.isPathConnected.isConnected.isPreconnected⟩, hs, ?_⟩
  rintro rfl
  have hd : Differentiable ℂ φ := fun z => hφ.2 z (mem_univ z)
  have hb : Bornology.IsBounded (range φ) :=
    (isBounded_ball (x := (0 : ℂ)) (r := 1)).subset (by rintro _ ⟨z, rfl⟩; exact hn (mem_univ z))
  have he := (show LeftInvOn ψ φ univ from hr).injOn (mem_univ (0 : ℂ)) (mem_univ (1 : ℂ))
    (hd.apply_eq_apply_of_bounded hb 0 1)
  exact zero_ne_one he

open private circle_mem from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiReflection
open private diskPhi_boundary from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiInnerDisk
open private disk_cayley from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.ClCentralizer

private lemma sector_subset_ball {ξ : ℂ} {ε : ℝ} (hε : 0 < ε) :
    ∃ r δ : ℝ, 0 < r ∧ r < 1 ∧ 0 < δ ∧ δ < 1 ∧
      annularSector ξ r δ ⊆ ball ξ ε := by
  let δ := min (ε / 2) (1 / 2)
  have hd : 0 < δ := lt_min (by positivity) (by norm_num)
  have hd' : δ ≤ 1 / 2 := min_le_right ..
  refine ⟨1 - δ, δ, by linarith, by linarith, hd, by linarith, ?_⟩
  intro z hz
  rcases hz with ⟨hlo, hhi, hang⟩
  have hzpos : 0 < ‖z‖ := by linarith
  have he : dist z ((‖z‖⁻¹ : ℝ) • z) = 1 - ‖z‖ := by
    have hcoef : 1 ≤ ‖z‖⁻¹ := (le_inv_comm₀ (by norm_num) hzpos).mpr (by simpa using hhi.le)
    have heq : z - (‖z‖⁻¹ : ℝ) • z = (1 - ‖z‖⁻¹) • z := by rw [sub_smul, one_smul]
    rw [dist_eq_norm, heq, norm_smul, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hcoef)]
    field_simp
    ring
  apply mem_ball.mpr
  have ht := dist_triangle z ((‖z‖⁻¹ : ℝ) • z) ξ
  have hb : δ ≤ ε / 2 := min_le_left ..
  linarith

private lemma disk_fraction_denominator {a z : ℂ} (ha : a ∈ D) (hz : ‖z‖ ≤ 1) :
    1 - star a * z ≠ 0 := by
  intro he
  have he' := congrArg norm (sub_eq_zero.mp he)
  rw [norm_one, norm_mul, norm_star] at he'
  have ha' : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  nlinarith [mul_nonneg (norm_nonneg a) (sub_nonneg.mpr hz)]

private lemma disk_coordinate_extension {P Pi ψ φ : ℂ → ℂ} {U : Set ℂ}
    (hP : BiholomorphicPair U H P Pi) (hψ : BiholomorphicPair D U ψ φ) :
    ∃ q : ℂ → ℂ, EqOn (P ∘ ψ) (cayleyInverse ∘ q) D ∧
      (∀ ξ, ‖ξ‖ = 1 → ‖q ξ‖ = 1 ∧ ContinuousAt q ξ) ∧
      InjOn q {ξ | ‖ξ‖ = 1} := by
  have hc := disk_cayley
  have h := pair_comp (pair_comp hψ hP) hc
  have hclass := DiskAutomorphisms.classification
  change ∀ f, IsBiholomorphism D D f →
    ∃! p : ℂ × ℂ, p.1 ∈ D ∧ ‖p.2‖ = 1 ∧ EqOn f (fun z => p.2 * DiskPhi p.1 z) D at hclass
  obtain ⟨⟨a, c⟩, ⟨ha, hcn, he⟩, _⟩ := hclass _ ⟨_, h⟩
  let q := fun z => c * DiskPhi a z
  refine ⟨q, ?_, ?_, ?_⟩
  · intro z hz
    change P (ψ z) = cayleyInverse (q z)
    have hez : cayley (P (ψ z)) = q z := he hz
    rw [← hez]
    exact (hc.2.2.2.2.1 (hP.2.2.1 (hψ.2.2.1 hz))).symm
  · intro ξ hξ
    obtain ⟨hcont, hnorm⟩ := diskPhi_boundary ha hξ
    refine ⟨?_, continuousAt_const.mul hcont⟩
    change ‖c * DiskPhi a ξ‖ = 1
    rw [norm_mul, hcn, hnorm, one_mul]
  · intro x hx y hy hxy
    change ‖x‖ = 1 at hx
    change ‖y‖ = 1 at hy
    have hc0 : c ≠ 0 := by rintro rfl; simp at hcn
    have hxy' : DiskPhi a x = DiskPhi a y := mul_left_cancel₀ hc0 hxy
    rw [DiskPhi, DiskPhi, div_eq_div_iff (disk_fraction_denominator ha hx.le)
      (disk_fraction_denominator ha hy.le)] at hxy'
    have hfactor : (x - y) * (1 - star a * a) = 0 := by linear_combination hxy'
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_right
      (disk_fraction_denominator ha (mem_ball_zero_iff.mp ha).le))

private lemma cayley_real_ne_zero {w : ℂ} (hw : ‖w‖ = 1) (h₁ : w ≠ 1) (h₂ : w ≠ -1) :
    (cayleyInverse w).re ≠ 0 := by
  have hd : Complex.normSq (1 - w) ≠ 0 :=
    (Complex.normSq_pos.mpr (sub_ne_zero.mpr h₁.symm)).ne'
  intro h
  unfold cayleyInverse at h
  rw [Complex.div_re, ← add_div] at h
  have hn := (div_eq_zero_iff.mp h).resolve_right hd
  simp only [Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.add_re,
    Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im] at hn
  have hi : w.im = 0 := by nlinarith
  have he : ‖w‖ ^ 2 = 1 := by simp [hw]
  rw [Complex.sq_norm, Complex.normSq_apply, hi] at he
  rcases mul_eq_zero.mp (show (w.re - 1) * (w.re + 1) = 0 by nlinarith) with hp | hm
  · exact h₁ (Complex.ext (by simpa using sub_eq_zero.mp hp) (by simpa using hi))
  · exact h₂ (Complex.ext (by simp only [Complex.neg_re, Complex.one_re]; linarith) (by simpa using hi))

/-- Omit the preimages of the endpoints of the half-plane model. -/
private lemma halfplane_boundary_extension {P Pi ψ φ : ℂ → ℂ} {U : Set ℂ}
    (hP : BiholomorphicPair U H P Pi) (hψ : BiholomorphicPair D U ψ φ) :
    ∃ e₁ e₂ : ℂ, ∃ Q : ℂ → ℂ, EqOn (P ∘ ψ) Q D ∧
      ∀ ξ ∈ DiskSpec.unitCircle, ξ ≠ e₁ → ξ ≠ e₂ →
        ContinuousAt Q ξ ∧ (Q ξ).re ≠ 0 := by
  classical
  obtain ⟨q, he, hc, hi⟩ := disk_coordinate_extension hP hψ
  have avoid (w : ℂ) : ∃ e : ℂ, ∀ ξ, ‖ξ‖ = 1 → ξ ≠ e → q ξ ≠ w := by
    by_cases hex : ∃ ξ, ‖ξ‖ = 1 ∧ q ξ = w
    · obtain ⟨e, he, heq⟩ := hex
      exact ⟨e, fun ξ hξ hne h => hne (hi hξ he (h.trans heq.symm))⟩
    · exact ⟨0, fun ξ hξ _ h => hex ⟨ξ, hξ, h⟩⟩
  obtain ⟨e₁, h₁⟩ := avoid 1
  obtain ⟨e₂, h₂⟩ := avoid (-1)
  refine ⟨e₁, e₂, cayleyInverse ∘ q, he, fun ξ hξ hn₁ hn₂ => ?_⟩
  have hξn := circle_mem.mp hξ
  have hq₁ := h₁ ξ hξn hn₁
  have hq₂ := h₂ ξ hξn hn₂
  obtain ⟨hn, hcont⟩ := hc ξ hξn
  refine ⟨?_, ?_⟩
  · apply ContinuousAt.comp (f := q) (g := cayleyInverse) _ hcont
    unfold cayleyInverse
    exact (continuousAt_const.mul (continuousAt_const.add continuousAt_id)).div
      (continuousAt_const.sub continuousAt_id) (sub_ne_zero.mpr hq₁.symm)
  · exact cayley_real_ne_zero hn hq₁ hq₂


private def separatesOrbits (Γ : AffinePermGroup) (ψ : ℂ → ℂ)
    (ξ : ℂ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ D ∩ ball ξ ε, ∀ y ∈ D ∩ ball ξ ε,
    ∀ g ∈ Γ, g (ψ x) = ψ y → g = 1

open private pair_forward pair_inverse pair_left pair_right biholo_conjugate
  conjugateMap conjugate_restrict
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.ClCentralizer
open private fixedPointFree_normalForm_in_chart halfPlane_translation_not_reversed
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiHalfplane
open private YeChenII.slope slope_mul slope_of slope_one affine_formula affine_biholo
  halfTurn_sq halfTurn_formula translation_free translations_commute
  translation_conjugate chartFlow
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiDiscreteAffine

private lemma comm_or_reverse {U : Set ℂ} {Γ : AffinePermGroup}
    (h : IsDiscreteRealAffineGroupOn U Γ) {t : Equiv.Perm ℂ} (ht : t ∈ Γ)
    (hs : YeChenII.slope t ≠ -1) (g : Equiv.Perm ℂ) (hg : g ∈ Γ) :
    g * t = t * g ∨ t * g * t = g := by
  by_cases heq : g * t = t * g
  · exact Or.inl heq
  let k := g * t * (t * g)⁻¹
  have hk : k ∈ Γ := Γ.mul_mem (Γ.mul_mem hg ht) (Γ.inv_mem (Γ.mul_mem ht hg))
  have hk₁ : k ≠ 1 := fun he => heq (mul_inv_eq_one.mp he)
  have hsk : YeChenII.slope k = 1 := by
    unfold k
    rw [slope_mul h (Γ.mul_mem hg ht) (Γ.inv_mem (Γ.mul_mem ht hg)),
      show YeChenII.slope (g * t) = YeChenII.slope (t * g) by rw [slope_mul h hg ht, slope_mul h ht hg, mul_comm],
      ← slope_mul h (Γ.mul_mem ht hg) (Γ.inv_mem (Γ.mul_mem ht hg)),
      mul_inv_cancel, slope_one]
  let L := {r : ℝ | ∃ q ∈ Γ, q ≠ 1 ∧ YeChenII.slope q = 1 ∧ r = ‖q 0‖}
  have hL : L.Nonempty := ⟨_, k, hk, hk₁, hsk, rfl⟩
  obtain ⟨ε, hε, gap⟩ := h.isolated
  have hl : ε ∈ lowerBounds L := by
    rintro _ ⟨q, hq, hn, hq₁, rfl⟩
    by_contra! hlt
    exact hn (gap q hq _ _ (affine_formula h hq) (by simpa [hq₁] using hlt))
  have hd : 0 < sInf L := hε.trans_le (le_csInf hL hl)
  have prod (v : Equiv.Perm ℂ) (hv : v ∈ Γ) : |YeChenII.slope v| * |YeChenII.slope v⁻¹| = 1 := by
    rw [← abs_mul, ← slope_mul h hv (Γ.inv_mem hv), mul_inv_cancel, slope_one, abs_one]
  have large (v : Equiv.Perm ℂ) (hv : v ∈ Γ) : 1 ≤ |YeChenII.slope v| := by
    have hpos : 0 < |YeChenII.slope v| := by
      refine lt_of_le_of_ne (abs_nonneg _) ?_
      intro he
      have hm := prod v hv
      rw [← he, zero_mul] at hm
      exact zero_ne_one hm
    have hdiv : sInf L / |YeChenII.slope v| ≤ sInf L := by
      apply le_csInf hL
      rintro _ ⟨q, hq, hn, hq₁, rfl⟩
      have hq' : v * q * v⁻¹ ≠ 1 := by
        intro he
        exact hn (by simpa [mul_assoc] using congrArg (fun x : Equiv.Perm ℂ => v⁻¹ * x * v) he)
      have ht' := translation_conjugate h hv hq hq₁
      have hmem : ‖(v * q * v⁻¹) 0‖ ∈ L := by
        refine ⟨_, Γ.mul_mem (Γ.mul_mem hv hq) (Γ.inv_mem hv), hq', ?_, rfl⟩
        exact slope_of (g := v * q * v⁻¹) (a := 1) (b := (YeChenII.slope v : ℂ) * q 0)
          (fun z => by simpa using ht' z)
      apply (div_le_iff₀ hpos).mpr
      simpa [ht' 0, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm] using
        (csInf_le (show BddBelow L from ⟨ε, hl⟩) hmem)
    have hmul : sInf L * 1 ≤ sInf L * |YeChenII.slope v| := by
      simpa only [mul_one] using (div_le_iff₀ hpos).mp hdiv
    exact le_of_mul_le_mul_left hmul hd
  have sign (v : Equiv.Perm ℂ) (hv : v ∈ Γ) : YeChenII.slope v = 1 ∨ YeChenII.slope v = -1 := by
    have hprod := prod v hv
    have hu : |YeChenII.slope v| = 1 :=
      le_antisymm ((le_mul_of_one_le_right (abs_nonneg _) (large _ (Γ.inv_mem hv))).trans
        hprod.le) (large v hv)
    exact abs_eq_abs.mp (hu.trans (show (1 : ℝ) = |(1 : ℝ)| by simp))
  have ht₁ := (sign t ht).resolve_right hs
  rcases sign g hg with he | he
  · exact Or.inl (translations_commute h hg ht he ht₁)
  right
  have htg := halfTurn_sq (halfTurn_formula h (Γ.mul_mem ht hg)
    (by rw [slope_mul h ht hg, ht₁, he, one_mul]))
  have heq : (t * g * t) * g = g * g := by
    rw [mul_assoc (t * g) t g, htg, halfTurn_sq (halfTurn_formula h hg he)]
  exact mul_right_cancel heq

private lemma chart_intertwining {U : Set ℂ} {Γ : AffinePermGroup}
    {A Ai R S : ℂ → ℂ} {t g : Equiv.Perm ℂ}
    (hA : BiholomorphicPair U H A Ai) (h : IsDiscreteRealAffineGroupOn U Γ)
    (ht : t ∈ Γ) (hs : YeChenII.slope t ≠ -1) (hg : g ∈ Γ)
    (hR : EqOn (A ∘ t) (R ∘ A) U) (hSR : Function.LeftInverse S R) :
    (g * t = t * g ∧ EqOn (conjugateMap A Ai g ∘ R) (R ∘ conjugateMap A Ai g) H) ∨
    (t * g * t = g ∧ EqOn (conjugateMap A Ai g ∘ R) (S ∘ conjugateMap A Ai g) H) := by
  have eval (w : ℂ) (hw : w ∈ H) :
      conjugateMap A Ai g (R w) = A (g (t (Ai w))) := by
    have hz := pair_inverse hA hw
    have hr : A (t (Ai w)) = R (A (Ai w)) := hR hz
    rw [pair_right hA hw] at hr
    rw [← hr, conjugate_restrict hA (h.preserves _ ht hz)]
  rcases comm_or_reverse h ht hs g hg with hc | hr
  · refine Or.inl ⟨hc, fun w hw => ?_⟩
    have he : g (t (Ai w)) = t (g (Ai w)) :=
      congrArg (fun v : Equiv.Perm ℂ => v (Ai w)) hc
    change conjugateMap A Ai g (R w) = R (A (g (Ai w)))
    rw [eval w hw, he]
    exact hR (h.preserves _ hg (pair_inverse hA hw))
  · refine Or.inr ⟨hr, fun w hw => ?_⟩
    have he : t (g (t (Ai w))) = g (Ai w) :=
      congrArg (fun v : Equiv.Perm ℂ => v (Ai w)) hr
    have eq : A (t (g (t (Ai w)))) = R (A (g (t (Ai w)))) :=
      hR (h.preserves _ hg (h.preserves _ ht (pair_inverse hA hw)))
    rw [he] at eq
    change conjugateMap A Ai g (R w) = S (A (g (Ai w)))
    rw [eval w hw, eq, hSR]

private lemma signed_chart {U : Set ℂ} {Γ : AffinePermGroup} {ψ φ : ℂ → ℂ}
    (hψ : BiholomorphicPair D U ψ φ)
    (h : IsDiscreteRealAffineGroupOn U Γ) {t : Equiv.Perm ℂ} (ht : t ∈ Γ)
    (hs : YeChenII.slope t ≠ -1) (hf : ¬ ∃ z ∈ U, t z = z) :
    ∃ A Ai, BiholomorphicPair U H A Ai ∧ ∃ d : Bool, ∀ g ∈ Γ,
      (g * t = t * g ∧ ∃ s : ℝ, ∀ z ∈ U, A (g z) = chartFlow d s (A z)) ∨
      (t * g * t = g ∧ ∃ r : ℝ, 0 < r ∧ ∀ z ∈ U, A (g z) = -(r : ℂ) / A z) := by
  have hP := pair_comp (pair_symm hψ) (pair_symm disk_cayley)
  have hb (g : Equiv.Perm ℂ) (hg : g ∈ Γ) : IsBiholomorphism U U g :=
    ⟨_, affine_biholo hψ.2.1.1 h hg⟩
  obtain ⟨A, Ai, hA, hD | hT⟩ := fixedPointFree_normalForm_in_chart hP (hb t ht) hf
  · obtain ⟨a, ha, ha₁, hR⟩ := hD
    refine ⟨A, Ai, hA, true, fun g hg => ?_⟩
    have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    have hSR : Function.LeftInverse (fun z : ℂ => ((a⁻¹ : ℝ) : ℂ) * z)
        (fun z : ℂ => (a : ℂ) * z) := fun z => by simp [haC]
    have hG : IsBiholomorphism H H (conjugateMap A Ai g) := biholo_conjugate hA (hb g hg)
    rcases chart_intertwining (R := fun z : ℂ => (a : ℂ) * z) hA h ht hs hg hR hSR with ⟨hc, he⟩ | ⟨hr, he⟩
    · obtain ⟨s, hs', hscale⟩ := (halfPlane_dilation_centralizer a ha ha₁ _ hG).mp he
      refine Or.inl ⟨hc, Real.log s, fun z hz => ?_⟩
      have eq : conjugateMap A Ai g (A z) = (s : ℂ) * A z := hscale (pair_forward hA hz)
      rw [conjugate_restrict hA hz] at eq
      simpa [chartFlow, Real.exp_log hs'] using eq
    obtain ⟨r, hpos, heq⟩ := halfPlane_dilation_reverser a ha ha₁ _ hG he
    refine Or.inr ⟨hr, r, hpos, fun z hz => ?_⟩
    have eq : conjugateMap A Ai g (A z) = -(r : ℂ) / A z := heq (pair_forward hA hz)
    rwa [conjugate_restrict hA hz] at eq
  · obtain ⟨b, hb₀, hR⟩ := hT
    refine ⟨A, Ai, hA, false, fun g hg => ?_⟩
    have hSR : Function.LeftInverse (fun z : ℂ => z - (b : ℂ))
        (fun z : ℂ => z + (b : ℂ)) := fun z => add_sub_cancel_right z _
    have hG : IsBiholomorphism H H (conjugateMap A Ai g) := biholo_conjugate hA (hb g hg)
    rcases chart_intertwining (R := fun z : ℂ => z + (b : ℂ)) hA h ht hs hg hR hSR with ⟨hc, he⟩ | ⟨_, he⟩
    · obtain ⟨s, hshift⟩ := (halfPlane_translation_centralizer b hb₀ _ hG).mp he
      refine Or.inl ⟨hc, s, fun z hz => ?_⟩
      have eq : conjugateMap A Ai g (A z) = A z + (s : ℂ) := hshift (pair_forward hA hz)
      rw [conjugate_restrict hA hz] at eq
      simpa [chartFlow] using eq
    exact (halfPlane_translation_not_reversed b hb₀ hG he).elim

private lemma orbit_probe {U : Set ℂ} {Γ : AffinePermGroup}
    (h : IsDiscreteRealAffineGroupOn U Γ) {t : Equiv.Perm ℂ} (ht : t ∈ Γ)
    {p : ℂ} (hne : t p ≠ p) :
    ∀ᶠ w in 𝓝 p, ∀ g ∈ Γ, g * t = t * g → g p = w → g = 1 := by
  obtain ⟨ε, hε, hi⟩ := h.isolated
  let L (w : ℂ) := (t w - w) / (t p - p)
  let E (w : ℂ) := |(L w).re - 1| + ‖w - L w * p‖
  have htC : Continuous (t : ℂ → ℂ) := by
    obtain ⟨a, b, _, he⟩ := h.affine t ht
    rw [show (t : ℂ → ℂ) = fun z => (a : ℂ) * z + b from funext he]
    fun_prop
  have hL : L p = 1 := div_self (sub_ne_zero.mpr hne)
  have hE : E p = 0 := by simp [E, hL]
  have hc : Continuous E := by unfold E L; fun_prop
  have small : ∀ᶠ w in 𝓝 p, E w < ε :=
    (hc.continuousAt (x := p)).preimage_mem_nhds (Iio_mem_nhds (by rwa [hE]))
  filter_upwards [small] with w hw
  intro g hg comm he
  subst w
  obtain ⟨a, b, _, hf⟩ := h.affine g hg
  have eq : g (t p) = t (g p) := congrArg (fun v : Equiv.Perm ℂ => v p) comm
  have hs : L (g p) = (a : ℂ) := by
    change (t (g p) - g p) / (t p - p) = (a : ℂ)
    rw [div_eq_iff (sub_ne_zero.mpr hne), ← eq, hf (t p), hf p]
    ring
  change |(L (g p)).re - 1| + ‖g p - L (g p) * p‖ < ε at hw
  rw [hs, Complex.ofReal_re, hf p, add_sub_cancel_left] at hw
  exact hi g hg a b hf hw

private lemma probe_near {U : Set ℂ} {Γ : AffinePermGroup} {ψ A Ai Q : ℂ → ℂ}
    {t : Equiv.Perm ℂ} {d : Bool}
    (h : IsDiscreteRealAffineGroupOn U Γ) (ht : t ∈ Γ) (hf : ¬ ∃ z ∈ U, t z = z)
    (hψ : MapsTo ψ D U) (hA : BiholomorphicPair U H A Ai) (he : EqOn (A ∘ ψ) Q D)
    (law : ∀ g ∈ Γ,
      (g * t = t * g ∧ ∃ s : ℝ, ∀ z ∈ U, A (g z) = chartFlow d s (A z)) ∨
      (t * g * t = g ∧ ∃ r : ℝ, 0 < r ∧ ∀ z ∈ U, A (g z) = -(r : ℂ) / A z))
    {ξ : ℂ} (hc : ContinuousAt Q ξ) (hn : (Q ξ).re ≠ 0) : separatesOrbits Γ ψ ξ := by
  have hi : Complex.I ∈ H := by simp [upperHalfPlane]
  let p := Ai Complex.I
  have hp : p ∈ U := pair_inverse hA hi
  have hn' : Q ξ ≠ 0 := by intro e; simp [e] at hn
  let R (v : ℂ × ℂ) := if d then Q v.2 / Q v.1 * A p else A p + (Q v.2 - Q v.1)
  have hx : ContinuousAt (fun v : ℂ × ℂ => Q v.1) (ξ, ξ) :=
    hc.comp (x := (ξ, ξ)) (f := Prod.fst) continuous_fst.continuousAt
  have hy : ContinuousAt (fun v : ℂ × ℂ => Q v.2) (ξ, ξ) :=
    hc.comp (x := (ξ, ξ)) (f := Prod.snd) continuous_snd.continuousAt
  have hr : ContinuousAt R (ξ, ξ) := by
    by_cases hd : d = true
    · simp only [R, ite_eq_left hd]
      exact (hy.div hx hn').mul_const _
    · simp only [R, ite_eq_right hd]
      exact continuousAt_const.add (hy.sub hx)
  have hR : R (ξ, ξ) = A p := by by_cases hd : d = true <;> simp [R, hd, hn']
  have ha : ContinuousAt Ai (R (ξ, ξ)) := by
    rw [hR]
    exact (hA.2.1.2 _ (pair_forward hA hp)).continuousAt
  have htend : Tendsto (Ai ∘ R) (𝓝 (ξ, ξ)) (𝓝 p) := by
    have hcomp : Tendsto (Ai ∘ R) (𝓝 (ξ, ξ)) (𝓝 (Ai (R (ξ, ξ)))) := ha.tendsto.comp hr.tendsto
    rwa [hR, pair_left hA hp] at hcomp
  have hg := htend.eventually (orbit_probe h ht (p := p) (fun e => hf ⟨p, hp, e⟩))
  have hsign : ∀ᶠ v : ℂ × ℂ in 𝓝 (ξ, ξ), 0 < (Q v.1).re * (Q v.2).re :=
    ((Complex.continuous_re.continuousAt.comp hx).mul
      (Complex.continuous_re.continuousAt.comp hy)).preimage_mem_nhds
        (Ioi_mem_nhds (mul_self_pos.mpr hn))
  obtain ⟨ε, hε, hnear⟩ := Metric.mem_nhds_iff.mp (hg.and hsign)
  refine ⟨ε, hε, fun x hX y hY g hmem eq => ?_⟩
  have hv : (x, y) ∈ ball (ξ, ξ) ε := by
    rw [mem_ball, Prod.dist_eq]
    exact max_lt (mem_ball.mp hX.2) (mem_ball.mp hY.2)
  obtain ⟨hsmall, hpos⟩ := hnear hv
  change 0 < (Q x).re * (Q y).re at hpos
  have ex : A (ψ x) = Q x := he hX.1
  have ey : A (ψ y) = Q y := he hY.1
  rcases law g hmem with ⟨comm, s, hs⟩ | ⟨_, r, hr', hf'⟩
  · refine hsmall g hmem comm ?_
    have hsx := hs (ψ x) (hψ hX.1)
    rw [eq, ex, ey] at hsx
    have hqx : Q x ≠ 0 := by intro hx0; simp [hx0] at hpos
    have hRp : R (x, y) = A (g p) := by
      rw [hs p hp]
      dsimp only [R]
      rw [hsx]
      by_cases hd : d = true <;> simp [chartFlow, hd, hqx]
    change g p = Ai (R (x, y))
    rw [hRp, pair_left hA (h.preserves _ hmem hp)]
  · have hxy := hf' (ψ x) (hψ hX.1)
    rw [eq, ex, ey] at hxy
    have hnq : 0 < Complex.normSq (Q x) :=
      Complex.normSq_pos.mpr (by intro e; simp [e] at hpos)
    have hy' : (Q y).re = -(r * (Q x).re) / Complex.normSq (Q x) := by
      rw [hxy, Complex.div_re]
      simp [neg_mul]
    rw [hy', ← mul_div_assoc] at hpos
    have hle : (Q x).re * -(r * (Q x).re) ≤ 0 := by
      nlinarith [mul_nonneg hr'.le (sq_nonneg (Q x).re)]
    exact ((not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg hle hnq.le)) hpos).elim

private lemma one_map_sectors {U : Set ℂ} {Γ : AffinePermGroup} {ψ φ : ℂ → ℂ}
    (h : IsDiscreteRealAffineGroupOn U Γ) (hψ : BiholomorphicPair D U ψ φ)
    {s : Equiv.Perm ℂ} (hs : s ∈ Γ) (hs' : YeChenII.slope s = -1)
    (hall : ∀ g ∈ Γ, g = 1 ∨ g = s) :
    ∃ e₁ e₂ : ℂ, ∀ ξ ∈ DiskSpec.unitCircle, ξ ≠ e₁ → ξ ≠ e₂ →
      separatesOrbits Γ ψ ξ := by
  have hb := pair_comp (pair_comp hψ (affine_biholo hψ.2.1.1 h hs)) (pair_symm hψ)
  have hclass := DiskAutomorphisms.classification
  change ∀ f, IsBiholomorphism D D f →
    ∃! p : ℂ × ℂ, p.1 ∈ D ∧ ‖p.2‖ = 1 ∧ EqOn f (fun z => p.2 * DiskPhi p.1 z) D at hclass
  obtain ⟨⟨a, c⟩, ⟨ha, _, he⟩, _⟩ := hclass _ ⟨_, hb⟩
  let q := fun z => c * DiskPhi a z
  have hev (z : ℂ) (hz : z ∈ D) : φ (s (ψ z)) = q z := he hz
  have hn : ¬ (a = 0 ∧ c = 1) := by
    rintro ⟨rfl, rfl⟩
    have hfix (z : ℂ) (hz : z ∈ D) : 2 * (s 0 / 2) - ψ z = ψ z := by
      rw [← halfTurn_formula h hs hs' (ψ z)]
      apply hψ.2.2.2.2.2.injOn (h.preserves _ hs (hψ.2.2.1 hz)) (hψ.2.2.1 hz)
      rw [hev z hz, hψ.2.2.2.2.1 hz]
      simp [q, DiskPhi]
    have h₀ : (0 : ℂ) ∈ D := mem_ball_self zero_lt_one
    have h₁ : (1 / 2 : ℂ) ∈ D := by
      apply mem_ball_zero_iff.mpr
      change ‖(1 / 2 : ℂ)‖ < 1
      norm_num [norm_div]
    have eq : ψ 0 = ψ (1 / 2) := by
      linear_combination hfix _ h₁ / 2 - hfix _ h₀ / 2
    have := hψ.2.2.2.2.1.injOn h₀ h₁ eq
    norm_num at this
  let F := {x : ℂ | ‖x‖ = 1 ∧ q x = x}
  have diff {x y : ℂ} (hx : x ∈ F) (hy : y ∈ F) (hne : x ≠ y) :
      star a * (x + y) + c - 1 = 0 := by
    have root (u : ℂ) (hu : u ∈ F) : c * (u - a) = u * (1 - star a * u) := by
      have eq : c * DiskPhi a u = u := hu.2
      rw [DiskPhi, ← mul_div_assoc] at eq
      exact (div_eq_iff (disk_fraction_denominator ha hu.1.le)).mp eq
    exact (mul_eq_zero.mp (show (x - y) * (star a * (x + y) + c - 1) = 0 by
      linear_combination root x hx - root y hy)).resolve_left (sub_ne_zero.mpr hne)
  have two : ∃ x y : ℂ, ∀ u ∈ F, u = x ∨ u = y := by
    by_cases hex : ∃ x ∈ F, ∃ y ∈ F, x ≠ y
    · obtain ⟨x, hx, y, hy, hxy⟩ := hex
      refine ⟨x, y, fun u hu => ?_⟩
      by_contra! hne
      have hm : star a * (u - y) = 0 := by
        linear_combination diff hx hu hne.1.symm - diff hx hy hxy
      have h0 : a = 0 := by
        simpa using (mul_eq_zero.mp hm).resolve_right (sub_ne_zero.mpr hne.2)
      exact hn ⟨h0, by simpa [h0, sub_eq_zero] using diff hx hy hxy⟩
    by_cases hF : F.Nonempty
    · obtain ⟨x, hx⟩ := hF
      exact ⟨x, x, fun u hu => Or.inl (Classical.byContradiction fun hne => hex ⟨u, hu, x, hx, hne⟩)⟩
    exact ⟨0, 0, fun u hu => (hF ⟨u, hu⟩).elim⟩
  obtain ⟨e₁, e₂, htwo⟩ := two
  refine ⟨e₁, e₂, fun ξ hξ h₁ h₂ => ?_⟩
  have hξn := circle_mem.mp hξ
  have ne : q ξ ≠ ξ := fun hq => (htwo ξ ⟨hξn, hq⟩).elim h₁ h₂
  have hq : ContinuousAt q ξ := continuousAt_const.mul (diskPhi_boundary ha hξn).1
  have hevent : ∀ᶠ x in 𝓝 ξ, q x ∈ ball (q ξ) (dist (q ξ) ξ / 2) :=
    hq.preimage_mem_nhds (ball_mem_nhds _ (half_pos (dist_pos.mpr ne)))
  have hid : ∀ᶠ y in 𝓝 ξ, y ∈ ball ξ (dist (q ξ) ξ / 2) :=
    ball_mem_nhds ξ (half_pos (dist_pos.mpr ne))
  obtain ⟨ε, hε, heps⟩ := Metric.mem_nhds_iff.mp (hevent.and hid)
  refine ⟨ε, hε, fun x hx y hy g hg heq => ?_⟩
  rcases hall g hg with hident | hgs
  · exact hident
  have eq : q x = y := by rw [← hev x hx.1, ← hgs, heq, hψ.2.2.2.2.1 hy.1]
  have h1 := mem_ball.mp (heps hx.2).1
  have h2 := mem_ball.mp (heps hy.2).2
  rw [eq, dist_comm] at h1
  exfalso
  linarith [dist_triangle (q ξ) y ξ]

private lemma classification_sectors {U : Set ℂ} {Γ : AffinePermGroup} {ψ φ : ℂ → ℂ}
    (h : IsDiscreteRealAffineGroupOn U Γ) (hψ : BiholomorphicPair D U ψ φ)
    (fixed_abs : ∀ g ∈ Γ, ∀ z ∈ U, g z = z → |YeChenII.slope g| = 1) :
    ∃ e₁ e₂ : ℂ, ∀ ξ ∈ DiskSpec.unitCircle, ξ ≠ e₁ → ξ ≠ e₂ →
      separatesOrbits Γ ψ ξ := by
  by_cases axis : ∃ t ∈ Γ, YeChenII.slope t ≠ -1 ∧ t ≠ 1
  · obtain ⟨t, ht, hs, ht₁⟩ := axis
    have hf : ¬ ∃ z ∈ U, t z = z := by
      rintro ⟨z, hz, he⟩
      have hu := fixed_abs t ht z hz he
      have ht' := (abs_eq_abs.mp
        (hu.trans (show (1 : ℝ) = |(1 : ℝ)| by simp))).resolve_right hs
      exact translation_free h ht ht' ht₁ ⟨z, hz, he⟩
    obtain ⟨A, Ai, hA, d, law⟩ := signed_chart hψ h ht hs hf
    obtain ⟨e₁, e₂, Q, he, hQ⟩ := halfplane_boundary_extension hA hψ
    refine ⟨e₁, e₂, fun ξ hξ h₁ h₂ => ?_⟩
    obtain ⟨hc, hn⟩ := hQ ξ hξ h₁ h₂
    exact probe_near h ht hf hψ.2.2.1 hA he law hc hn
  have neg (g : Equiv.Perm ℂ) (hg : g ∈ Γ) (hne : g ≠ 1) : YeChenII.slope g = -1 := by
    by_contra he
    exact axis ⟨g, hg, he, hne⟩
  by_cases hn : ∃ s ∈ Γ, s ≠ 1
  · obtain ⟨s, hs, hs₁⟩ := hn
    have hs' := neg s hs hs₁
    have hcases (g : Equiv.Perm ℂ) (hg : g ∈ Γ) : g = 1 ∨ g = s := by
      by_cases he : g = 1
      · exact Or.inl he
      right
      have hgs : g * s = 1 := by
        by_contra ne
        have eq := neg _ (Γ.mul_mem hg hs) ne
        rw [slope_mul h hg hs, neg g hg he, hs'] at eq
        norm_num at eq
      exact mul_right_cancel (hgs.trans (halfTurn_sq (halfTurn_formula h hs hs')).symm)
    exact one_map_sectors h hψ hs hs' hcases
  exact ⟨0, 0, fun _ _ _ _ => ⟨1, zero_lt_one, fun _ _ _ _ g hg _ =>
    Classical.byContradiction fun ne => hn ⟨g, hg, ne⟩⟩⟩


private lemma coefficientGroup_discrete {U : Set ℂ} {F : ℂ → ℂ}
    {Γ : Set (ℝ × ℂ)} (hΓ : Γ = affineFiberGroup_value U F)
    (hi : (1, 0) ∈ Γ)
    (hm : ∀ p ∈ Γ, ∀ q ∈ Γ, (p.1 * q.1, (p.1 : ℂ) * q.2 + p.2) ∈ Γ)
    (hv : ∀ p ∈ Γ, (p.1⁻¹, -(p.1 : ℂ)⁻¹ * p.2) ∈ Γ)
    (hd : IsDiscrete Γ) :
    IsDiscreteRealAffineGroupOn U (coefficientGroup Γ hi hm hv) := by
  have coeff (g : Equiv.Perm ℂ) (hg : g ∈ coefficientGroup Γ hi hm hv) :
      ∃ p ∈ Γ, ∀ z, g z = (p.1 : ℂ) * z + p.2 := hg
  have props (p : ℝ × ℂ) (hp : p ∈ Γ) :
      p.1 ≠ 0 ∧ (fun z : ℂ => (p.1 : ℂ) * z + p.2) '' U = U ∧
      EqOn F (fun z => F ((p.1 : ℂ) * z + p.2)) U := show p ∈ affineFiberGroup_value U F from hΓ ▸ hp
  constructor
  · intro g hg z hz
    obtain ⟨p, hp, he⟩ := coeff g hg
    rw [he, ← (props p hp).2.1]
    exact mem_image_of_mem _ hz
  · intro g hg
    obtain ⟨p, hp, he⟩ := coeff g hg
    exact ⟨p.1, p.2, (props p hp).1, he⟩
  · obtain ⟨W, hW, hWΓ⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp hd _ hi
    have hmem : ((1, 0) : ℝ × ℂ) ∈ W := by
      have : ((1, 0) : ℝ × ℂ) ∈ W ∩ Γ := hWΓ ▸ mem_singleton _
      exact this.1
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp (hW.mem_nhds hmem)
    refine ⟨ε, hε, fun g hg a b he hsmall => ?_⟩
    obtain ⟨p, hp, hpEq⟩ := coeff g hg
    have hb : p.2 = b := by simpa using (hpEq 0).symm.trans (he 0)
    have ha : p.1 = a := by
      have heq := (hpEq 1).symm.trans (he 1)
      rw [hb] at heq
      exact_mod_cast add_right_cancel (by simpa only [mul_one] using heq :
        (p.1 : ℂ) + b = (a : ℂ) + b)
    have hp' : (a, b) ∈ Γ := by simpa [← ha, ← hb] using hp
    have hball : (a, b) ∈ ball ((1, 0) : ℝ × ℂ) ε := by
      rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, dist_zero_right]
      exact ⟨by linarith [norm_nonneg b], by linarith [abs_nonneg (a - 1)]⟩
    have hh : (a, b) = (1, 0) := by
      have hm : (a, b) ∈ W ∩ Γ := ⟨hsub hball, hp'⟩
      rwa [hWΓ, mem_singleton_iff] at hm
    have ha' : a = 1 := congrArg Prod.fst hh
    have hb' : b = 0 := congrArg Prod.snd hh
    ext z
    simp [he, ha', hb']

private lemma affinePerm_ne_one {p : ℝ × ℂ} (ha : p.1 ≠ 0) (hp : p ≠ (1, 0)) :
    affinePerm p.1 p.2 ha ≠ 1 := by
  intro he
  apply hp
  have h (z : ℂ) : (p.1 : ℂ) * z + p.2 = z := DFunLike.congr_fun he z
  have hb : p.2 = 0 := by simpa using h 0
  have ha' : p.1 = 1 := by exact_mod_cast (show (p.1 : ℂ) = 1 by simpa [hb] using h 1)
  exact Prod.ext ha' hb

private lemma sector_open (ξ : ℂ) {r δ : ℝ} (hr : 0 < r) :
    IsOpen (annularSector ξ r δ) := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  rcases hz with ⟨hlo, hhi, hang⟩
  have hn : ‖z‖ ≠ 0 := (hr.trans hlo).ne'
  have hnorm : ContinuousAt (fun w : ℂ => ‖w‖) z := continuous_norm.continuousAt
  have hangle : ContinuousAt (fun w => dist ((‖w‖⁻¹ : ℝ) • w) ξ) z :=
    ((hnorm.inv₀ hn).smul continuousAt_id).dist continuousAt_const
  have h₁ : ∀ᶠ w : ℂ in 𝓝 z, r < ‖w‖ := hnorm.preimage_mem_nhds (Ioi_mem_nhds hlo)
  have h₂ : ∀ᶠ w : ℂ in 𝓝 z, ‖w‖ < 1 := hnorm.preimage_mem_nhds (Iio_mem_nhds hhi)
  have h₃ : ∀ᶠ w : ℂ in 𝓝 z, dist ((‖w‖⁻¹ : ℝ) • w) ξ < δ :=
    hangle.preimage_mem_nhds (Iio_mem_nhds hang)
  exact h₁.and (h₂.and h₃)

private lemma sector_mapsTo_disk (ξ : ℂ) (r δ : ℝ) : annularSector ξ r δ ⊆ D :=
  fun _ hz => mem_ball_zero_iff.mpr hz.2.1

open HiRescaledSpec

open private FiberOrbits action_full_fiber orbits_of_fibers
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiAction

private theorem sectors_of_orbits
    (geometry : rescaledFiberGroup_geometry_type) (fibers : FiberOrbits) :
    rescaledFiberGroup_boundarySectors_type := by
  intro d f u h α hcase hα C Γ ψ φ hψ
  obtain ⟨_, hi, hm, hv, hd, hrad, _⟩ := geometry (h := h) α hcase hα
  have hgroup := coefficientGroup_discrete (Γ := Γ) rfl hi hm hv hd
  have fixed_abs : ∀ g ∈ coefficientGroup Γ hi hm hv,
      ∀ z ∈ C, g z = z → |YeChenII.slope g| = 1 := by
    rintro g ⟨p, hp, hg⟩ z hz he
    obtain ⟨hpos, hr⟩ := hrad p hp z hz
    rw [← hg z, he, div_self hpos.ne'] at hr
    rw [slope_of hg]
    exact hr
  obtain ⟨e₁, e₂, hsep⟩ := classification_sectors hgroup hψ fixed_abs
  refine ⟨e₁, e₂, fun ξ hξ h₁ h₂ => ?_⟩
  obtain ⟨ε, hε, hlocal⟩ := hsep ξ hξ h₁ h₂
  obtain ⟨r, δ, hr, hr', hδ, hδ', hball⟩ := sector_subset_ball (ξ := ξ) hε
  let S₀ := annularSector ξ r δ
  have hS : S₀ ⊆ D := sector_mapsTo_disk ξ r δ
  have hnear : S₀ ⊆ D ∩ ball ξ ε := fun _ hz => ⟨hS hz, hball hz⟩
  have orbit {x y : ℂ} (hx : x ∈ S₀) (hy : y ∈ S₀) (p : ℝ × ℂ) (hp : p ∈ Γ)
      (he : (p.1 : ℂ) * ψ x + p.2 = ψ y) : p = (1, 0) := by
    have ha : p.1 ≠ 0 := hp.1
    let g := affinePerm p.1 p.2 ha
    have hg : g ∈ coefficientGroup Γ hi hm hv := ⟨p, hp, fun _ => rfl⟩
    have hg' := hlocal x (hnear hx) y (hnear hy) g hg he
    by_contra hn
    exact affinePerm_ne_one ha hn hg'
  refine ⟨r, δ, hr, hr', hδ, hδ', ?_, ?_⟩
  · intro p hp hp'
    apply Set.disjoint_left.mpr
    rintro y hy ⟨x, hx, hxy⟩
    have hTx : (p.1 : ℂ) * ψ x + p.2 ∈ C := by
      rw [← hp.2.1]
      exact mem_image_of_mem _ (hψ.2.2.1 (hS hx))
    have he := congrArg ψ hxy
    change ψ (φ ((p.1 : ℂ) * ψ x + p.2)) = ψ y at he
    rw [hψ.2.2.2.2.2 hTx] at he
    exact hp' (orbit hx hy p hp he)
  · have hhist : HasRescaledHistory h := hcase.elim And.left And.left
    obtain ⟨_, _, _, _, _, _, hlim, _, _⟩ := hhist
    have hC : C ⊆ h.kernel := by
      dsimp [C, rescaledFiberDomain_value]
      split
      · exact fun _ hz => (connectedComponentIn_subset _ _ hz).1
      · exact Subset.rfl
    refine ⟨⟨sector_open ξ hr, fun z hz => ?_⟩, ?_⟩
    · exact (hlim.1.2 _ (hC (hψ.2.2.1 (hS hz)))).comp z (hψ.1.2 z (hS hz))
    · intro x hx y hy hxy
      obtain ⟨p, hp, hpw⟩ := fibers (h := h) α hcase hα
        (ψ x) (hψ.2.2.1 (hS hx)) (ψ y) (hψ.2.2.1 (hS hy)) hxy
      have hid := orbit hx hy p hp hpw
      exact hψ.2.2.2.2.1.injOn (hS hx) (hS hy) (by simpa [hid] using hpw)

/-- Boundary sectors for the affine fiber action, conditional on its geometry
and transitivity on fibers. -/
theorem rescaledFiberGroup_boundarySectors_conditional
    (geometry : rescaledFiberGroup_geometry_type)
    (fibers : rescaledFiberGroup_fibers_type) :
    rescaledFiberGroup_boundarySectors_type := by
  exact sectors_of_orbits geometry (orbits_of_fibers fibers)

theorem _root_.«YeChenII».«rescaledFiberGroup_boundarySectors» : _root_.«YeChenII».«HiSectorsSpec».«rescaledFiberGroup_boundarySectors_type» := by
  exact sectors_of_orbits rescaledFiberGroup_geometry
    (action_full_fiber rescaledZeroLagRelation_automorphism)

end YeChenII

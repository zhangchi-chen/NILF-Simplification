import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LSelectedStretch
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LMovingDisks
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.L213
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.L251
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LCover
noncomputable section

open Filter Set Function
open scoped ENNReal Function Topology

namespace YeChenExp

open Specs.YeChenExp
open Specs.YeChenExp.LSelectedStretch Specs.YeChenExp.L213
open Specs.YeChenExp.LLiftData Specs.YeChenExp.LLiftNormalization
open Specs.YeChenExp.L251 Specs.YeChenExp.LCover Specs.YeChenExp.LMovingDisks
open Specs.YeChenExp.LEntries Specs.YeChenExp.Scales Specs.YeChenExp.Limits
open Specs.YeChenExp.CDepthDef Specs.YeChenExp.CAnnulusDef Specs.YeChenExp.CReturnDef

open private annulusPhi_congr_transitions annulusCylinder_rescale
  simultaneous_labeled_choice competition_outer_index_tendsto from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LMovingDisks
open private annulusSliceHeight_pos from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CSlices
open private period_positive from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CNesting
open private compatible_stretch_of_normalization disk_data_of_annulus from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.L213


private theorem firstEntrySource_liftLebesgue {c : ℂ} {Γ E : Set ℂ} {μ : ℂ → ℂ}
    (h : FirstEntrySource c Γ μ E) : LiftLebesgueSet μ E := by
  refine ⟨h.1, fun x hx => ⟨(h.2.2.2.2.1 x hx).1, (h.2.2.2.2.1 x hx).2.1⟩, ?_⟩
  intro ε hε
  have he := h.2.2.2.2.2.1.2.eventually_lt_const hε
  have hc := h.2.2.2.2.2.1.1.and he
  obtain ⟨t₀, ht₀, ht⟩ := (mem_nhdsGT_iff_exists_Ioo_subset.mp hc)
  refine ⟨t₀, ht₀, fun t ht' x hx => ?_⟩
  obtain ⟨hbd, hlim⟩ := ht ht'
  have hle := le_csSup hbd (mem_image_of_mem (fun x => Specs.YeChenExp.Field.meanNormError μ x t) hx)
  rw [abs_of_nonneg (by unfold Specs.YeChenExp.Field.meanNormError; positivity)]
  exact hle.trans_lt hlim


/-- A pointwise choice lemma for eventual estimates uniform over all source points. -/
private theorem eventually_forall_sources {ι B : Type*} [Nonempty B] {l : Filter ι}
    (P : ι → B → Prop) :
    (∀ᶠ j in l, ∀ x, P j x) ↔ ∀ x : ι → B, ∀ᶠ j in l, P j (x j) := by
  classical
  refine ⟨fun h x => h.mono fun j hj => hj (x j), fun h => ?_⟩
  let x j : B := if hj : ∃ x, ¬ P j x then hj.choose else Classical.choice ‹Nonempty B›
  filter_upwards [h x] with j hj y
  by_contra hy
  have hbad : ∃ t, ¬ P j t := ⟨y, hy⟩
  exact hbad.choose_spec (by simpa only [x, dite_eq_left hbad] using hj)

private theorem annulusTime_neg_one {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    annulusTime p q (-1) = q := by
  have hzero : annulusTime p q (0 : ℤ) = 0 := by simp [annulusTime, Specs.YeChenExp.CAnnulusDef.annulusTime]
  have hs := annulusTime_succ hp hq (-1)
  rw [show (-1 : ℤ) + 1 = 0 by decide] at hs
  change annulusTime p q 0 = (if annulusTime p q (-1) < q then
    annulusTime p q (-1) + p else annulusTime p q (-1) - q) at hs
  rw [hzero] at hs
  split at hs <;> omega

/-- The top of the slice at time q is the base of slice zero. Thus the
backward transition in the moving annulus solves the actual inverse equation. -/
private theorem backward_return_at_seam {f C : ℂ → ℂ} {W : Set ℂ}
    {p q : ℕ} {a b X : ℝ} (hp : 0 < p) (hq : 0 < q) (ha : 0 < a) (hb : 0 < b)
    (hs : ∀ j : ℤ, ∀ v ∈ Icc 0 (annulusSliceHeight p q a b j),
      annulusPhi f C univ W p q a b X (↑(annulusBaseHeight p q a b j + v)) =
        annulusIterateChart f C p q j (annulusSliceCoordinate f C univ W p q a b j X v)) :
    (f^[q]) (C (annulusBackwardReturn f C univ W q X)) = C X := by
  have ht := annulusTime_neg_one hp hq
  have hh : annulusSliceHeight p q a b (-1) = b := by
    change (if annulusTime p q (-1) < q then a else b) = b
    rw [ht, ite_eq_right (lt_irrefl _)]
  have hheight : annulusBaseHeight p q a b (-1) = -b := by
    have h := annulusBaseHeight_succ p q a b (-1)
    change annulusBaseHeight p q a b ((-1 : ℤ) + 1) - annulusBaseHeight p q a b (-1) = _ at h
    rw [show (-1 : ℤ) + 1 = 0 by decide, annulusBaseHeight_zero, hh] at h
    linarith
  have hzero : annulusTime p q (0 : ℤ) = 0 := by simp [annulusTime, Specs.YeChenExp.CAnnulusDef.annulusTime]
  have h₁ := hs (-1) b (by rw [hh]; exact ⟨hb.le, le_rfl⟩)
  have hzeroHeight : annulusSliceHeight p q a b 0 = a := by
    change (if annulusTime p q 0 < q then a else b) = a
    rw [hzero, ite_eq_left hq]
  have h₂ := hs 0 0 ⟨le_rfl, by rw [hzeroHeight]; exact ha.le⟩
  rw [hheight, neg_add_cancel] at h₁
  rw [annulusBaseHeight_zero, add_zero] at h₂
  have he := h₁.symm.trans h₂
  simpa [annulusIterateChart, Specs.YeChenExp.CAnnulusDef.annulusIterateChart, ht, hzero,
    annulusSliceCoordinate, Specs.YeChenExp.CAnnulusDef.annulusSliceCoordinate, hh,
    hb.ne', annulusTransition, Specs.YeChenExp.CAnnulusDef.annulusTransition] using he

private theorem moving_slice_reparametrize
    {f C : ℂ → ℂ} {W : Set ℂ} {p q : ℕ} {a b a' b' L R : ℝ}
    (hp : 0 < p) (hq : 0 < q) (ha : 0 < a) (hb : 0 < b) (ha' : 0 < a') (hb' : 0 < b')
    (hemb : Topology.IsEmbedding (annulusCylinderMap (annulusPhi f C univ W p q a' b') L R))
    (hs : ∀ (j : ℤ) (X : ℝ), X ∈ Icc L R → ∀ v ∈ Icc 0 (annulusSliceHeight p q a' b' j),
      annulusPhi f C univ W p q a' b' X (↑(annulusBaseHeight p q a' b' j + v)) =
        annulusSliceMap f C univ W p q a' b' j X v) :
    Topology.IsEmbedding (annulusCylinderMap (annulusPhi f C univ W p q a b) L R) := by
  apply annulusCylinder_rescale hp hq ha' hb' ha hb _ _ hemb
  · intro j
    let A := Icc L R ×ˢ Icc 0 (annulusSliceHeight p q a' b' j)
    let g (s : A) : Icc L R × AddCircle (returnHeight p q a' b') :=
      (⟨s.1.1, s.2.1⟩, ((annulusBaseHeight p q a' b' j + s.1.2 : ℝ) : AddCircle _))
    have hc : Continuous g := by
      apply Continuous.prodMk
      · exact (continuous_fst.comp continuous_subtype_val).subtype_mk _
      · exact (AddCircle.continuous_mk' (returnHeight p q a' b')).comp
          (continuous_const.add (continuous_snd.comp continuous_subtype_val))
    rw [continuousOn_iff_continuous_domRestrict]
    exact (hemb.continuous.comp hc).congr fun s => hs j s.1.1 s.2.1 s.1.2 s.2.2
  · intro j X hX
    have h := annulusBaseHeight_succ p q a' b' j
    have he : annulusBaseHeight p q a' b' j + annulusSliceHeight p q a' b' j =
        annulusBaseHeight p q a' b' (j + 1) + 0 := by linarith
    rw [← hs j X hX _ ⟨(annulusSliceHeight_pos ha' hb' _).le, le_rfl⟩,
      ← hs (j + 1) X hX 0 ⟨le_rfl, (annulusSliceHeight_pos ha' hb' _).le⟩, he]

private theorem fixed_backward_neighborhood {ι : Type} {l : Ultrafilter ι}
    {f : ℂ → ℂ} {C : ι → ℂ → ℂ} {p q : ι → ℕ} {a b : ℝ}
    {a' b' : ι → ℝ} (W : ι → Set ℂ)
    (hReturn : ReturnData l f univ C p q a b)
    (hab : ∀ᶠ i in l.toFilter, 0 < a' i ∧ 0 < b' i)
    (hb' : Tendsto b' l.toFilter (𝓝 b))
    (hC : ∀ᶠ i in l.toFilter, Base.UnivalentOn univ (C i))
    (hs : ∀ ε > (0 : ℝ), ∀ᶠ i in l.toFilter, ∀ (j : ℤ) (X : ℝ), X ∈ Icc (-3) 3 →
      ∀ v ∈ Icc 0 (annulusSliceHeight (p i) (q i) (a' i) (b' i) j),
        let Z := annulusSliceCoordinate f (C i) univ (W i) (p i) (q i) (a' i) (b' i) j X v
        ‖Z - ((X : ℂ) + (v : ℂ) * Complex.I)‖ < ε ∧
        annulusPhi f (C i) univ (W i) (p i) (q i) (a' i) (b' i) X
          (↑(annulusBaseHeight (p i) (q i) (a' i) (b' i) j + v)) =
          annulusIterateChart f (C i) (p i) (q i) j Z) :
    ∃ K : Set ℂ,
      let I := Complex.ofReal '' Icc (-3 : ℝ) 3
      TendstoUniformlyOn (fun i => returnMap f (C i) univ (p i))
        (fun Z => Z + (a : ℂ) * Complex.I) l.toFilter I ∧
      TendstoUniformlyOn (fun i => annulusBackwardReturn f (C i) univ K (q i))
        (fun Z => Z + (b : ℂ) * Complex.I) l.toFilter I ∧
      ∀ᶠ i in l.toFilter,
        I ⊆ returnMapDomain f (C i) univ (p i) ∧
        I ⊆ returnMap f (C i) univ (q i) '' (K ∩ returnMapDomain f (C i) univ (q i)) ∧
        EqOn (annulusPhi f (C i) univ (W i) (p i) (q i) a b)
          (annulusPhi f (C i) univ K (p i) (q i) a b) (Icc (-3) 3) := by
  let I := Complex.ofReal '' Icc (-3 : ℝ) 3
  have hI : IsCompact I := isCompact_Icc.image Complex.continuous_ofReal
  have hsI : I ⊆ returnStrip (univ : Set ℝ) := fun _ _ => trivial
  obtain ⟨Ω, A, B, _, hIΩ, _, hbranch, hlimits, _⟩ :=
    annulusReturnBranches hReturn I hI hsI
  obtain ⟨hf, _, ho, _, hc, _, _, hpq, hChart, hp, hq, _⟩ := hReturn
  let P i := returnMap f (C i) (A i) (p i)
  let Q i := annulusBackwardReturn f (C i) (A i) (B i) (q i)
  have hP : TendstoUniformlyOn P (fun Z => Z + (a : ℂ) * Complex.I) l.toFilter I := by
    simpa only [P, iteratedDeriv_zero] using ((hlimits 0).1 hI hIΩ).2
  have hQ : TendstoUniformlyOn Q (fun Z => Z + (b : ℂ) * Complex.I) l.toFilter I := by
    simpa only [Q, iteratedDeriv_zero] using ((hlimits 0).2 hI hIΩ).2
  let K := returnRectangle (-6) 6 (b - 3) (b + 3)
  have hmem (X : ℝ) (hX : X ∈ Icc (-3 : ℝ) 3) (z : ℂ)
      (hz : ‖z - ((X : ℂ) + (b : ℂ) * Complex.I)‖ < 3) : z ∈ K := by
    obtain ⟨hXl, hXr⟩ := hX
    have hr := abs_lt.mp ((Complex.abs_re_le_norm _).trans_lt hz)
    have hi := abs_lt.mp ((Complex.abs_im_le_norm _).trans_lt hz)
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, zero_add, add_zero] at hr hi
    exact ⟨⟨by linarith [hr.1], by linarith [hr.2]⟩,
      ⟨by linarith [hi.1], by linarith [hi.2]⟩⟩
  have hinj := returnIterates_univalent l f univ C p q a b hf ho hc hChart hp hq
    1 zero_lt_one (-6) 6 (b - 3) (b + 3) (fun _ _ => trivial)
  have hPb :
      ∀ᶠ i in l.toFilter, I ⊆ returnMapDomain f (C i) univ (p i) ∧
        EqOn (returnMap f (C i) univ (p i)) (P i) I := by
    filter_upwards [hbranch, hC] with i hb hCi
    have h (z : ℂ) (hz : z ∈ I) := (returnMap_spec (hb.2.2.2.2.1 (hIΩ hz))).2
    exact ⟨fun z hz => ⟨mem_univ _, P i z, mem_univ _, h z hz⟩,
      fun z hz => returnMap_eq_of_eq hCi.2 (mem_univ _) (h z hz)⟩
  have hQb : ∀ᶠ i in l.toFilter,
      I ⊆ returnMap f (C i) univ (q i) '' (K ∩ returnMapDomain f (C i) univ (q i)) ∧
      EqOn (annulusBackwardReturn f (C i) univ K (q i)) (Q i) I ∧
      EqOn (annulusBackwardReturn f (C i) univ (W i) (q i)) (Q i) I := by
    have hQclose := Metric.tendstoUniformlyOn_iff.mp hQ 1 zero_lt_one
    have hbclose := Metric.tendsto_nhds.mp hb' 1 zero_lt_one
    filter_upwards [hbranch, hC, hinj, hpq, hab, hQclose, hbclose, hs 1 zero_lt_one]
      with i hb hCi hi ht habi hQi hbi hsi
    obtain ⟨Ui, hKi, hi⟩ := hi
    have hqinj : InjOn ((f^[q i]) ∘ C i) K :=
      (hi _ (by simp only [one_mul]; exact_mod_cast (show q i ≤ p i + q i by omega))).2.mono hKi
    have hQeq (z : ℂ) (hz : z ∈ I) : (f^[q i]) (C i (Q i z)) = C i z := by
      have hm : z ∈ returnMap f (C i) (A i) (q i) ''
          (B i ∩ returnMapDomain f (C i) (A i) (q i)) := by
        obtain ⟨w, hw, he⟩ := hb.2.2.2.2.2.1 (hIΩ hz)
        exact ⟨w, ⟨hw, hb.2.2.1 hw⟩, he⟩
      exact (annulusBackwardReturn_spec hm).2
    have hQK (z : ℂ) (hz : z ∈ I) : Q i z ∈ K := by
      obtain ⟨X, hX, rfl⟩ := hz
      apply hmem X hX
      have h := hQi (X : ℂ) ⟨X, hX, rfl⟩
      rw [dist_comm, dist_eq_norm] at h
      exact h.trans (by norm_num)
    have hdom (z : ℂ) (hz : z ∈ I) : z ∈ returnMap f (C i) univ (q i) ''
        (K ∩ returnMapDomain f (C i) univ (q i)) :=
      ⟨Q i z, ⟨hQK z hz, mem_univ _, z, mem_univ _, (hQeq z hz).symm⟩,
        returnMap_eq_of_eq hCi.2 (mem_univ _) (hQeq z hz).symm⟩
    refine ⟨hdom, fun z hz => ?_, ?_⟩
    · obtain ⟨hm, he⟩ := annulusBackwardReturn_spec (hdom z hz)
      exact hqinj hm.1 (hQK z hz) (he.trans (hQeq z hz).symm)
    · rintro _ ⟨X, hX, rfl⟩
      let Z := annulusBackwardReturn f (C i) univ (W i) (q i) X
      have htneg := annulusTime_neg_one ht.1 ht.2
      have hh : annulusSliceHeight (p i) (q i) (a' i) (b' i) (-1) = b' i := by
        change (if annulusTime (p i) (q i) (-1) < q i then a' i else b' i) = _
        rw [htneg, ite_eq_right (lt_irrefl _)]
      have he := (hsi (-1) X hX (b' i) (by rw [hh]; exact ⟨habi.2.le, le_rfl⟩)).1
      change ‖annulusSliceCoordinate f (C i) univ (W i) (p i) (q i) (a' i) (b' i) (-1) X (b' i) -
        ((X : ℂ) + (b' i : ℂ) * Complex.I)‖ < 1 at he
      simp [annulusSliceCoordinate, Specs.YeChenExp.CAnnulusDef.annulusSliceCoordinate,
        hh, habi.2.ne', Specs.YeChenExp.CAnnulusDef.annulusTransition, htneg] at he
      have hZK : Z ∈ K := by
        apply hmem X hX
        have he' : ‖((b' i : ℂ) - (b : ℂ)) * Complex.I‖ < 1 := by
          simpa [← Complex.ofReal_sub, norm_mul, Real.dist_eq] using hbi
        calc
          _ = ‖(Z - ((X : ℂ) + (b' i : ℂ) * Complex.I)) +
                ((b' i : ℂ) - (b : ℂ)) * Complex.I‖ := by congr 1; ring
          _ ≤ _ := norm_add_le _ _
          _ < 3 := by linarith
      have hZ := backward_return_at_seam ht.1 ht.2 habi.1 habi.2
        (fun j v hv => (hsi j X hX v hv).2)
      exact hqinj hZK (hQK X ⟨X, hX, rfl⟩) (hZ.trans (hQeq X ⟨X, hX, rfl⟩).symm)
  refine ⟨K, hP.congr (hPb.mono fun _ h z hz => (h.2 hz).symm),
    hQ.congr (hQb.mono fun _ h z hz => (h.2.1 hz).symm), ?_⟩
  filter_upwards [hPb, hQb] with i hp hq
  refine ⟨hp.1, hq.1, fun X hX => funext (annulusPhi_congr_transitions fun j => ?_)⟩
  simp only [annulusTransition, Specs.YeChenExp.CAnnulusDef.annulusTransition]
  split
  · rfl
  · exact (hq.2.2 ⟨X, hX, rfl⟩).trans (hq.2.1 ⟨X, hX, rfl⟩).symm

/-- Transport the lift setup to fixed limiting lengths on the same geometric
disk. The two height conventions are related by a ratio tending to one. -/
private theorem moving_affine_lift_setup
    {c : ℂ} {U V : FreeUltrafilter} {r : ℕ → ℝ} {α : ℝ} {E Γ : Set ℂ}
    {ν : MeasureTheory.ProbabilityMeasure ℂ} {μ : ℂ → ℂ} {m : ℕ} {A : ℕ → ℕ}
    (F : ∀ h, CompetitionFamily c U r α E ν (A h) Γ m)
    (W : (j : ℕ × ℕ) → Fin (F j.1).M → Set ℂ)
    (i : (j : ℕ × ℕ) → Fin (F j.1).M)
    (hA : Tendsto A (freeFilter V) atTop)
    (hstand : Specs.YeChenExp.Standing.Standing_value c μ) (hr : IsScale U r) :
    let l := jointUltrafilter V.1 U.1
    let f := Exp.f c
    let C (j : ℕ × ℕ) := competitionChart (F j.1) (i j) j.2
    let p (j : ℕ × ℕ) := (competitionReturns (F j.1) (i j) j.2).1
    let q (j : ℕ × ℕ) := (competitionReturns (F j.1) (i j) j.2).2
    let a' j := (competitionLengths (F j.1) (i j)).1
    let b' j := (competitionLengths (F j.1) (i j)).2
    let Φ j := competitionAnnulus (F j.1) (i j) j.2 (W j (i j))
    let D j := competitionDisk (F j.1) (i j) j.2 (W j (i j))
    let z j := competitionCenter (F j.1) (i j) j.2 (W j (i j))
    let φ j := competitionCoordinate (F j.1) (i j) j.2 (W j (i j))
    let ψ j := (Geometry.normalizedRiemannPair (D j) (z j)).1
    (∀ᶠ j in l.toFilter, 0 ∉ closure (D j) ∧ IsAnnulusRiemannCoordinate (D j) (z j) (φ j) (ψ j)) →
    (∀ᶠ j in l.toFilter, Topology.IsEmbedding (annulusCylinderMap (Φ j) (-3) 3) ∧
      IsAnnulusInwardSign (-3) 3 (annulusInnerDisk (Φ j)) 1) →
    (∀ᶠ j in l.toFilter, (f^[returnGCD (p j) (q j)]) (z j) = z j ∧
      ∀ w ∈ D j, (f^[p j]) w = w → w = z j) →
    (∀ ε > (0 : ℝ), ∀ᶠ t in l.toFilter, ∀ (j : ℤ) (X : ℝ), X ∈ Icc (-3) 3 →
      ∀ v ∈ Icc 0 (annulusSliceHeight (p t) (q t) (a' t) (b' t) j),
        let Z := annulusSliceCoordinate f (C t) univ (W t (i t)) (p t) (q t) (a' t) (b' t) j X v
        ‖Z - ((X : ℂ) + (v : ℂ) * Complex.I)‖ < ε ∧
        Φ t X (↑(annulusBaseHeight (p t) (q t) (a' t) (b' t) j + v)) =
          annulusIterateChart f (C t) (p t) (q t) j Z) →
    ∃ (a b : ℝ) (K : Set ℂ),
      AffineLiftSetup l c μ (fun j => r j.2) C p q
        (fun j => (F j.1).w (i j)) (fun j => (F j.1).w (i j) / (α : ℂ))
        (fun _ => 0) (fun j => (F j.1).s (i j)) a b (-3) 3 (-1) 1 univ K z φ ψ ∧
      (∀ᶠ j in l.toFilter, liftDisk f (C j) univ K (p j) (q j) a b (-1) = D j) ∧
      (∀ᶠ j in l.toFilter, returnTime (p j) (q j) = (F j.1).T (i j) j.2) ∧
      (∀ᶠ j in l.toFilter, 0 < returnHeight (p j) (q j) a b ∧ 0 < competitionHeight (F j.1) (i j) j.2) ∧
      Tendsto (fun j => competitionHeight (F j.1) (i j) j.2 /
        returnHeight (p j) (q j) a b) l.toFilter (𝓝 1) := by
  intro l f C p q a' b' Φ D z φ ψ hDisk hAnn hz hs
  obtain ⟨htime, hAffine, a, b, ha', hb', hReturn, _, hRatio⟩ :=
    competitionOrientedReturns V F i hA hstand.1 hstand.2.2.1
  have ⟨_, _, _, _, _, ha, hb, hpq, _, _, _, _⟩ := hReturn
  have hab := (ha'.eventually_const_lt ha).and (hb'.eventually_const_lt hb)
  have hC : ∀ᶠ j in l.toFilter, Base.UnivalentOn univ (C j) := by
    filter_upwards [hAffine.2.2.1] with j hj
    have hu := norm_ne_zero_iff.mp (hj.2.1.trans_ne one_ne_zero)
    have he (w : ℂ) : C j w =
        (r j.2 : ℂ) * ((F j.1).w (i j) + ((F j.1).s (i j) : ℂ) *
          ((F j.1).w (i j) / (α : ℂ)) * w) := hj.2.2 w
    refine ⟨⟨isOpen_univ, fun w _ => ?_⟩, fun u _ v _ huv => ?_⟩
    · rw [funext he]
      fun_prop
    · rw [he, he] at huv
      exact mul_left_cancel₀ (mul_ne_zero (Complex.ofReal_ne_zero.mpr hj.1.ne') hu)
        (add_left_cancel (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (hr.1 j.2).ne') huv))
  obtain ⟨K, hP, hQ, hK⟩ := fixed_backward_neighborhood (fun j => W j (i j)) hReturn hab hb' hC hs
  let Ψ j := annulusPhi f (C j) univ K (p j) (q j) a b
  have hm : ∀ᶠ j in l.toFilter, ∀ X ∈ Icc (-3 : ℝ) 3,
      annulusInnerDisk (Ψ j) X = annulusInnerDisk (Φ j) X := by
    filter_upwards [hpq, hab, hK] with j hp hab hk X hX
    have he : annulusPhi f (C j) univ (W j (i j)) (p j) (q j) a b X = Ψ j X := hk.2.2 hX
    have hd : annulusInnerDisk (Ψ j) X =
        annulusInnerDisk (annulusPhi f (C j) univ (W j (i j)) (p j) (q j) a b) X := by
      unfold annulusInnerDisk Specs.YeChenExp.CAnnulusDef.annulusInnerDisk
      unfold Specs.YeChenExp.CAnnulusDef.annulusCrossSection
      rw [he]
    exact hd.trans (annulusCrossSection_rescale (f := f) (chart := C j)
      (U := univ) (V := W j (i j)) hp.1 hp.2 ha hb hab.1 hab.2 X).2.symm
  have hD : ∀ᶠ j in l.toFilter, liftDisk f (C j) univ K (p j) (q j) a b (-1) = D j :=
    hm.mono fun j hj => hj (-1) (by norm_num)
  have hr₀ : Tendsto (fun j : ℕ × ℕ => r j.2) l.toFilter (𝓝 0) := by
    intro s hs
    change (∀ᶠ h in freeFilter V, ∀ᶠ n in freeFilter U, r n ∈ s)
    exact .of_forall fun _ => hr.2 hs
  refine ⟨a, b, K, ⟨?_, hAffine⟩, hD, htime, ?_, hRatio⟩
  · refine ⟨hstand, .of_forall (fun j => hr.1 j.2), hr₀, hReturn,
      ⟨by norm_num, subset_univ _⟩, by norm_num, by norm_num, ?_,
      subset_univ _, subset_univ _, hP, hQ, ?_⟩
    · intro M
      exact ⟨M + 1, mem_univ _, by linarith⟩
    filter_upwards [hK, hC, hDisk, hAnn, hz, hm, hpq, hab, hs 1 zero_lt_one]
      with j hk hC hd he hz hm hp hab hs
    have hemb := moving_slice_reparametrize hp.1 hp.2 ha hb hab.1 hab.2 he.1
      (fun n X hX v hv => (hs n X hX v hv).2)
    have hemb' : Topology.IsEmbedding (annulusCylinderMap (Ψ j) (-3) 3) := by
      convert hemb using 1
      exact funext fun s => congrFun (hk.2.2 s.1.2).symm s.2
    have hs' : IsAnnulusInwardSign (-3) 3 (annulusInnerDisk (Ψ j)) 1 :=
      ⟨he.2.1, fun x hx y hy hxy => by rw [hm x hx, hm y hy]; exact he.2.2 x hx y hy hxy⟩
    have hDX : annulusInnerDisk (Ψ j) (-1) = D j := hm (-1) (by norm_num)
    refine ⟨hC, hk.1, hk.2.1, hemb', hs', ?_, ?_, hz.1, ?_⟩
    · change 0 ∉ closure (annulusInnerDisk (Ψ j) (-1))
      simpa only [hDX] using hd.1
    · change IsAnnulusRiemannCoordinate (annulusInnerDisk (Ψ j) (-1)) (z j) (φ j) (ψ j)
      simpa only [hDX] using hd.2
    · intro w hw hw'
      apply hz.2 w _ hw'
      rw [← hDX]
      exact hw
  · filter_upwards [hpq, hab] with j hp hab
    exact ⟨period_positive hp.1 hp.2 ha hb, period_positive hp.1 hp.2 hab.1 hab.2⟩


private def stretchTolerance (n : ℕ) : ℝ := 1 / ((n : ℝ) + 2)

private theorem stretchTolerance_pos (n : ℕ) : 0 < stretchTolerance n := by
  unfold stretchTolerance
  positivity

private theorem stretchTolerance_antitone : Antitone stretchTolerance := by
  intro i j hij
  apply one_div_le_one_div_of_le
  · positivity
  · gcongr

private theorem stretchTolerance_small {ε : ℝ} (hε : 0 < ε) :
    ∃ n, stretchTolerance n < ε := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  exact ⟨n, (one_div_le_one_div_of_le (by positivity) (by linarith : (n : ℝ) + 1 ≤ (n : ℝ) + 2)).trans_lt hn⟩

private def stretchExhaustion (N : ℝ) (n : ℕ) : Set ℂ :=
  {w : ℂ | stretchTolerance n < w.re} ∩ Metric.ball 0 (N + (n : ℝ) + 2)

private theorem stretchExhaustion_mono (N : ℝ) : Monotone (stretchExhaustion N) := by
  intro n m hnm w hw
  exact ⟨(stretchTolerance_antitone hnm).trans_lt hw.1,
    Metric.ball_subset_ball (by gcongr) hw.2⟩

open private stretch_neighborhood_segment from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.L213

private theorem stretchExhaustion_data {N : ℝ} (hN : 1 < N) (n : ℕ) :
    let R := stretchExhaustion N n
    StretchNeighborhood R ∧ D12Complex.IsDomain R ∧ Complex.ofReal '' Icc (1 : ℝ) N ⊆ R :=
  stretch_neighborhood_segment (B := N + (n : ℝ) + 2) hN (stretchTolerance_pos n)
    ((stretchTolerance_antitone (Nat.zero_le n)).trans_lt (by norm_num [stretchTolerance]))
    (by linarith [Nat.cast_nonneg (α := ℝ) n])

private theorem subset_stretchExhaustion {N : ℝ} {R : Set ℂ}
    (hR : StretchNeighborhood R) : ∃ n, R ⊆ stretchExhaustion N n := by
  let K := closure R
  have hK : IsCompact K := hR.2.2.1
  obtain ⟨w, hw, hmin⟩ := hK.exists_isMinOn ⟨1, subset_closure hR.2.1⟩ Complex.continuous_re.continuousOn
  obtain ⟨n, hn⟩ := stretchTolerance_small (hR.2.2.2 hw)
  obtain ⟨B, hB⟩ := hK.isBounded.exists_norm_le
  obtain ⟨m, hm⟩ := exists_nat_gt (B - N)
  refine ⟨max n m, fun z hz => ⟨?_, ?_⟩⟩
  · exact ((stretchTolerance_antitone (le_max_left n m)).trans_lt hn).trans_le (hmin (subset_closure hz))
  · rw [Metric.mem_ball, dist_zero_right]
    have ht : (m : ℝ) ≤ (max n m : ℕ) := by exact_mod_cast le_max_right n m
    linarith [hB z (subset_closure hz)]

open private row_at_mark from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LChooseRow
open private family_from_rows source_of_family from
  MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LCover

private def stretchTest
    {c : ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ} {α : ℝ} {E Γ : Set ℂ}
    {ν : MeasureTheory.ProbabilityMeasure ℂ} {h m : ℕ}
    (F : CompetitionFamily c U r α E ν h Γ m) (δ : ℝ) (k : ℕ) (W : Fin F.M → Set ℂ)
    (N : ℝ) (n : ℕ) (x : ℂ) (Z : (ℂ → ℂ) × (ℂ → ℂ)) : Prop :=
  let f := Exp.f c
  let R := stretchExhaustion N n
  let D := fun i => competitionDisk F i k (W i)
  let φ := fun i => competitionCoordinate F i k (W i)
  let ψ := fun i => (Geometry.normalizedRiemannPair (D i) (competitionCenter F i k (W i))).1
  let d := fun i => competitionDepth F i k (W i)
  x ∈ competitionSource F δ k →
  (‖Z.1 (N : ℂ) - x‖ < stretchTolerance n ∧ |Base.Jac Z.2 x - N| < stretchTolerance n ∧
    ‖deriv Z.1 (N : ℂ) / deriv Z.1 1 - 1‖ < stretchTolerance n) ∧
  ∀ a, competitionLabel F k W x = some a →
    (Z.1 1 = x ∧ Base.UnivalentOn R Z.1 ∧
      EqOn ((f^[a.1]) ∘ Z.1) (depthLogChart (φ a.2) (ψ a.2) ((f^[a.1]) x)) R ∧
      Base.UnivalentOn R ((f^[a.1 + F.T a.2 k]) ∘ Z.1)) ∧
    (let U₀ := (f^[a.1]) ⁻¹' (D a.2)
     let G := φ a.2 ∘ (f^[a.1])
     LocalRadialStretch N U₀ G Z.1 Z.2 x ∧ Z.2 x = Z.1 (N : ℂ) ∧
       Base.Jac Z.2 x = N * ‖deriv Z.1 (N : ℂ) / deriv Z.1 1‖ ^ 2 ∧
       ReverseRadialRecovery N U₀ G Z.1 x) ∧
    d a.2 ((f^[a.1]) x) ≤ d a.2 ((f^[a.1]) (Z.1 (N : ℂ)))

set_option maxHeartbeats 1200000 in
private theorem stretch_stages
    (selectedDepth : competitionSelectedDepth_type)
    (input : competitionCover_type ∨
      (L232.positiveWidthsZeroInfimum_type ∧ LRecordPair.consecutiveReturnRecords_type ∧
        LCommonContinuation.commonContinuation_type)) :
  ∀ {c : ℂ} {Γ E : Set ℂ} {μ : ℂ → ℂ} {U : FreeUltrafilter}
    {r : ℕ → ℝ} {α : ℝ} {ν : MeasureTheory.ProbabilityMeasure ℂ}
    (V : FreeUltrafilter) {A : ℕ → ℕ},
    MRegime.MRegime c μ → CPuzzleDef.PuzzleBoundary c Γ → IsScale U r →
    FirstEntrySource c Γ μ E → IsEntryRadius c U r α →
    IsEntryDistributionLimit c U r α E ν →
    (∀ h, 1 ≤ A h) → Tendsto A (freeFilter V) atTop →
    ∀ m : ℕ,
    let l := jointFilter (freeFilter V) (freeFilter U)
    let f := Exp.f c
    ∃ (F : ∀ h, CompetitionFamily c U r α E ν (A h) Γ m) (δ : ℕ → ℝ)
      (W : (j : ℕ × ℕ) → Fin (F j.1).M → Set ℂ),
      let S := fun j => competitionSource (F j.1) (δ j.1) j.2
      let D := fun j i => competitionDisk (F j.1) i j.2 (W j i)
      let φ := fun j i => competitionCoordinate (F j.1) i j.2 (W j i)
      let ψ := fun j i =>
        (Geometry.normalizedRiemannPair (D j i)
          (competitionCenter (F j.1) i j.2 (W j i))).1
      let d := fun j i => competitionDepth (F j.1) i j.2 (W j i)
      let label := fun j => competitionLabel (F j.1) j.2 (W j)
      (∀ j, MeasurableSet (S j)) ∧
      (∀ h i, (F h).w i ∈ entrySupport ν) ∧
      (∀ᶠ j in l, ∀ i,
        IsAnnulusRiemannCoordinate (D j i)
          (competitionCenter (F j.1) i j.2 (W j i)) (φ j i) (ψ j i)) ∧
      (∀ L R : ℝ, L ≤ -3 → 3 ≤ R → ∀ᶠ j in l, ∀ i,
        let Φ := competitionAnnulus (F j.1) i j.2 (W j i)
        Topology.IsEmbedding (annulusCylinderMap Φ L R) ∧
          IsAnnulusInwardSign L R (annulusInnerDisk Φ) 1) ∧
      (∀ L R : ℝ, L ≤ -3 → 3 ≤ R → ∀ ε > (0 : ℝ), ∀ᶠ j in l, ∀ i,
        let C := competitionChart (F j.1) i j.2
        let p := (competitionReturns (F j.1) i j.2).1
        let q := (competitionReturns (F j.1) i j.2).2
        let a := (competitionLengths (F j.1) i).1
        let b := (competitionLengths (F j.1) i).2
        ∀ t : ℤ, ∀ X ∈ Icc L R, ∀ v ∈ Icc 0 (annulusSliceHeight p q a b t),
          let Z := annulusSliceCoordinate f C univ (W j i) p q a b t X v
          ‖Z - ((X : ℂ) + (v : ℂ) * Complex.I)‖ < ε ∧
          competitionAnnulus (F j.1) i j.2 (W j i) X
              (↑(annulusBaseHeight p q a b t + v)) =
            annulusIterateChart f C p q t Z) ∧
      (∀ X > (-1 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ j in l, ∀ i,
        CDepth.SectionDepthBounds (competitionAnnulus (F j.1) i j.2 (W j i))
          (φ j i) (-1) X 1 ε) ∧
      (∀ᶠ j in l, Base.planeArea E / 2 ≤ Base.planeArea (S j) ∧
        ∀ x ∈ S j, ∃ a, label j x = some a) ∧
      (∀ B : ℝ, ∀ᶠ j in l, ∀ x ∈ S j, ∀ a, label j x = some a →
        ENNReal.ofReal B < d j a.2 ((f^[a.1]) x)) ∧
      ∀ N : ℝ, 1 < N → ∀ n : ℕ, ∀ᶠ j in l, ∀ x, ∃ Z,
        stretchTest (F j.1) (δ j.1) j.2 (W j) N n x Z := by
  classical
  intro c Γ E μ U r α ν V A hreg hΓ hr hE hα hν hApos hA m l f
  let ul := jointUltrafilter V.1 U.1
  have hul : ul.toFilter = l := jointUltrafilter_toFilter _ _
  have hstand := hreg.1
  have hc := hstand.1
  have hrep := hstand.2.2.1
  have hαpos : 0 < α := zero_lt_one.trans hα.1.1
  have hcov (h : ℕ) :
      ∃ (F : CompetitionFamily c U r α E ν (A h) Γ m) (δ : ℝ),
        (∀ n, MeasurableSet (competitionSource F δ n)) ∧
        ∀ᶠ n in freeFilter U,
          Base.planeArea E / 2 ≤ Base.planeArea (competitionSource F δ n) ∧
          ∀ x ∈ competitionSource F δ n,
            ∀ k ≤ orbitFirstEntryTime c r α n x + competitionMaxTime F n,
              α - competitionMinScale F / (A h : ℝ) ≤ ‖(f^[k]) x‖ / r n := by
    rcases input with cover | ⟨widths, records, cont⟩
    · obtain ⟨F, δ, _, _, _, _, hm, hs⟩ :=
        cover hreg hΓ hr hE hα hν m (A h) (hApos h)
      exact ⟨F, δ, hm, hs.mono fun _ hn => ⟨hn.1, fun x hx => (hn.2 x hx).2⟩⟩
    obtain ⟨hne, hcompact, _, _⟩ := entrySupportCircle hc hE hr hα hν
    have hfamily : Nonempty (CompetitionFamily c U r α E ν (A h) Γ m) := by
      apply family_from_rows hne hcompact
      intro w hw
      obtain ⟨x, hx, ha⟩ := (entrySupportApproximation hE.2.1 hν w hw).2
      obtain ⟨s, ξ, β, p, T, ρ, g, row⟩ :=
        row_at_mark (.inr ⟨widths, records⟩) (.inr cont) hreg hΓ hr hE hα hν
          m (A h) (hApos h) (w := w) (x := x) ⟨hw, hx, ha⟩
      exact ⟨w, s, x, ξ, β, p, T, ρ, g, row, Metric.mem_ball_self (half_pos row.2.2.2.2.2.1)⟩
    obtain ⟨F⟩ := hfamily
    obtain ⟨_, _, δ, _, hm, hs⟩ := source_of_family (.inr widths) hreg hΓ hr hE hα hν F
    exact ⟨F, δ, hm, hs⟩
  choose F δ hF using hcov
  obtain ⟨W, hD, hAnn, hCenter, hSlice, hDepth⟩ := competitionMovingDisks V F hA hc hrep
  let S (j : ℕ × ℕ) := competitionSource (F j.1) (δ j.1) j.2
  let D (j : ℕ × ℕ) i := competitionDisk (F j.1) i j.2 (W j i)
  let H (j : ℕ × ℕ) i := competitionHeight (F j.1) i j.2
  let c₁ (j : ℕ × ℕ) i := competitionCenter (F j.1) i j.2 (W j i)
  let φ (j : ℕ × ℕ) i := competitionCoordinate (F j.1) i j.2 (W j i)
  let ψ (j : ℕ × ℕ) i := (Geometry.normalizedRiemannPair (D j i) (c₁ j i)).1
  let d (j : ℕ × ℕ) i := competitionDepth (F j.1) i j.2 (W j i)
  let label (j : ℕ × ℕ) x := competitionLabel (F j.1) j.2 (W j) x
  let cutoff (j : ℕ × ℕ) x := orbitFirstEntryTime c r α j.2 x + competitionMaxTime (F j.1) j.2
  have hsize : ∀ᶠ j in l, Base.planeArea E / 2 ≤ Base.planeArea (S j) ∧
      ∀ x ∈ S j, ∀ t ≤ cutoff j x,
        α - competitionMinScale (F j.1) / (A j.1 : ℝ) ≤ ‖(f^[t]) x‖ / r j.2 := by
    change ∀ᶠ h in freeFilter V, ∀ᶠ n in freeFilter U, _
    exact .of_forall fun h => (hF h).2
  have hIn : ∀ᶠ j in l, ∀ i, (fun z : ℂ => (r j.2 : ℂ) * z) '' competitionBall (F j.1) i ⊆ D j i :=
    hD.mono fun j hj i => (hj i).1
  have hFirst : ∀ᶠ j in l, ∀ x ∈ S j, ∃ a, label j x = some a ∧
      a.1 + (F j.1).T a.2 j.2 ≤ cutoff j x ∧ (f^[a.1]) x ∈ D j a.2 ∧
        ∀ t < a.1, (f^[t]) x ∉ D j a.2 := by
    have ho := competitionOrder V F δ W hr hE.2.1
      (((hAnn (-3) 3 le_rfl le_rfl).and hIn).mono fun j hj i => ⟨(hj.1 i).1, hj.2 i⟩)
    filter_upwards [ho] with j hj x hx
    obtain ⟨a, ha, _⟩ := (hj.1 x hx).2
    have he : label j x = some a := selectCompetitionEntry_eq_some.mpr ha
    obtain ⟨hin, ht, hprev, _⟩ := hj.2.1 x hx a he
    exact ⟨a, he, ht, hin, hprev⟩
  have hlabels : ∀ᶠ j in l, Base.planeArea E / 2 ≤ Base.planeArea (S j) ∧
      ∀ x ∈ S j, ∃ a, label j x = some a := by
    filter_upwards [hsize, hFirst] with j hsz hf
    exact ⟨hsz.1, fun x hx => (hf x hx).imp fun _ h => h.1⟩
  have hDepthFirst := selectedDepth V F δ W hr hE.2.1 hA hc hrep
    (hsize.mono fun _ h => h.2) hIn hAnn hSlice hDepth
  have hsmallMin (h : ℕ) : competitionMinScale (F h) ≤ 1 := by
    let i : Fin (F h).M := ⟨0, (F h).positive⟩
    have hs := ((F h).row i).2.2.2.2.2.2.2.2.1
    have ha : (1 : ℝ) ≤ A h := by exact_mod_cast hApos h
    have hspos : 0 < (F h).s i := ((F h).row i).2.2.2.2.2.1
    have hm : competitionMinScale (F h) ≤ (F h).s i :=
      Finset.inf'_le (s := Finset.univ) _ (Finset.mem_univ i)
    exact hm.trans ((le_mul_of_one_le_left hspos.le ha).trans
      (hs.le.trans (div_le_one (zero_lt_one.trans_le ha) |>.mpr ha)))
  have hdeficit : ∀ᶠ j in l, α / 2 ≤ α - competitionMinScale (F j.1) / (A j.1 : ℝ) := by
    change ∀ᶠ h in freeFilter V, ∀ᶠ n in freeFilter U, _
    filter_upwards [hA.eventually_ge_atTop 2] with h hh
    have ht : 2 ≤ (A h : ℝ) := by exact_mod_cast hh
    have hb : competitionMinScale (F h) / (A h : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by linarith : 0 < (A h : ℝ))]
      linarith [hsmallMin h]
    exact .of_forall fun _ => by linarith [hα.1.1]
  refine ⟨F, δ, W, fun j => (hF j.1).1 j.2,
    fun h i => ((F h).row i).2.2.1.1, hD.mono (fun j hj i => (hj i).2.2),
    hAnn, hSlice, hDepth, hlabels, hDepthFirst, ?_⟩
  intro N hN
  let R := stretchExhaustion N
  let Stage (j : ℕ × ℕ) (x : ℂ) (n : ℕ) (Z : (ℂ → ℂ) × (ℂ → ℂ)) :=
    stretchTest (F j.1) (δ j.1) j.2 (W j) N n x Z
  have hstage (n : ℕ) : ∀ᶠ j in l, ∀ x, ∃ Z, Stage j x n Z := by
    apply (eventually_forall_sources (fun j x => ∃ Z, Stage j x n Z)).2
    intro x
    by_cases hx : ∀ᶠ j in ul.toFilter, x j ∈ S j
    swap
    · have hx' : ∀ᶠ j in ul.toFilter, x j ∉ S j := ul.eventually_not.mpr hx
      rw [← hul]
      exact hx'.mono fun j hj => ⟨(0, 0), fun h => (hj h).elim⟩
    let a (j : ℕ × ℕ) : ℕ × Fin (F j.1).M :=
      (label j (x j)).getD (0, ⟨0, (F j.1).positive⟩)
    let i j := (a j).2
    let k j := (a j).1
    let z j := (f^[k j]) (x j)
    have hentry : ∀ᶠ j in ul.toFilter, label j (x j) = some (a j) ∧
        x j ∈ E ∧ IsFirstLiftEntry c (D j (i j)) (r j.2) (α / 2) (x j) (k j) (z j) := by
      rw [hul] at hx ⊢
      filter_upwards [hx, hFirst, hsize, hdeficit] with j hj hfj hsj hde
      obtain ⟨v, hv, htime, hin, hprior⟩ := hfj (x j) hj
      have hEq : a j = v := by simp [a, hv]
      refine ⟨hv.trans (congrArg some hEq.symm), hj.1.1, rfl, ?_, ?_⟩
      · simpa [z, k, i, hEq] using hin
      · intro t ht
        change t < (a j).1 at ht
        rw [hEq] at ht
        refine ⟨by simpa [i, hEq] using hprior t ht, ?_⟩
        have htk : t ≤ cutoff j (x j) := by omega
        exact (le_div_iff₀ (hr.1 j.2)).mp (hde.trans (hsj.2 (x j) hj _ htk))
    let C (j : ℕ × ℕ) := competitionChart (F j.1) (i j) j.2
    let p (j : ℕ × ℕ) := (competitionReturns (F j.1) (i j) j.2).1
    let q (j : ℕ × ℕ) := (competitionReturns (F j.1) (i j) j.2).2
    have hdisk := hD.mono fun j h => (h (i j)).2
    have hann := (hAnn (-3) 3 le_rfl le_rfl).mono fun j h => h (i j)
    have hcenter := (hCenter (-1) le_rfl).mono fun j h => (h (i j)).2.2
    have hslice (ε : ℝ) (hε : 0 < ε) :=
      (hSlice (-3) 3 le_rfl le_rfl ε hε).mono fun j h => h (i j)
    obtain ⟨a₀, b₀, K, hsetup, hDK, hT, hH, hratio⟩ :=
      moving_affine_lift_setup F W i hA hstand hr
        (by rwa [hul]) (by rwa [hul]) (by rwa [hul]) (fun ε he => by
          rw [hul]
          exact hslice ε he)
    let D₀ j := liftDisk f (C j) univ K (p j) (q j) a₀ b₀ (-1)
    let H₀ j := returnHeight (p j) (q j) a₀ b₀
    have hDK' : ∀ᶠ j in ul.toFilter, D₀ j = D j (i j) := hDK
    have hFE : FirstLiftEntryData ul c μ E D₀ (fun j => r j.2) (α / 2) x z k := by
      refine ⟨firstEntrySource_liftLebesgue hE, by positivity, ?_⟩
      filter_upwards [hentry, hDK] with j hj hd
      rw [show D₀ j = D j (i j) from hd]
      exact hj.2
    have hdiv : Tendsto (fun j => d j (i j) (z j)) ul.toFilter (𝓝 ∞) := by
      apply ENNReal.tendsto_nhds_top
      intro n
      have hb : ∀ᶠ j in l, ∀ y ∈ S j, ∀ b, label j y = some b →
          ENNReal.ofReal (n : ℝ) < d j b.2 ((f^[b.1]) y) := hDepthFirst (n : ℝ)
      rw [← hul] at hb
      filter_upwards [hb, hentry, hx] with j hb he hxs
      simpa [z, k, i] using hb (x j) hxs (a j) he.1
    have hdiv₀ : Tendsto (fun j => depth (D₀ j) (φ j (i j)) (H₀ j) (z j)) ul.toFilter (𝓝 ∞) := by
      have heq : Tendsto (fun j => depth (D₀ j) (φ j (i j)) (H j (i j)) (z j)) ul.toFilter (𝓝 ∞) :=
        hdiv.congr' (hDK'.mono fun j hd => by
          change depth (D j (i j)) (φ j (i j)) (H j (i j)) (z j) =
            depth (D₀ j) (φ j (i j)) (H j (i j)) (z j)
          rw [hd])
      exact (depth_rescale_asymptotics (z := z) hH hratio).2.mp heq
    have hDepthData : LiftDepthLimit ul D₀ (fun j => φ j (i j)) H₀ z a₀ b₀ ∞ :=
      ⟨by simp, hdiv₀, fun h => (h rfl).elim⟩
    have hn := affine_lift_normalization hsetup hΓ hFE hDepthData
    obtain ⟨hf, _⟩ := disk_data_of_annulus hsetup.1
    have hdisk : ∀ᶠ _ in l, _ := hdisk
    rw [← hul] at hdisk
    have hActual : ∀ᶠ j in ul.toFilter,
        D12Complex.BiholomorphicPair (D j (i j)) Base.unitDisk (φ j (i j)) (ψ j (i j)) ∧
        0 < H j (i j) :=
      (hdisk.and hH).mono fun j h => ⟨h.1.2.2.1, h.2.2⟩
    have hRn := (stretchExhaustion_data hN n).1
    obtain ⟨_, _, J, hJ, hstretch⟩ := compatible_stretch_of_normalization (z := z) hf hActual
      (hentry.mono fun _ hj => hj.2.2.2.1) hn
    obtain ⟨hdisp, hRatio, P, hLocal, hJac⟩ := hstretch N hN
    rw [← hul]
    have hε := stretchTolerance_pos n
    have hDisp := Metric.tendsto_nhds.mp hdisp _ hε
    have hJac' := Metric.tendsto_nhds.mp hJac _ hε
    have hRatio' := Metric.tendsto_nhds.mp hRatio _ hε
    filter_upwards [hentry, hT, hJ (R n) hRn, hLocal, hDisp, hJac', hRatio']
      with j he ht hj hl hdi hjac hra
    refine ⟨(J j, P j), fun _ => ⟨?_, ?_⟩⟩
    · exact ⟨by simpa [dist_eq_norm] using hdi, by simpa [Real.dist_eq] using hjac,
        by simpa [dist_eq_norm] using hra⟩
    intro b hb
    have hb' : b = a j := Option.some.inj (hb.symm.trans he.1)
    subst b
    refine ⟨⟨hj.1, hj.2.1, hj.2.2.1, ?_⟩, hl.2, ?_⟩
    · simpa [k, i, ht] using hj.2.2.2
    have hmul : (1 : ℝ≥0∞) ≤ ENNReal.ofReal N := by
      simpa using ENNReal.ofReal_le_ofReal hN.le
    exact (le_mul_of_one_le_left (show 0 ≤ d j (i j) (z j) from bot_le) hmul).trans hl.1.ge
  exact hstage

set_option maxHeartbeats 1200000 in
private theorem stretch_from_family
    (selectedDepth : competitionSelectedDepth_type)
    (input : competitionCover_type ∨
      (L232.positiveWidthsZeroInfimum_type ∧ LRecordPair.consecutiveReturnRecords_type ∧
        LCommonContinuation.commonContinuation_type)) :
    competitionSelectedStretch_type := by
  classical
  intro c Γ E μ U r α ν V A hreg hΓ hr hE hα hν hApos hA m l f
  obtain ⟨F, δ, W, hS, hw, hD, hAnn, hSlice, hDepth, hlabels, hFirst, hstages⟩ :=
    stretch_stages selectedDepth input V (A := A) hreg hΓ hr hE hα hν hApos hA m
  refine ⟨F, δ, W, hS, hw, hD, hAnn, hSlice, hDepth, hlabels, ?_⟩
  intro N hN
  let Stage (j : ℕ × ℕ) (x : ℂ) (n : ℕ) (Z : (ℂ → ℂ) × (ℂ → ℂ)) :=
    stretchTest (F j.1) (δ j.1) j.2 (W j) N n x Z
  have hstage (n : ℕ) : ∀ᶠ j in l, ∀ x, ∃ Z, Stage j x n Z := hstages N hN n
  have hmono j x n m Z (hnm : n ≤ m) (hm : Stage j x m Z) : Stage j x n Z := by
    intro hx
    obtain ⟨⟨hd, hj, hr⟩, h⟩ := hm hx
    have hε := stretchTolerance_antitone hnm
    refine ⟨⟨hd.trans_le hε, hj.trans_le hε, hr.trans_le hε⟩, fun a ha => ?_⟩
    obtain ⟨⟨h1, hu, heq, hu'⟩, hl, hdp⟩ := h a ha
    have hm := stretchExhaustion_mono N hnm
    exact ⟨⟨h1, ⟨⟨(stretchExhaustion_data hN n).1.1, fun z hz => hu.1.2 z (hm hz)⟩,
      hu.2.mono hm⟩, heq.mono hm, ⟨⟨(stretchExhaustion_data hN n).1.1,
      fun z hz => hu'.1.2 z (hm hz)⟩, hu'.2.mono hm⟩⟩, hl, hdp⟩
  obtain ⟨Z, hZ⟩ := simultaneous_labeled_choice
    (competition_outer_index_tendsto V U) (I := fun _ => ℂ) Stage hmono hstage
  refine ⟨fun j x => (Z j x).1, fun j x => (Z j x).2, ?_, ?_, ?_, ?_⟩
  · intro Y hY
    obtain ⟨n, hn⟩ := subset_stretchExhaustion (N := N) hY
    filter_upwards [hZ n] with j hj x hx a ha
    obtain ⟨h1, hu, heq, hu'⟩ := ((hj x hx).2 a ha).1
    exact ⟨h1, ⟨⟨hY.1, fun z hz => hu.1.2 z (hn hz)⟩, hu.2.mono hn⟩,
      heq.mono hn, ⟨⟨hY.1, fun z hz => hu'.1.2 z (hn hz)⟩, hu'.2.mono hn⟩⟩
  · exact (hZ 0).mono fun j hj x hx a ha => ((hj x hx).2 a ha).2.1
  · intro ε he
    obtain ⟨n, hn⟩ := stretchTolerance_small he
    exact (hZ n).mono fun j hj x hx =>
      ⟨(hj x hx).1.1.trans hn, (hj x hx).1.2.1.trans hn, (hj x hx).1.2.2.trans hn⟩
  · intro B
    filter_upwards [hFirst B, hZ 0] with j hd hj x hx a ha
    exact (hd x hx a ha).trans_le ((hj x hx).2 a ha).2.2

theorem competitionSelectedStretch_conditional
    (selectedDepth : competitionSelectedDepth_type) (cover : competitionCover_type) :
    competitionSelectedStretch_type :=
  stretch_from_family selectedDepth (.inl cover)

theorem _root_.«YeChenExp».«competitionSelectedStretch» : _root_.«Specs».«YeChenExp».«LSelectedStretch».«competitionSelectedStretch_type» :=
  stretch_from_family competitionSelectedDepth
    (.inr ⟨positiveWidthsZeroInfimum, consecutiveReturnRecords, commonContinuation⟩)

end YeChenExp

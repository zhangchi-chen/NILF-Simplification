import MathGenome.Internal.ExponentialMapsRigidity.FixedCenter.FiniteArea
import MathGenome.Internal.ExponentialMapsRigidity.FixedCenter.SectionDepth
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.L231
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LSelectedStretch
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LCompetingDerivative
import Batteries.Tactic.OpenPrivate

noncomputable section
open Filter Function Set MeasureTheory
open scoped ENNReal Function Topology
namespace YeChenExp.FixedFinish
open Specs.YeChenExp
open Specs.YeChenExp.Base (unitDisk UnivalentOn)
open Specs.YeChenExp.CAnnulusDef Specs.YeChenExp.CReturnDef
open Specs.YeChenExp.CNesting (AnnulusNestingOn)
open Specs.YeChenExp.LRecordChart (recordChart recordChartIterate)
open Specs.YeChenExp.LLiftData (AffineLiftSetup AffineLiftData liftDisk)
open Specs.YeChenExp.Limits (FreeUltrafilter freeFilter)
open Specs.YeChenExp.LEntries
open Specs.YeChenExp.Scales (IsScale)
open private rescale_record_annulus from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LMovingDisks
open private fixed_backward_neighborhood from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LSelectedStretch
open private crossSection_slice_point from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CRotation
open private annulusTime_lt from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CSlices
open private completed_value row_derivative iterate_univalent rescaled_iterate_univalent
  path_meets_cross_section from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LCompetingDerivative

def Slices (f C : ℂ → ℂ) (W : Set ℂ) (p q : ℕ) (a b ε : ℝ) : Prop :=
  ∀ (j : ℤ) (X : ℝ), X ∈ Icc (-3) 3 →
    ∀ v ∈ Icc 0 (annulusSliceHeight p q a b j),
      let Z := annulusSliceCoordinate f C univ W p q a b j X v
      ‖Z - ((X : ℂ) + (v : ℂ) * Complex.I)‖ < ε ∧
      annulusPhi f C univ W p q a b X (↑(annulusBaseHeight p q a b j + v)) =
        annulusIterateChart f C p q j Z

theorem closed_slices {ι : Type} {l : Ultrafilter ι} {f : ℂ → ℂ}
    {C : ι → ℂ → ℂ} {W : ι → Set ℂ} {p q : ι → ℕ} {a b : ℝ}
    (ret : ReturnData l f univ C p q a b)
    (hC : ∀ᶠ i in l.toFilter, Continuous (C i))
    (hn : ∀ᶠ i in l.toFilter,
      AnnulusNestingOn (annulusPhi f (C i) univ (W i) (p i) (q i) a b) id (-3) 3 1)
    (ht : ∀ ε > (0 : ℝ), ∀ᶠ i in l.toFilter,
      let U := annulusTransition f (C i) univ (W i) (p i) (q i)
      (∀ j : ℤ, ContinuousOn (fun x : ℝ => U j (x : ℂ)) (Icc (-3) 3)) ∧
      ∀ x ∈ Icc (-3 : ℝ) 3, ∀ j : ℤ,
        annulusIterateChart f (C i) (p i) (q i) j (U j x) =
          annulusIterateChart f (C i) (p i) (q i) (j + 1) x ∧
        ‖U j x - ((x : ℂ) + (annulusSliceHeight (p i) (q i) a b j : ℂ) * Complex.I)‖ < ε) :
    ∀ ε > (0 : ℝ), ∀ᶠ i in l.toFilter, Slices f (C i) (W i) (p i) (q i) a b ε := by
  obtain ⟨hf, _, _, _, _, ha, hb, hpq, _⟩ := ret
  intro ε hε
  filter_upwards [hpq, hC, hn, ht (ε/2) (half_pos hε)] with i hp hc he h
  exact (rescale_record_annulus hp.1 hp.2 ha hb ha hb hf.continuous hc hε
    (by simpa using half_pos hε) (by simpa using half_pos hε) h.1 h.2 he.1).2

theorem same_disk_setup {ι : Type} {l : Ultrafilter ι} {c : ℂ} {μ : ℂ → ℂ}
    {C : ι → ℂ → ℂ} {W : ι → Set ℂ} {p q : ι → ℕ} {a b : ℝ}
    {w ξ z : ι → ℂ} {φ ψ : ι → ℂ → ℂ} {r s : ι → ℝ}
    (hstand : Standing.Standing_value c μ) (hr : ∀ᶠ i in l.toFilter, 0 < r i)
    (hr₀ : Tendsto r l.toFilter (𝓝 0))
    (ret : ReturnData l (Exp.f c) univ C p q a b)
    (hAff : AffineLiftData l c r C p q w ξ (fun _ => 0) s)
    (hs : ∀ ε > (0 : ℝ), ∀ᶠ i in l.toFilter,
      Slices (Exp.f c) (C i) (W i) (p i) (q i) a b ε) :
    let f := Exp.f c
    let Φ := fun i => annulusPhi f (C i) univ (W i) (p i) (q i) a b
    let D := fun i => annulusInnerDisk (Φ i) (-1)
    (∀ᶠ i in l.toFilter, AnnulusNestingOn (Φ i) id (-3) 3 1) →
    (∀ᶠ i in l.toFilter, 0 ∉ closure (D i) ∧
      IsAnnulusRiemannCoordinate (D i) (z i) (φ i) (ψ i)) →
    (∀ᶠ i in l.toFilter, (f^[returnGCD (p i) (q i)]) (z i) = z i ∧
      ∀ y ∈ D i, (f^[p i]) y = y → y = z i) →
    ∃ K : Set ℂ, AffineLiftSetup l c μ r C p q w ξ (fun _ => 0) s
      a b (-3) 3 (-1) 1 univ K z φ ψ ∧
      ∀ᶠ i in l.toFilter, liftDisk f (C i) univ K (p i) (q i) a b (-1) = D i := by
  intro f Φ D hn hd hz
  have ⟨_, _, _, _, _, ha, hb, _⟩ := ret
  have hc : ∀ᶠ i in l.toFilter, UnivalentOn univ (C i) := by
    filter_upwards [hAff.2.2.1, hr] with i hi hri
    have hu := norm_ne_zero_iff.mp (hi.2.1.trans_ne one_ne_zero)
    have he (v : ℂ) : C i v = (r i : ℂ) * (w i + (s i : ℂ) * ξ i * v) := hi.2.2 v
    refine ⟨⟨isOpen_univ, fun v _ => ?_⟩, fun u _ v _ h => ?_⟩
    · rw [funext he]
      fun_prop
    · rw [he, he] at h
      exact mul_left_cancel₀ (mul_ne_zero (Complex.ofReal_ne_zero.mpr hi.1.ne') hu)
        (add_left_cancel (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hri.ne') h))
  obtain ⟨K, hP, hQ, hK⟩ := fixed_backward_neighborhood
    (a' := fun _ => a) (b' := fun _ => b) W ret
    (Eventually.of_forall fun _ => ⟨ha,hb⟩) tendsto_const_nhds hc hs
  let Ψ i := annulusPhi f (C i) univ K (p i) (q i) a b
  have heq : ∀ᶠ i in l.toFilter, ∀ X ∈ Icc (-3 : ℝ) 3,
      annulusInnerDisk (Ψ i) X = annulusInnerDisk (Φ i) X := by
    filter_upwards [hK] with i hi X hX
    have he : Φ i X = Ψ i X := hi.2.2 hX
    change Specs.YeChenExp.CAnnulusDef.annulusInnerDisk (Ψ i) X =
      Specs.YeChenExp.CAnnulusDef.annulusInnerDisk (Φ i) X
    unfold Specs.YeChenExp.CAnnulusDef.annulusInnerDisk
    unfold Specs.YeChenExp.CAnnulusDef.annulusCrossSection
    rw [he]
  refine ⟨K, ⟨?_,hAff⟩, heq.mono fun i hi => hi (-1) (by norm_num)⟩
  refine ⟨hstand, hr, hr₀, ret, ⟨by norm_num, subset_univ _⟩, by norm_num,
    by norm_num, ?_, subset_univ _, subset_univ _, hP, hQ, ?_⟩
  · intro M
    exact ⟨M + 1, mem_univ _, by linarith⟩
  filter_upwards [hK, hc, hn, hd, hz, heq] with i hk hci hni hdi hzi hi
  have hemb : Topology.IsEmbedding (annulusCylinderMap (Ψ i) (-3) 3) := by
    convert hni.1 using 1
    exact funext fun u => congrFun (hk.2.2 u.1.2).symm u.2
  have hsign := (hni.2.2.2 (-3) (by norm_num) 3 (by norm_num) (by norm_num)).1
  have hsign' : IsAnnulusInwardSign (-3) 3 (annulusInnerDisk (Ψ i)) 1 :=
    ⟨hsign.1, fun x hx y hy hxy => by rw [hi x hx, hi y hy]; exact hsign.2 x hx y hy hxy⟩
  have hDX : annulusInnerDisk (Ψ i) (-1) = D i := hi (-1) (by norm_num)
  refine ⟨hci, hk.1, hk.2.1, hemb, hsign', ?_, ?_, hzi.1, ?_⟩
  · change 0 ∉ closure (annulusInnerDisk (Ψ i) (-1))
    simpa only [hDX] using hdi.1
  · change IsAnnulusRiemannCoordinate (annulusInnerDisk (Ψ i) (-1)) (z i) (φ i) (ψ i)
    simpa only [hDX] using hdi.2
  · change ∀ y ∈ annulusInnerDisk (Ψ i) (-1), (f^[p i]) y = y → y = z i
    rw [hDX]
    exact hzi.2

def Completed {H : ℝ} (Φ : ℝ → AddCircle H → ℂ) (f : ℂ → ℂ)
    (T : ℕ) (w : ℂ) (A r s δ : ℝ) : Prop :=
  ∀ X ∈ Icc (-1 : ℝ) 0, ∀ u ∈ annulusCrossSection Φ X,
    ∃ m : ℕ, 0 < m ∧ m ≤ T ∧ ∃ Y : ℂ, ‖Y‖ ≤ 6 ∧ Y.re ≤ X + δ ∧
      (f^[m]) u / (r : ℂ) = w + (s : ℂ) * (w / (A : ℂ)) * Y

private theorem complete_one {c w : ℂ} {A r s a b ε δ : ℝ}
    {p q T : ℕ} {W : Set ℂ} (hp : 0 < p) (hq : 0 < q)
    (hT : returnTime p q = T) (ha : a ∈ Icc (1 : ℝ) 2) (hb : b ∈ Icc (1 : ℝ) 2)
    (hA : 0 < A) (hw : ‖w‖ = A) (hs : 0 < s)
    (he : ε ≤ 1) (hd : ε + ε ≤ δ) :
    let f := Exp.f c
    let C := recordChart r s w (w / (A : ℂ))
    let M := recordChartIterate c r s w (w / (A : ℂ)) T
    Slices f C W p q a b ε →
    (∀ Z : ℂ, ‖Z‖ ≤ 4 → ‖M Z - (Z + ((a-b : ℝ) : ℂ) * Complex.I)‖ < ε) →
    Completed (annulusPhi f C univ W p q a b) f T w A r s δ := by
  intro f C M hslice hM X hX u hu
  obtain ⟨j,v,_,hv,hval⟩ := crossSection_slice_point hp hq
    (zero_lt_one.trans_le ha.1) (zero_lt_one.trans_le hb.1) hu
  let Z := annulusSliceCoordinate f C univ W p q a b j X v
  have hz : ‖Z - ((X : ℂ) + (v : ℂ) * Complex.I)‖ < ε :=
    (hslice j X (Icc_subset_Icc (by norm_num) (by norm_num) hX) v ⟨hv.1,hv.2.le⟩).1
  have hv2 : v ≤ 2 := hv.2.le.trans (by
    change (if annulusTime p q j < q then a else b) ≤ 2
    split <;> first | exact ha.2 | exact hb.2)
  have hx1 : ‖(X : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_le.mpr ⟨hX.1, hX.2.trans zero_le_one⟩
  have hv' : ‖(v : ℂ) * Complex.I‖ ≤ 2 := by
    simpa [abs_of_nonneg hv.1] using hv2
  have hZ : ‖Z‖ ≤ 4 := by
    have h := norm_add_le (Z - ((X : ℂ) + (v : ℂ) * Complex.I))
      ((X : ℂ) + (v : ℂ) * Complex.I)
    rw [sub_add_cancel] at h
    linarith [norm_add_le (X : ℂ) ((v : ℂ) * Complex.I)]
  have hY := hM Z hZ
  have hab : ‖((a-b : ℝ) : ℂ) * Complex.I‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [ha.1,hb.2], by linarith [ha.2,hb.1]⟩
  have ht : annulusTime p q j < T := by
    rw [← hT]
    exact annulusTime_lt (by change 0 < p + q; omega) _
  refine ⟨T - annulusTime p q j, by omega, Nat.sub_le _ _, M Z, ?_, ?_, ?_⟩
  · have h := norm_add_le (M Z - (Z + ((a-b : ℝ) : ℂ) * Complex.I))
      (Z + ((a-b : ℝ) : ℂ) * Complex.I)
    rw [sub_add_cancel] at h
    linarith [norm_add_le Z (((a-b : ℝ) : ℂ) * Complex.I)]
  · have h₁ := (abs_lt.mp ((Complex.abs_re_le_norm _).trans_lt hz)).2
    have h₂ := (abs_lt.mp ((Complex.abs_re_le_norm _).trans_lt hY)).2
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, mul_zero, zero_mul, sub_zero, add_zero] at h₁ h₂
    linarith
  · have hn := div_ne_zero (norm_pos_iff.mp (show 0 < ‖w‖ by rwa [hw]))
      (Complex.ofReal_ne_zero.mpr hA.ne')
    have hlin := mul_ne_zero (Complex.ofReal_ne_zero.mpr hs.ne') hn
    have h := completed_value (l := 0) (z := u) (c := c) (r := r) (Z := Z)
      ht hlin hval
    simpa only [zero_add] using h

theorem completed_sections {ι : Type} {l : Filter ι} {c w : ℂ} {A a b : ℝ}
    {p q T : ι → ℕ} {r s : ι → ℝ} {W : ι → Set ℂ}
    (ha : a ∈ Icc (1 : ℝ) 2) (hb : b ∈ Icc (1 : ℝ) 2)
    (hA : 0 < A) (hw : ‖w‖ = A)
    (ht : ∀ᶠ i in l, 0 < p i ∧ 0 < q i ∧ returnTime (p i) (q i) = T i ∧ 0 < s i) :
    let f := Exp.f c
    let C := fun i => recordChart (r i) (s i) w (w / (A : ℂ))
    let M := fun i => recordChartIterate c (r i) (s i) w (w / (A : ℂ)) (T i)
    let Φ := fun i => annulusPhi f (C i) univ (W i) (p i) (q i) a b
    (∀ ε > (0 : ℝ), ∀ᶠ i in l, Slices f (C i) (W i) (p i) (q i) a b ε) →
    TendstoLocallyUniformly M (fun Z => Z + ((a-b : ℝ) : ℂ) * Complex.I) l →
    ∀ δ > (0 : ℝ), ∀ᶠ i in l, Completed (Φ i) f (T i) w A (r i) (s i) δ := by
  intro f C M Φ hslice hM δ hδ
  let ε := min 1 (δ/2)
  have hε : 0 < ε := lt_min zero_lt_one (half_pos hδ)
  have hu := tendstoLocallyUniformly_iff_forall_isCompact.mp hM
    (Metric.closedBall 0 4) (isCompact_closedBall _ _)
  filter_upwards [ht, hslice ε hε, Metric.tendstoUniformlyOn_iff.mp hu ε hε]
    with i hi hs hm
  refine complete_one (c := c) (r := r i) (W := W i) hi.1 hi.2.1 hi.2.2.1 ha hb
    hA hw hi.2.2.2 (min_le_left _ _) (by linarith [min_le_right (1:ℝ) (δ/2)]) hs ?_
  intro Z hZ
  rw [← dist_eq_norm, dist_comm]
  exact hm Z (by simpa [Metric.mem_closedBall] using hZ)

theorem completed_to_depth {H A r s δ : ℝ} {Φ : ℝ → AddCircle H → ℂ}
    {f : ℂ → ℂ} {T : ℕ} {w : ℂ}
    (hr : 0 < r) (hA : 0 < A) (hw : ‖w‖ = A)
    (hc : Completed Φ f T w A r s δ) :
    YeChenExp.ShortProof.SectionEstimate Φ f T r A s δ := by
  intro X hX v
  obtain ⟨m, hm, hm', Y, hy, hre, he⟩ := hc X hX (Φ X v) ⟨v,rfl⟩
  refine ⟨m,hm,hm',Y,hy,hre,?_⟩
  have hn := congrArg norm he
  have hf : w + (s : ℂ) * (w / (A : ℂ)) * Y =
      (w / (A : ℂ)) * ((A : ℂ) + (s : ℂ) * Y) := by
    have ha := Complex.ofReal_ne_zero.mpr hA.ne'
    field_simp
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, hf, norm_mul,
    norm_div, Complex.norm_real, Real.norm_of_nonneg hA.le, hw, div_self hA.ne', one_mul] at hn
  exact hn

open private normalized_affine koebe_growth_upper univalent_deriv_ne
  from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Koebe

abbrev Q := Complex.ofReal '' Icc (1 : ℝ) N
def DiskGeometry : Prop := D12Complex.IsDomain R ∧ (1 : ℂ) ∈ R ∧
  IsCompact Q ∧ Q ⊆ R ∧ ∀ v ∈ Q, Specs.YeChenExp.Base.disk v (1/2) ⊆ R

private theorem inward_norm {A s : ℝ} {w Y : ℂ} (hA : 1 ≤ A) (hw : ‖w‖ = A)
    (hs : 0 < s) (hs' : s < 1/100) (hy : ‖Y‖ ≤ 6) (hre : Y.re ≤ -1 + 1/8) :
    ‖w + (s : ℂ) * (w / (A : ℂ)) * Y‖ ≤ A - 0.6 * s := by
  have hA0 := zero_lt_one.trans_le hA
  have hAc := Complex.ofReal_ne_zero.mpr hA0.ne'
  have he : w + (s : ℂ) * (w / (A : ℂ)) * Y =
      (w / (A : ℂ)) * ((A : ℂ) + (s : ℂ) * Y) := by field_simp
  rw [he, norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hA0.le,
    hw, div_self hA0.ne', one_mul]
  have heq : ‖(A : ℂ) + (s : ℂ) * Y‖ ^ 2 =
      A ^ 2 + 2 * A * s * Y.re + s ^ 2 * ‖Y‖ ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hsq : ‖(A : ℂ) + (s : ℂ) * Y‖ ^ 2 ≤ (A - 0.6 * s)^2 := by
    rw [heq]
    have h1 := mul_le_mul_of_nonneg_left hre (show 0 ≤ 2*A*s by positivity)
    have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy 2) (sq_nonneg s)
    have h3 := mul_le_mul_of_nonneg_right hA hs.le
    have h4 := mul_lt_mul_of_pos_right hs' hs
    nlinarith only [h1,h2,h3,h4,hs]
  exact le_of_sq_le_sq hsq (by linarith)

private theorem short_move {B : ℂ → ℂ} {v : ℂ} {s : ℝ}
    (hB : UnivalentOn (Metric.ball v (1/2)) B) (hs : 0 < s)
    (hv : ‖(1 : ℂ) - v‖ ≤ 1/100) (hd : ‖deriv B v‖ ≤ 49 * s) :
    ‖B 1 - B v‖ ≤ 0.52 * s := by
  let ρ : ℝ := 1/2
  have hρ : 0 < ρ := by norm_num [ρ]
  let u := ((1 : ℂ) - v) / (ρ : ℂ)
  have hu : ‖u‖ ≤ 1/50 := by
    dsimp only [u]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hρ.le]
    exact (div_le_iff₀ hρ).mpr (by dsimp [ρ]; linarith)
  have hu' : u ∈ unitDisk := mem_ball_zero_iff.mpr (by linarith)
  have hc := koebe_growth_upper (normalized_affine hρ hB).1 hu'
  have hvu : v + (ρ : ℂ) * u = 1 := by
    dsimp [u]
    rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hρ.ne')]
    ring
  change ‖(B (v + (ρ : ℂ) * u) - B v) / ((ρ : ℂ) * deriv B v)‖ ≤ _ at hc
  rw [hvu, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le] at hc
  have hn := univalent_deriv_ne hρ hB (Metric.mem_ball_self hρ)
  have hq : ‖u‖ / (1 - ‖u‖)^2 ≤ 0.021 := by
    apply (div_le_iff₀ (pow_pos (by linarith : 0 < 1 - ‖u‖) 2)).mpr
    nlinarith [sq_nonneg ‖u‖]
  have hl := (div_le_iff₀ (mul_pos hρ (norm_pos_iff.mpr hn))).mp (hc.trans hq)
  dsimp [ρ] at hl
  linarith

abbrev orbitMap (c : ℂ) (r : ℝ) (J : ℂ → ℂ) (m : ℕ) (z : ℂ) :=
  ((Exp.f c)^[m]) (J z) / (r : ℂ)

def Control (c w : ℂ) (E : Set ℂ) (r s : ℝ) : Prop :=
  ∀ (J : ℂ → ℂ) (m : ℕ) (v : ℂ), J 1 ∈ E → 1 ≤ m → UnivalentOn R J →
    UnivalentOn R (orbitMap c r J m) → v ∈ Q →
    ‖orbitMap c r J m v - w‖ ≤ 6*s → ‖deriv (orbitMap c r J m) v‖ ≤ 49*s

theorem control_on_row {c w : ℂ} {μ : ℂ → ℂ} {Γ E : Set ℂ} {U : FreeUltrafilter}
    {r : ℕ → ℝ} {s : ℝ}
    (g : DiskGeometry) (reg : MRegime.MRegime c μ) (hb : CPuzzleDef.PuzzleBoundary c Γ)
    (hr : IsScale U r) (src : FirstEntrySource c Γ μ E) (hne : E.Nonempty)
    (hw : w ∈ MSingularSet.closedSingularSet c U r) (hs : 0 < s) :
    ∀ᶠ n in freeFilter U, Control c w E (r n) s := by
  obtain ⟨hd, h1, hQ, hsub, hball⟩ := g
  let Y := (ℂ → ℂ) × ℕ × ℂ
  let P (n : ℕ) (y : Y) :=
    y.1 1 ∈ E ∧ 1 ≤ y.2.1 ∧ UnivalentOn R y.1 ∧
    UnivalentOn R (orbitMap c (r n) y.1 y.2.1) ∧ y.2.2 ∈ Q ∧
    ‖orbitMap c (r n) y.1 y.2.1 y.2.2 - w‖ ≤ 6*s
  have h := row_derivative YeChenExp.liftDerivative_bound reg hb hr src hne hd h1
    hQ hsub (by norm_num : (0 : ℝ) < 1/2) hball hs
    (Y := Y) (P := P) (M := ‖w‖ + 6*s)
    (fun _ y => y.1) (fun _ y => y.2.1) (fun _ y => y.2.2)
    (fun _ _ => w) (fun _ _ => s) (by
      intro n y hy
      obtain ⟨he, ht, hj, hu, hv, he'⟩ := hy
      refine ⟨he, ht, hj, hu, hv, le_rfl, hw, ?_, he'⟩
      let z := orbitMap c (r n) y.1 y.2.1 y.2.2
      have hnorm := norm_add_le (z - w) w
      rw [sub_add_cancel] at hnorm
      change ‖z - w‖ ≤ _ at he'
      change ‖z‖ ≤ _
      linarith)
  filter_upwards [h] with n hn J m v hE hm hJ hu hv hdiff
  have hi := hn (J,m,v) ⟨hE,hm,hJ,hu,hv,hdiff⟩
  rw [show (24 / (1/2) + 1 : ℝ) = 49 by norm_num] at hi
  exact hi

theorem back_of_completed {H A r s : ℝ} {Φ : ℝ → AddCircle H → ℂ}
    {T : ℕ} {c w : ℂ} {E : Set ℂ} (g : DiskGeometry)
    (hA : 1 ≤ A) (hw : ‖w‖ = A) (hr : 0 < r) (hs : 0 < s) (hs' : s < 1/100)
    (hc : Completed Φ (Exp.f c) T w A r s (1/8))
    (hcon : Control c w E r s) :
    Back (Exp.f c) E (annulusInnerDisk Φ (-1)) A r s T := by
  intro J L hE hJ hJL hsafe l hl hhit
  by_contra hmiss
  obtain ⟨_, _, _, hsub, hball⟩ := g
  have hJl := iterate_univalent (show l ≤ L by omega) hJ hJL
  have hpath : ContinuousOn (fun v : ℝ => ((Exp.f c)^[l]) (J (v : ℂ))) (Icc 1 N) :=
    (show ContinuousOn (((Exp.f c)^[l]) ∘ J) R from fun z hz =>
      (hJl.1.2 z hz).continuousAt.continuousWithinAt).comp Complex.continuous_ofReal.continuousOn
      (fun v hv => hsub ⟨v,hv,rfl⟩)
  obtain ⟨v,hv,hcross⟩ := path_meets_cross_section (Φ := Φ)
    (by norm_num [N] : 1 ≤ N) hpath (by simpa only [Complex.ofReal_one] using hmiss) hhit
  obtain ⟨m,hm,hm',Y,hy,hre,he⟩ := hc (-1) (by norm_num) _ hcross
  let k := m + l
  have hk : k ≤ L := by dsimp [k]; omega
  let B := orbitMap c r J k
  have hu : UnivalentOn R B := rescaled_iterate_univalent hr.ne' hk hJ hJL
  have heq : B (v : ℂ) = w + (s : ℂ) * (w / (A : ℂ)) * Y := by
    change ((Exp.f c)^[m+l]) (J (v : ℂ)) / (r : ℂ) = _
    rw [iterate_add_apply]
    exact he
  have hA' := zero_lt_one.trans_le hA
  have hd : ‖B (v : ℂ) - w‖ ≤ 6*s := by
    rw [heq, add_sub_cancel_left, norm_mul, norm_mul, norm_div, hw, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg hs.le, Real.norm_of_nonneg hA'.le,
      div_self hA'.ne', mul_one, mul_comm s]
    exact mul_le_mul_of_nonneg_right hy hs.le
  have hvQ : (v : ℂ) ∈ Q := ⟨v,hv,rfl⟩
  have hder := hcon J k (v : ℂ) hE (by dsimp [k]; omega) hJ hu hvQ hd
  have hb : UnivalentOn (Metric.ball (v : ℂ) (1/2)) B :=
    ⟨⟨Metric.isOpen_ball, fun z hz => hu.1.2 z (hball _ hvQ hz)⟩, hu.2.mono (hball _ hvQ)⟩
  have hvdist : ‖(1 : ℂ) - (v : ℂ)‖ ≤ 1/100 := by
    rw [norm_sub_rev, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.mpr hv.1)]
    have hv' : v ≤ 1.01 := hv.2
    linarith
  have hmove := short_move hb hs hvdist hder
  have hlow : A - s^2 ≤ ‖B 1‖ := by
    change A - s^2 ≤ ‖((Exp.f c)^[k]) (J 1) / (r : ℂ)‖
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le]
    exact hsafe k hk
  have hup : ‖B (v : ℂ)‖ ≤ A - 0.6*s := heq.symm ▸ inward_norm hA hw hs hs' hy hre
  have hsum := norm_add_le (B 1 - B (v : ℂ)) (B (v : ℂ))
  rw [sub_add_cancel] at hsum
  nlinarith only [hlow, hup, hsum, hmove, hs, mul_lt_mul_of_pos_left hs' hs]

def Ready (c w : ℂ) (E : Set ℂ) (A r s τ : ℝ) (T : ℕ) : Prop :=
  0 < s ∧ s < 1/100 ∧
  ∃ (H : ℝ) (Φ : ℝ → AddCircle H → ℂ) (φ ψ : ℂ → ℂ),
    let D := annulusInnerDisk Φ (-1)
    let f := Exp.f c
    (∀ z ∈ Metric.ball w (s/2), (r : ℂ) * z ∈ D) ∧
    D12Complex.BiholomorphicPair D unitDisk φ ψ ∧
    (∀ x ∈ E, ∀ k : ℕ, (f^[k]) x ∈ D → (∀ j < k, (f^[j]) x ∉ D) →
      Safe f r A (s ^ 2) x (k + T) → Small f D φ x k T τ) ∧
    Completed Φ f T w A r s (1/8)

theorem freeze {c w : ℂ} {μ : ℂ → ℂ} {Γ E : Set ℂ} {U V : FreeUltrafilter}
    {r s : ℕ → ℝ} {T : ℕ × ℕ → ℕ} {A τ : ℝ}
    (g : DiskGeometry) (reg : MRegime.MRegime c μ) (hb : CPuzzleDef.PuzzleBoundary c Γ)
    (hr : IsScale U r) (src : FirstEntrySource c Γ μ E) (hne : E.Nonempty)
    (hA : 1 ≤ A) (hw : ‖w‖ = A) (hwB : w ∈ MSingularSet.closedSingularSet c U r)
    (hs : ∀ h, 0 < s h)
    (hT : ∀ h, (fun n => T (h,n)) ∈ Scales.effectiveTimes c U r)
    (hready : ∀ᶠ j in (freeFilter V).curry (freeFilter U),
      Ready c w E A (r j.2) (s j.1) τ (T j)) :
    ∃ (s₀ : ℝ) (T₀ : ℕ → ℕ), 0 < s₀ ∧ T₀ ∈ Scales.effectiveTimes c U r ∧
      ∀ᶠ n in freeFilter U, ∃ (D : Set ℂ) (φ : ℂ → ℂ),
        (∀ z ∈ Metric.ball w (s₀/2), (r n : ℂ) * z ∈ D) ∧
        Good (Exp.f c) E D φ A (r n) τ s₀ (T₀ n) := by
  let : (freeFilter V).NeBot := V.1.neBot
  obtain ⟨h, hh⟩ := (Filter.eventually_curry_iff.mp hready).exists
  refine ⟨s h, fun n => T (h,n), hs h, hT h, ?_⟩
  filter_upwards [hh, control_on_row g reg hb hr src hne hwB (hs h)] with n hn hcn
  obtain ⟨hs0, hs1, H, Φ, φ, ψ, hcover, hpair, hsmall, hc⟩ := hn
  exact ⟨annulusInnerDisk Φ (-1), φ, hcover, ⟨ψ,hpair⟩, hsmall,
    back_of_completed g hA hw (hr.1 n) hs0 hs1 hc hcn⟩

theorem fixed_ball :
    let R := Metric.ball (1 : ℂ) (3 / 4)
    let Q := Complex.ofReal '' Icc (1 : ℝ) N
    Specs.YeChenExp.L213.StretchNeighborhood R ∧ D12Complex.IsDomain R ∧ IsCompact Q ∧ Q ⊆ R ∧
    ∀ v ∈ Q, Specs.YeChenExp.Base.disk v (1 / 2) ⊆ R := by
  intro R Q
  have h1 : (1 : ℂ) ∈ R := Metric.mem_ball_self (by norm_num)
  have hcl : closure R ⊆ Metric.closedBall (1 : ℂ) (3 / 4) :=
    closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall
  have hQ (v : ℂ) (hv : v ∈ Q) : dist v 1 ≤ 1 / 100 := by
    obtain ⟨t, h, rfl⟩ := hv
    rw [dist_eq_norm, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.mpr h.1)]
    have ht : t ≤ 1.01 := h.2
    linarith
  refine ⟨⟨Metric.isOpen_ball, h1, (isCompact_closedBall _ _).of_isClosed_subset
    isClosed_closure hcl, ?_⟩,
    ⟨⟨1, h1⟩, Metric.isOpen_ball, (convex_ball _ _).isPreconnected⟩,
    isCompact_Icc.image Complex.continuous_ofReal, ?_, ?_⟩
  · intro z hz
    have hd := Metric.mem_closedBall.mp (hcl hz)
    rw [dist_eq_norm] at hd
    have hr := (Complex.abs_re_le_norm (z - 1)).trans hd
    rw [Complex.sub_re, Complex.one_re] at hr
    change 0 < z.re
    linarith [(abs_le.mp hr).1]
  · exact fun v hv => Metric.mem_ball.mpr ((hQ v hv).trans_lt (by norm_num))
  · intro v hv z hz
    have hdist : dist z v < 1 / 2 := Metric.mem_ball.mp hz
    exact Metric.mem_ball.mpr ((dist_triangle z v 1).trans_lt
      (by linarith [hQ v hv]))

end YeChenExp.FixedFinish
end

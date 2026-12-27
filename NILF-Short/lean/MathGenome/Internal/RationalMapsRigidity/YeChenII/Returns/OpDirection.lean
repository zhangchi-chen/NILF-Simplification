import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.OpDirection
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.LatIndependent
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Topology.Order.OrderClosed
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.LatTime
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtChooseBasis

import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.LatIndependent
open Filter Function Set
open scoped Topology

noncomputable section

namespace YeChenII
namespace OpDirection

open DiskSpec (S disk PlaneSphereUnivalentOn)
open RatdefsSpec (Rat ratIterate)

-- Floor rounding is sufficient for the horizontal corrections.
private def corrections (d : ℂ) (t : ℝ) (j : ℕ) : ℕ :=
  ⌊(j : ℝ) * |d.re| / |t|⌋₊

private lemma corrections_bounds (d : ℂ) {t : ℝ} (ht : t ≠ 0) (j : ℕ) :
    (corrections d t j : ℝ) * |t| ≤ (j : ℝ) * |d.re| ∧
    (j : ℝ) * |d.re| < ((corrections d t j : ℝ) + 1) * |t| := by
  have hp := abs_pos.mpr ht
  exact ⟨(le_div_iff₀ hp).mp (Nat.floor_le (by positivity)),
    (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one _)⟩

private def offset (d : ℂ) (t : ℝ) (j k : ℕ) : ℂ :=
  j • d + k • (t : ℂ)

private lemma offset_im (d : ℂ) (t : ℝ) (j k : ℕ) :
    (offset d t j k).im = (j : ℝ) * d.im := by
  simp [offset, nsmul_eq_mul, Complex.mul_im]

private lemma offset_bound {d : ℂ} {t L : ℝ} (ht : t ≠ 0) (hs : t * d.re ≤ 0)
    {j k : ℕ} (hm : (j : ℝ) * |d.im| ≤ L)
    (hab : abs ((j : ℝ) * |d.re| - (k : ℝ) * |t|) ≤ L) : ‖offset d t j k‖ ≤ 2 * L := by
  have heq : |(offset d t j k).re| = abs ((j : ℝ) * |d.re| - (k : ℝ) * |t|) := by
    simp only [offset, Complex.add_re, nsmul_eq_mul, Complex.mul_re,
      Complex.natCast_re, Complex.natCast_im, Complex.ofReal_re, zero_mul, sub_zero]
    rcases lt_or_gt_of_ne ht with ht' | ht'
    · have h := nonneg_of_mul_nonpos_right hs ht'
      rw [abs_of_neg ht', abs_of_nonneg h]
      congr 1
      ring
    · have h := nonpos_of_mul_nonpos_right hs ht'
      rw [abs_of_pos ht', abs_of_nonpos h, ← abs_neg ((j : ℝ) * d.re + (k : ℝ) * t)]
      congr 1
      ring
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [heq, offset_im, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ j from Nat.cast_nonneg j)]
  linarith

private def floorCount (L x : ℝ) : ℕ := max 1 ⌊L / |x|⌋₊

private lemma floorCount_bounds {L x : ℝ} (hi : x ≠ 0) (hL : |x| ≤ L) :
    L / 2 ≤ (floorCount L x : ℝ) * |x| ∧
    (floorCount L x : ℝ) * |x| ≤ L := by
  have hp := abs_pos.mpr hi
  have hx : 1 ≤ L / |x| := (le_div_iff₀ hp).2 (by simpa using hL)
  have he : floorCount L x = ⌊L / |x|⌋₊ :=
    max_eq_right ((Nat.one_le_floor_iff _).2 hx)
  have h₁ := (le_div_iff₀ hp).mp (Nat.floor_le (zero_le_one.trans hx) :
    (⌊L / |x|⌋₊ : ℝ) ≤ L / |x|)
  have h₂ := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one (L / |x|))
  have h₃ : (1 : ℝ) ≤ ⌊L / |x|⌋₊ := by exact_mod_cast (Nat.one_le_floor_iff _).2 hx
  rw [he]
  constructor
  · nlinarith
  · exact h₁

private lemma error_add {w w' y s : ℂ} {a b : ℝ}
    (h : ‖w - y‖ ≤ a) (h' : ‖w' - (w + s)‖ ≤ b) :
    ‖w' - (y + s)‖ ≤ a + b := by
  calc
    ‖w' - (y + s)‖ = ‖(w - y) + (w' - (w + s))‖ := by congr 1; ring
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add h h')

private lemma input_in_disk {x w v c : ℂ} {L E r : ℝ}
    (h : ‖w - (x + v)‖ ≤ E) (hv : ‖v‖ ≤ 3 * L)
    (hr : ‖x - c‖ + 3 * L + E < r) : w ∈ disk c r := by
  change dist w c < r
  rw [dist_eq_norm]
  calc
    ‖w - c‖ = ‖(x - c) + v + (w - (x + v))‖ := by congr 1; ring
    _ ≤ ‖x - c‖ + 3 * L + E := (norm_add_le _ _).trans
      (add_le_add ((norm_add_le (x - c) v).trans (add_le_add_right hv _)) h)
    _ < r := hr

-- Work backwards in counts. All actual iterates still go forwards.
private lemma strip_steps {X : Type*} (f : X → X) (P : ℂ → X) (U V : ℂ → ℂ)
    (p q : ℕ) (c x d : ℂ) (t L r ε : ℝ)
    (ht : t ≠ 0) (hs : t * d.re ≤ 0) (hdL : ‖d‖ ≤ L) (htL : |t| ≤ L)
    (he : 0 ≤ ε)
    (hU : ∀ z ∈ disk c r, (f^[p]) (P z) = P (U z) ∧ ‖U z - (z + d)‖ ≤ ε * ‖d‖)
    (hV : ∀ z ∈ disk c r, (f^[q]) (P z) = P (V z) ∧ ‖V z - (z + (t : ℂ))‖ ≤ ε * |t|) :
    ∀ j k : ℕ, (j : ℝ) * |d.im| ≤ L →
      abs ((j : ℝ) * |d.re| - (k : ℝ) * |t|) ≤ L →
      ‖x - c‖ + 3 * L + ε * ((j : ℝ) * ‖d‖ + (k : ℝ) * |t|) < r →
      ∃ w ∈ disk c r, (f^[j * p + k * q]) (P x) = P w ∧
        ‖w - (x + offset d t j k)‖ ≤ ε * ((j : ℝ) * ‖d‖ + (k : ℝ) * |t|) := by
  let E (j k : ℕ) := ε * ((j : ℝ) * ‖d‖ + (k : ℝ) * |t|)
  let Reached (j k : ℕ) := ∃ w ∈ disk c r, (f^[j * p + k * q]) (P x) = P w ∧
    ‖w - (x + offset d t j k)‖ ≤ E j k
  intro j k
  induction hn : j + k using Nat.strong_induction_on generalizing j k with
  | h n ih =>
    intro hm hb hr
    change ‖x - c‖ + 3 * L + E j k < r at hr
    change Reached j k
    have mem {w : ℂ} (hw : ‖w - (x + offset d t j k)‖ ≤ E j k) : w ∈ disk c r :=
      input_in_disk (L := L) hw ((offset_bound ht hs hm hb).trans (by linarith [norm_nonneg d])) hr
    have step (a b N : ℕ) (s : ℂ) (u : ℝ) (W : ℂ → ℂ) (hu : 0 ≤ u)
        (hW : ∀ z ∈ disk c r, (f^[N]) (P z) = P (W z) ∧ ‖W z - (z + s)‖ ≤ ε * u)
        (hdec : a + b < n) (ha : a ≤ j)
        (hab : abs ((a : ℝ) * |d.re| - (b : ℝ) * |t|) ≤ L)
        (hT : j * p + k * q = N + (a * p + b * q))
        (hoff : offset d t j k = offset d t a b + s)
        (hc : E j k = E a b + ε * u) : Reached j k := by
      have hm' := (mul_le_mul_of_nonneg_right
        (show (a : ℝ) ≤ j by exact_mod_cast ha) (abs_nonneg d.im)).trans hm
      obtain ⟨w, hw, hwf, hwE⟩ := ih (a + b) hdec a b rfl hm' hab
        (by change ‖x - c‖ + 3 * L + E a b < r; linarith [mul_nonneg he hu])
      obtain ⟨hf, hE⟩ := hW w hw
      have hnew : ‖W w - (x + offset d t j k)‖ ≤ E j k := by
        rw [hoff, hc, ← add_assoc]
        exact error_add hwE hE
      exact ⟨W w, mem hnew, by rw [hT, iterate_add_apply, hwf, hf], hnew⟩
    obtain ⟨hlo, hhi⟩ := abs_le.mp hb
    by_cases hLast : k ≠ 0 ∧ (j : ℝ) * |d.re| ≤ (k : ℝ) * |t|
    · obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hLast.1
      refine step j b q t |t| V (abs_nonneg _) hV (by omega) le_rfl ?_ ?_ ?_ ?_
      · have hsign := hLast.2
        push_cast at hlo hsign
        rw [abs_le]
        constructor <;> linarith [abs_nonneg t]
      · rw [Nat.succ_mul]
        ac_rfl
      · simp only [offset, succ_nsmul, add_assoc]
      · simp only [E, Nat.cast_succ]
        ring
    cases j with
    | zero =>
      have hk : k = 0 := by
        by_contra hk
        exact hLast ⟨hk, by rw [Nat.cast_zero, zero_mul]; positivity⟩
      subst k
      have hz : ‖x - (x + offset d t 0 0)‖ ≤ E 0 0 := by simp [offset, E]
      exact ⟨x, mem hz, by simp, hz⟩
    | succ a =>
      refine step a k p d ‖d‖ U (norm_nonneg _) hU (by omega) (Nat.le_succ _) ?_ ?_ ?_ ?_
      · have hsign : (k : ℝ) * |t| ≤ (a.succ : ℝ) * |d.re| := by
          by_cases hk : k = 0
          · rw [hk, Nat.cast_zero, zero_mul]
            positivity
          exact (lt_of_not_ge fun h => hLast ⟨hk, h⟩).le
        push_cast at hhi hsign
        rw [abs_le]
        constructor <;> linarith [abs_nonneg d.re, (Complex.abs_re_le_norm d).trans hdL]
      · rw [Nat.succ_mul]
        ac_rfl
      · simp only [offset, succ_nsmul]
        abel
      · simp only [E, Nat.cast_succ]
        ring

private lemma mixed_length {d : ℂ} {t L : ℝ} (ht : t ≠ 0) (hi : d.im ≠ 0)
    (hdL : ‖d‖ ≤ L) :
    ((floorCount L d.im : ℝ) * ‖d‖ + (corrections d t (floorCount L d.im) : ℝ) * |t|) ≤
      2 * L / (|(d.im)| / ‖d‖) := by
  have hd : 0 < ‖d‖ := (abs_pos.mpr hi).trans_le (Complex.abs_im_le_norm d)
  have hm := (floorCount_bounds hi ((Complex.abs_im_le_norm d).trans hdL)).2
  have hc := (corrections_bounds d ht (floorCount L d.im)).1
  have hb : (floorCount L d.im : ℝ) * |d.re| ≤ (floorCount L d.im : ℝ) * ‖d‖ := by
    gcongr
    exact Complex.abs_re_le_norm d
  rw [div_div_eq_mul_div, le_div_iff₀ (abs_pos.mpr hi)]
  calc
    _ ≤ (2 * ((floorCount L d.im : ℝ) * ‖d‖)) * |d.im| :=
      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    _ = ((floorCount L d.im : ℝ) * |d.im|) * (2 * ‖d‖) := by ring
    _ ≤ _ := by
      convert mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ 2 * ‖d‖) using 1
      ring


open LimitSpec (freeFilter chartInverse chartInverseDomain compDomain TendstoLocallyUniformlyOn)
open RtTranslationsSpec (TranslationDirectionsIndependent)

private lemma affine_disk {c z : ℂ} {a r : ℝ} (ha : 0 < a) :
    c + (a : ℂ) * z ∈ disk c r ↔ z ∈ disk 0 (r / a) := by
  change dist (c + (a : ℂ) * z) c < r ↔ dist z 0 < r / a
  simp only [dist_eq_norm, sub_zero, add_sub_cancel_left,
    norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le]
  rw [lt_div_iff₀ ha, mul_comm]

open private affine_univalent from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtChooseBasis

private lemma affine_chart {P : ℂ → S} {c : ℂ} {r a : ℝ} (ha : 0 < a)
    (hP : PlaneSphereUnivalentOn (disk c r) P) :
    PlaneSphereUnivalentOn (disk 0 (r / a)) (fun z => P (c + (a : ℂ) * z)) := by
  exact affine_univalent (a := c) Metric.isOpen_ball ha hP (fun _ hz => (affine_disk ha).2 hz)

private lemma rescale_witness {P : ℂ → S} {f : S → S} {j : ℕ} {c z w v : ℂ}
    {r L E : ℝ} (hL : 0 < L)
    (hw : w ∈ disk c r)
    (hiter : (f^[j]) (P (c + (L : ℂ) * z)) = P w)
    (herror : ‖w - ((c + (L : ℂ) * z) + v)‖ ≤ L * E) :
    ∃ y ∈ disk 0 (r / L), (f^[j]) (P (c + (L : ℂ) * z)) = P (c + (L : ℂ) * y) ∧
      dist y (z + v / (L : ℂ)) ≤ E := by
  let y := (w - c) / (L : ℂ)
  have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have hy : c + (L : ℂ) * y = w := by
    dsimp [y]
    field_simp
    ring
  refine ⟨y, (affine_disk hL).1 (hy.symm ▸ hw), hy.symm ▸ hiter, ?_⟩
  rw [dist_eq_norm, ← mul_le_mul_iff_right₀ hL]
  have he : (L : ℂ) * (y - (z + v / (L : ℂ))) = w - ((c + (L : ℂ) * z) + v) := by
    dsimp [y]
    field_simp
    ring
  rw [← he, norm_mul, Complex.norm_real, Real.norm_of_nonneg hL.le] at herror
  exact herror

private lemma conjugate_limit {f : S → S} {F : Filter ℕ} {R E : ℕ → ℝ}
    {Y : ℕ → ℂ → S} {p : ℕ → ℕ} {v : ℕ → ℂ} {A : ℂ}
    (hY : ∀ n, PlaneSphereUnivalentOn (disk 0 (R n)) (Y n))
    (hE : Tendsto E F (𝓝 0)) (hv : Tendsto v F (𝓝 A))
    (hstep : ∀ K : Set ℂ, IsCompact K → ∀ᶠ n in F, ∀ z ∈ K,
      z ∈ disk 0 (R n) ∧ ∃ y ∈ disk 0 (R n),
        (f^[p n]) (Y n z) = Y n y ∧ dist y (z + v n) ≤ E n) :
    TendstoLocallyUniformlyOn F dist
      (fun n => compDomain (disk 0 (R n)) ((f^[p n]) ∘ Y n)
        (chartInverseDomain (disk 0 (R n)) (Y n)))
      (fun n => chartInverse (disk 0 (R n)) (Y n) ∘ (f^[p n]) ∘ Y n)
      univ (fun z => z + A) := by
  constructor
  · intro K hK _
    filter_upwards [hstep K hK] with n hn
    intro z hz
    obtain ⟨hz', y, hy, heq, _⟩ := hn z hz
    exact ⟨hz', y, hy, heq.symm⟩
  · intro K hK _ δ hδ
    filter_upwards [hstep K hK, hE.eventually (gt_mem_nhds (half_pos hδ)),
      (Metric.tendsto_nhds.mp hv) (δ / 2) (half_pos hδ)] with n hn hnE hnV z hz
    obtain ⟨_, y, hy, heq, he⟩ := hn z hz
    change dist (chartInverse (disk 0 (R n)) (Y n) ((f^[p n]) (Y n z))) (z + A) < δ
    rw [heq, show chartInverse (disk 0 (R n)) (Y n) (Y n y) = y from
      (hY n).2.leftInvOn_invFunOn hy]
    apply (dist_triangle y (z + v n) (z + A)).trans_lt
    rw [dist_add_left]
    linarith

open private independent_of_det_ne from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtOrder

private lemma prefix_independent {A : ℂ} {B : ℝ}
    (hA : (1 / 2 : ℝ) ≤ |A.im|) (hB : (1 / 2 : ℝ) ≤ |B|) :
    TranslationDirectionsIndependent A (A + (B : ℂ)) := by
  have hdet : (1 / 4 : ℝ) ≤ |RtTranslationsSpec.translationDet A (A + (B : ℂ))| := by
    rw [show RtTranslationsSpec.translationDet A (A + (B : ℂ)) = -(A.im * B) by
      simp [RtTranslationsSpec.translationDet]
      ring, abs_neg, abs_mul]
    nlinarith
  exact independent_of_det_ne (abs_pos.mp (lt_of_lt_of_le (by norm_num) hdet))


open LimitSpec (FreeUltrafilter ScaleIsBigO)
open RtTranslationsSpec (TwoTranslationLimits)

private lemma ratio_limit (F : FreeUltrafilter) {e angle : ℕ → ℝ}
    (he : ∀ n, 0 < e n) (hangle : ∀ n, 0 ≤ angle n)
    (h : ¬ ScaleIsBigO (freeFilter F) angle e) :
    Tendsto (fun n => e n / angle n) (freeFilter F) (𝓝 0) ∧
      ∀ᶠ n in freeFilter F, 0 < angle n := by
  have bad (C : ℝ) : ∀ᶠ n in freeFilter F, C * e n < angle n := by
    have hbad : ∀ᶠ n in freeFilter F, ¬ angle n ≤ C * e n := by
      apply (Ultrafilter.eventually_not (f := F.val)).2
      intro hC
      apply h
      refine ⟨Eventually.of_forall he, Asymptotics.IsBigO.of_bound C ?_⟩
      filter_upwards [hC] with n hn
      simpa [Real.norm_of_nonneg (he n).le, Real.norm_of_nonneg (hangle n)] using hn
    exact hbad.mono fun _ hn => lt_of_not_ge hn
  have hpos : ∀ᶠ n in freeFilter F, 0 < angle n := by simpa using bad 0
  refine ⟨Metric.tendsto_nhds.2 ?_, hpos⟩
  intro δ hδ
  filter_upwards [bad (1 / δ), hpos] with n hn hp
  rw [dist_zero_right, Real.norm_of_nonneg (div_nonneg (he n).le (hangle n)),
    div_lt_iff₀ hp]
  have hb : e n / δ < angle n := by simpa [div_eq_mul_inv, mul_comm] using hn
  linarith [(div_lt_iff₀ hδ).mp hb]

end OpDirection

open OpDirection
open LimitSpec (freeFilter)
open RtTranslationsSpec (TwoTranslationLimits)
open DiskSpec (disk PlaneSphereUnivalentOn)

open DiskSpec (S)
open RatdefsSpec (Rat ratIterate)
open LimitSpec (FreeUltrafilter ScaleIsBigO)
open CoefficientSpec (SphereCoefficient CoefficientTendstoLocallyL1 planeSphereBeltramiPull)
open FieldsSpec (NormalizedJuliaField)

private theorem angle_from_local_returns
    (source : OpDirectionSpec.oppositeStepDirection_type ∨
      LatIndependentSpec.limitingTranslationsDependent_type) :
  ∀ {deg : ℕ} {hd : 2 ≤ deg} {f : Rat deg} {μ : SphereCoefficient univ}
    (F : FreeUltrafilter) (r : ℝ) (P : ℕ → ℂ → S) (center : ℕ → ℂ)
    (p q : ℕ → ℕ) (U V : ℕ → ℂ → ℂ) (d : ℕ → ℂ) (t e : ℕ → ℝ) (ν : ℂ),
    let l := freeFilter F
    let L := fun n => max ‖d n‖ |t n|
    let Y := fun n z => P n (center n + (L n : ℂ) * z)
    NormalizedJuliaField hd f μ → 0 < r →
    (∀ n, PlaneSphereUnivalentOn (disk (center n) r) (P n) ∧
      0 < p n ∧ 0 < q n ∧ d n ≠ 0 ∧ t n ≠ 0 ∧ 0 < e n ∧ t n * (d n).re ≤ 0) →
    Tendsto e l (𝓝 0) → Tendsto L l (𝓝 0) →
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in l, ∀ z ∈ disk (center n) (r / 2),
      ratIterate f (p n) (P n z) = P n (U n z) ∧
      ratIterate f (q n) (P n z) = P n (V n z) ∧
      ‖U n z - (z + d n)‖ ≤ C * e n * ‖d n‖ ∧
      ‖V n z - (z + (t n : ℂ))‖ ≤ C * e n * |t n|) →
    ν ≠ 0 →
    CoefficientTendstoLocallyL1 l (fun n => disk 0 (r / L n))
      (fun n => planeSphereBeltramiPull (Y n) μ) univ (fun _ => ν) →
    ScaleIsBigO l (fun n => |(d n).im| / ‖d n‖) e := by
  intro deg hd f μ F r P c p q U V d t e ν
  dsimp only
  intro hfield hr hdata he hLzero hsteps hν hcoeff
  rcases source with dir | hind
  · refine dir F r P c p q U V d t e ν hfield hr hdata he hLzero ?_ hν hcoeff
    obtain ⟨C, hC, hsteps⟩ := hsteps
    refine ⟨C, hC, ?_⟩
    have he' : ∀ᶠ n in freeFilter F, C * e n < 1 :=
      (he.const_mul C).eventually_lt_const (by simp)
    filter_upwards [hsteps, he', hLzero.eventually_lt_const
      (show 0 < r / 4 by positivity)] with n hn hCe hL z hz
    obtain ⟨hu, hv, hdu, hdv⟩ := hn z hz
    have keep (w u : ℂ) (hb : ‖u‖ ≤ max ‖d n‖ |t n|)
        (hw : ‖w - (z + u)‖ ≤ C * e n * ‖u‖) : w ∈ disk (c n) r := by
      have hb' := hw.trans (mul_le_of_le_one_left (norm_nonneg u) hCe.le)
      have h₁ := dist_triangle w (z + u) (c n)
      have h₂ := dist_triangle (z + u) z (c n)
      rw [dist_eq_norm w (z + u)] at h₁
      rw [dist_eq_norm (z + u) z, add_sub_cancel_left] at h₂
      change dist z (c n) < r / 2 at hz
      change dist w (c n) < r
      linarith only [h₁, h₂, hb, hb', hL, hz]
    refine ⟨keep (U n z) (d n) (le_max_left ..) hdu,
      keep (V n z) (t n : ℂ) ?_ ?_, hu, hv, hdu, hdv⟩
    · simpa only [Complex.norm_real, Real.norm_eq_abs] using le_max_right ‖d n‖ |t n|
    · simpa only [Complex.norm_real, Real.norm_eq_abs] using hdv
  by_contra hfail
  let l := freeFilter F
  let : l.NeBot := F.val.neBot
  let L := fun n => max ‖d n‖ |t n|
  let angle := fun n => |(d n).im| / ‖d n‖
  have hdL (n : ℕ) : ‖d n‖ ≤ L n := le_max_left _ _
  have htL (n : ℕ) : |t n| ≤ L n := le_max_right _ _
  have hL (n : ℕ) : 0 < L n := (norm_pos_iff.mpr (hdata n).2.2.2.1).trans_le (hdL n)
  have ht (n : ℕ) : t n ≠ 0 := (hdata n).2.2.2.2.1
  have hep (n : ℕ) : 0 < e n := (hdata n).2.2.2.2.2.1
  have hs (n : ℕ) : t n * (d n).re ≤ 0 := (hdata n).2.2.2.2.2.2
  have hangle0 (n : ℕ) : 0 ≤ angle n := div_nonneg (abs_nonneg _) (norm_nonneg _)
  obtain ⟨hratio, hangle⟩ := ratio_limit F hep hangle0 hfail
  have him : ∀ᶠ n in l, (d n).im ≠ 0 := by
    filter_upwards [hangle] with n hn hz
    change 0 < angle n at hn
    simp [angle, hz] at hn
  obtain ⟨C, hC, hsteps⟩ := hsteps
  let E := fun n => (2 * C) * (e n / angle n) + C * e n
  have hE : Tendsto E l (𝓝 0) := by
    simpa only [mul_zero, add_zero] using (hratio.const_mul (2 * C)).add (he.const_mul C)
  have hEn (n : ℕ) : 0 ≤ E n :=
    add_nonneg (mul_nonneg (by positivity) (div_nonneg (hep n).le (hangle0 n)))
      (mul_nonneg hC (hep n).le)
  let m := fun n => floorCount (L n) (d n).im
  let k := fun n => floorCount (L n) (t n)
  let N := fun n => corrections (d n) (t n) (m n)
  let τ (n u : ℕ) := m n * p n + (N n + u) * q n
  let a (n u : ℕ) := offset (d n) (t n) (m n) (N n + u) / (L n : ℂ)
  let b (n : ℕ) := (k n : ℝ) * t n / L n
  let R := fun n => r / L n
  let Y := fun n z => P n (c n + (L n : ℂ) * z)
  have hY (n : ℕ) : PlaneSphereUnivalentOn (disk 0 (R n)) (Y n) :=
    affine_chart (hL n) (hdata n).1
  have hm (n : ℕ) (hi : (d n).im ≠ 0) :=
    floorCount_bounds hi ((Complex.abs_im_le_norm (d n)).trans (hdL n))
  have hk (n : ℕ) := floorCount_bounds (ht n) (htL n)
  have hlen (n u : ℕ) (hu : u ≤ k n) : (u : ℝ) * |t n| ≤ L n :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hu) (abs_nonneg _)).trans (hk n).2
  have hstrip (n u : ℕ) (hu : u ≤ k n) :
      abs ((m n : ℝ) * |(d n).re| - ((N n + u : ℕ) : ℝ) * |t n|) ≤ L n := by
    obtain ⟨hlo, hhi⟩ := corrections_bounds (d n) (ht n) (m n)
    rw [abs_le, Nat.cast_add]
    dsimp only [N]
    constructor <;> linarith [hlen n u hu, htL n, mul_nonneg (Nat.cast_nonneg (α := ℝ) u)
      (abs_nonneg (t n))]
  have hb (n : ℕ) : (1 / 2 : ℝ) ≤ |b n| ∧ |b n| ≤ 1 := by
    dsimp only [b]
    rw [abs_div, abs_mul, abs_of_pos (hL n), abs_of_nonneg (Nat.cast_nonneg (k n)),
      le_div_iff₀ (hL n), div_le_iff₀ (hL n)]
    simpa [div_eq_mul_inv, mul_comm] using hk n
  let Z := fun n => (a n 0, b n)
  have hZ : ∀ᶠ n in l, Z n ∈ (Metric.closedBall (0 : ℂ) 2) ×ˢ (Metric.closedBall (0 : ℝ) 1) := by
    filter_upwards [him] with n hi
    change a n 0 ∈ Metric.closedBall 0 2 ∧ b n ∈ Metric.closedBall 0 1
    simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    refine ⟨?_, (hb n).2⟩
    simp only [a, norm_div, Complex.norm_real, Real.norm_of_nonneg (hL n).le]
    exact (div_le_iff₀ (hL n)).2
      (offset_bound (ht n) (hs n) (hm n hi).2 (hstrip n 0 (Nat.zero_le _)))
  obtain ⟨⟨A, B⟩, _, hAB⟩ :=
    ((isCompact_closedBall (0 : ℂ) 2).prod (isCompact_closedBall (0 : ℝ) 1)).ultrafilter_le_nhds'
      (F.val.map Z) hZ
  change Tendsto Z l (𝓝 (A, B)) at hAB
  have hA : Tendsto (fun n => a n 0) l (𝓝 A) := hAB.fst_nhds
  have hB : Tendsto b l (𝓝 B) := hAB.snd_nhds
  have hAlow : (1 / 2 : ℝ) ≤ |A.im| := by
    apply ge_of_tendsto (continuous_abs.continuousAt.tendsto.comp
      (Complex.continuous_im.continuousAt.tendsto.comp hA))
    filter_upwards [him] with n hi
    change (1 / 2 : ℝ) ≤ |(a n 0).im|
    simp only [a, Complex.div_ofReal_im, offset_im, abs_div, abs_mul,
      abs_of_nonneg (show (0 : ℝ) ≤ m n from Nat.cast_nonneg _), abs_of_pos (hL n)]
    rw [le_div_iff₀ (hL n)]
    simpa [div_eq_mul_inv, mul_comm] using (hm n hi).1
  have hBlow : (1 / 2 : ℝ) ≤ |B| :=
    ge_of_tendsto (continuous_abs.continuousAt.tendsto.comp hB)
      (Eventually.of_forall fun n => (hb n).1)
  have hsum : Tendsto (fun n => a n (k n)) l (𝓝 (A + (B : ℂ))) := by
    apply (hA.add ((Complex.continuous_ofReal.tendsto B).comp hB)).congr'
    filter_upwards with n
    change a n 0 + (b n : ℂ) = a n (k n)
    simp only [a, offset, add_nsmul, add_div, add_assoc]
    simp [b, nsmul_eq_mul]
  -- The estimate covers the two readouts and every horizontal prefix between them.
  have hlocal : ∀ K : Set ℂ, IsCompact K → ∀ᶠ n in l, ∀ z ∈ K,
      z ∈ disk 0 (R n) ∧ ∀ u ≤ k n, ∃ y ∈ disk 0 (R n),
        (f.val^[τ n u]) (Y n z) = Y n y ∧ dist y (z + a n u) ≤ E n := by
    intro K hK
    obtain ⟨M, hM⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
    have hsmall : ∀ᶠ n in l, (M + 3 + E n) * L n < r / 2 := by
      have hlim : Tendsto (fun n => (M + 3 + E n) * L n) l (𝓝 0) := by
        simpa only [add_zero, mul_zero] using
          (tendsto_const_nhds.add hE).mul hLzero
      exact hlim.eventually (gt_mem_nhds (half_pos hr))
    filter_upwards [hsteps, him, hsmall] with n hn hi hnsmall z hz
    let x := c n + (L n : ℂ) * z
    have hxnorm : ‖x - c n‖ = L n * ‖z‖ := by
      simp [x, Complex.norm_real, Real.norm_of_nonneg (hL n).le]
    have hznorm : ‖z‖ ≤ M := by simpa [Metric.mem_closedBall] using hM hz
    have hxsmall : ‖x - c n‖ + 3 * L n + L n * E n < r / 2 := by
      rw [hxnorm]
      have hb := mul_le_mul_of_nonneg_left hznorm (hL n).le
      nlinarith
    have hxbase : x ∈ disk (c n) r := by
      change dist x (c n) < r
      rw [dist_eq_norm]
      have hb := mul_nonneg (hL n).le (hEn n)
      linarith [(hL n).le]
    have hU : ∀ z ∈ disk (c n) (r / 2),
        (f.val^[p n]) (P n z) = P n (U n z) ∧ ‖U n z - (z + d n)‖ ≤ C * e n * ‖d n‖ :=
      fun z hz => ⟨(hn z hz).1, (hn z hz).2.2.1⟩
    have hV : ∀ z ∈ disk (c n) (r / 2),
        (f.val^[q n]) (P n z) = P n (V n z) ∧ ‖V n z - (z + (t n : ℂ))‖ ≤ C * e n * |t n| :=
      fun z hz => ⟨(hn z hz).2.1, (hn z hz).2.2.2⟩
    have hce : 0 ≤ C * e n := mul_nonneg hC (hep n).le
    refine ⟨(affine_disk (hL n)).1 hxbase, ?_⟩
    intro u hu
    have hlen' : (m n : ℝ) * ‖d n‖ + ((N n + u : ℕ) : ℝ) * |t n| ≤
        2 * L n / angle n + L n := by
      rw [Nat.cast_add, add_mul, ← add_assoc]
      exact add_le_add (mixed_length (ht n) hi (hdL n)) (hlen n u hu)
    have hcost : C * e n * ((m n : ℝ) * ‖d n‖ + ((N n + u : ℕ) : ℝ) * |t n|) ≤
        L n * E n := by
      apply (mul_le_mul_of_nonneg_left hlen' hce).trans_eq
      dsimp only [E]
      ring
    obtain ⟨y, hy, hyf, hyE⟩ := strip_steps f.val (P n) (U n) (V n) (p n) (q n)
      (c n) x (d n) (t n) (L n) (r / 2) (C * e n)
      (ht n) (hs n) (hdL n) (htL n) hce hU hV
      (m n) (N n + u) (hm n hi).2 (hstrip n u hu)
      (lt_of_le_of_lt (add_le_add_right hcost _) hxsmall)
    have hymem : y ∈ disk (c n) r := (show dist y (c n) < r / 2 from hy).trans (half_lt_self hr)
    exact rescale_witness (hL n) hymem hyf (hyE.trans hcost)
  have htwo : TwoTranslationLimits l hd f μ R Y (fun n => τ n 0) (fun n => τ n (k n))
      A (A + (B : ℂ)) ν := by
    refine ⟨hfield, ?_, conjugate_limit hY hE hA ?_, conjugate_limit hY hE hsum ?_, hν, hcoeff⟩
    · intro n
      have hm' : 0 < m n := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
      have hτ (u : ℕ) : 0 < τ n u := Nat.add_pos_left (Nat.mul_pos hm' (hdata n).2.1) _
      exact ⟨div_pos hr (hL n), hY n, hτ 0, hτ (k n)⟩
    · intro K hK
      exact (hlocal K hK).mono fun _ hn z hz => ⟨(hn z hz).1, (hn z hz).2 0 (Nat.zero_le _)⟩
    · intro K hK
      exact (hlocal K hK).mono fun n hn z hz => ⟨(hn z hz).1, (hn z hz).2 (k n) le_rfl⟩
  exact hind F htwo (prefix_independent hAlow hBlow)

/-- The angle estimate of Lemma 11.3, conditional on Proposition 9.1. -/
theorem oppositeStepDirection_conditional :
    LatIndependentSpec.limitingTranslationsDependent_type →
      OpDirectionSpec.oppositeStepDirection_type := by
  intro hind deg hd f μ F r P c p q U V d t e ν
  dsimp only
  intro hfield hr hdata he hLzero hsteps hν hcoeff
  refine angle_from_local_returns (.inr hind) F r P c p q U V d t e ν
    hfield hr hdata he hLzero ?_ hν hcoeff
  obtain ⟨C, hC, hsteps⟩ := hsteps
  exact ⟨C, hC, hsteps.mono fun _ hn z hz => (hn z hz).2.2⟩

end YeChenII

theorem _root_.«YeChenII».«oppositeStepDirection» : _root_.«YeChenII».«OpDirectionSpec».«oppositeStepDirection_type» :=
  @_root_.«YeChenII».«oppositeStepDirection_conditional» (@_root_.«YeChenII».«limitingTranslationsDependent»)

import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.L241
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.L234
import Mathlib.Analysis.Complex.LocallyUniformLimit

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.L232
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LRecordPair
noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped Topology
open Specs.YeChenExp
open Specs.YeChenExp.Base Specs.YeChenExp.CPuzzleDef Specs.YeChenExp.CWidthDef
open Specs.YeChenExp.LEntries Specs.YeChenExp.LMarkedBranches Specs.YeChenExp.Limits
open Specs.YeChenExp.Scales Specs.YeChenExp.L232 Specs.YeChenExp.LRecordCommute
open Specs.YeChenExp.LRecordPair Specs.YeChenExp.L234

namespace YeChenExp

open private relative_width_antitone from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.L191

private theorem free_neBot (U : FreeUltrafilter) : NeBot (freeFilter U) :=
  U.1.neBot

private theorem on_rows {U V : FreeUltrafilter} {P : ℕ × ℕ → Prop}
    (h : ∀ i, ∀ᶠ n in freeFilter U, P (i, n)) :
    ∀ᶠ k in jointFilter (freeFilter V) (freeFilter U), P k :=
  eventually_curry_iff.2 (Eventually.of_forall h)

private theorem row_limit {U V : FreeUltrafilter} {X : Type*} [TopologicalSpace X]
    {f : ℕ × ℕ → X} {a : X}
    (h : ∀ i, Tendsto (fun n => f (i, n)) (freeFilter U) (𝓝 a)) :
    Tendsto f (jointFilter (freeFilter V) (freeFilter U)) (𝓝 a) :=
  fun _ hS => on_rows (fun i => h i hS)

private theorem first_hit {c : ℂ} {r : ℝ} {α : ℝ} {x : ℂ}
    (h : ∃ k : ℕ, 1 ≤ k ∧ ‖(Exp.f c)^[k] x‖ ≤ α * r) :
    let S := {k : ℕ | 1 ≤ k ∧ ‖(Exp.f c)^[k] x‖ ≤ α * r}
    sInf S ∈ S ∧ ∀ j : ℕ, 1 ≤ j → j < sInf S → α * r < ‖(Exp.f c)^[j] x‖ := by
  dsimp
  exact ⟨Nat.sInf_mem h, fun j hj hjQ => lt_of_not_ge fun hb =>
    (not_le_of_gt hjQ) (Nat.sInf_le ⟨hj, hb⟩)⟩

private theorem minimum_le {c : ℂ} {r : ℕ → ℝ} {n i j : ℕ} {z : ℂ} (hj : j ≤ i) :
    forwardMinimum c r n i z ≤ ‖Scales.rescaledIterate c r (fun _ => j) n z‖ :=
  Finset.inf'_le _ (Finset.mem_range.2 (Nat.lt_succ_of_le hj))

private theorem minimum_nonneg (c : ℂ) (r : ℕ → ℝ) (n i : ℕ) (z : ℂ) :
    0 ≤ forwardMinimum c r n i z :=
  Finset.le_inf' _ _ (fun _ _ => norm_nonneg _)

private theorem rescaled_lag_iterate (c x : ℂ) (r : ℝ) (q j i : ℕ)
    (hr : r ≠ 0) (hj : j ≤ q) (hi : i ≤ j) :
    Scales.rescaledIterate c (fun _ => r) (fun _ => i) 0 (rescaledLagPoint c x r q j) =
      rescaledLagPoint c x r q (j - i) := by
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  simp only [Scales.rescaledIterate, LMarkedBranches.rescaledLagPoint,
    CPuzzleDef.lagPoint]
  rw [mul_div_cancel₀ _ hr']
  rw [← Function.iterate_add_apply, show i + (q - j) = q - (j - i) by omega]

/-- Locally uniform convergence in the width chart bounds the increment of the error. -/
private theorem derivative_error {ι : Type*} {l : Filter ι} {A : ι → ℂ → ℂ} {d : ℝ}
    (hd : 0 < d) (hA : ∀ k, Differentiable ℂ (A k))
    (hconv : CompactConvergesOn l (fun _ => disk 0 d) (disk 0 d) A id) :
    ∀ ε > (0 : ℝ), ∀ᶠ k in l, ∀ z₁ ∈ closedBall (0 : ℂ) (d / 2),
      ∀ z₂ ∈ closedBall (0 : ℂ) (d / 2),
        ‖(A k z₁ - z₁) - (A k z₂ - z₂)‖ ≤ ε * ‖z₁ - z₂‖ := by
  have hl : TendstoLocallyUniformlyOn A id l (disk 0 d) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).2
      (fun K hKV hK => (hconv hK hKV).2)
  have hld := hl.deriv (Eventually.of_forall fun k => (hA k).differentiableOn) isOpen_ball
  have hs : closedBall (0 : ℂ) (d / 2) ⊆ disk 0 d :=
    closedBall_subset_ball (by linarith)
  have hu := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).1 hld _ hs
    (isCompact_closedBall _ _)
  intro ε hε
  filter_upwards [(Metric.tendstoUniformlyOn_iff.1 hu) ε hε] with k hk z₁ hz₁ z₂ hz₂
  apply Convex.norm_image_sub_le_of_norm_deriv_le
    (f := fun z => A k z - z) (fun z _ => (hA k z).sub differentiableAt_id) _ (convex_closedBall (0 : ℂ) (d / 2)) hz₂ hz₁
  intro z hz
  have h := (hk z hz).le
  change ‖deriv (A k - id) z‖ ≤ ε
  rw [deriv_sub (hA k z) differentiableAt_id, deriv_id]
  simpa [Function.comp_apply, dist_eq_norm, norm_sub_rev] using h

/-- Transport the width-chart estimate to the smaller record-distance chart. The
known orbit value at the lagged point determines the translation constant. -/
private theorem rescale_forward {ι : Type*} {l : Filter ι} {B : ι → ℂ → ℂ}
    {w v : ℂ} {a Y : ι → ℂ} {s e : ι → ℝ} {d : ℝ}
    (hd : 0 < d) (hB : ∀ k, Differentiable ℂ (B k))
    (hse : ∀ᶠ k in l, 0 < s k ∧ 0 < e k)
    (ht : Tendsto (fun k => s k / e k) l (𝓝 0))
    (ho : Tendsto (fun k => (a k - w) / (s k : ℂ)) l (𝓝 0))
    (hv : Tendsto (fun k => (Y k - a k) / (s k : ℂ)) l (𝓝 v))
    (hY : ∀ᶠ k in l, B k (Y k) = a k)
    (hA : CompactConvergesOn l (fun _ => disk 0 d) (disk 0 d)
      (fun k z => (B k (a k + (e k : ℂ) * z) - a k) / (e k : ℂ)) id) :
    TendstoLocallyUniformlyOn (fun k z => (B k (w + (s k : ℂ) * z) - w) / (s k : ℂ))
      (fun z => z - v) l univ := by
  let A (k : ι) (z : ℂ) := (B k (a k + (e k : ℂ) * z) - a k) / (e k : ℂ)
  let t (k : ι) : ℂ := (s k : ℂ) / (e k : ℂ)
  let o (k : ι) := (a k - w) / (s k : ℂ)
  let u (k : ι) := (Y k - a k) / (s k : ℂ)
  have ht' : Tendsto t l (𝓝 0) := by
    have ht0 := Complex.continuous_ofReal.continuousAt (x := 0) |>.tendsto.comp ht
    change Tendsto (fun k => ((s k / e k : ℝ) : ℂ)) l (𝓝 (0 : ℂ)) at ht0
    simpa only [t, Complex.ofReal_div] using ht0
  have hdiff : ∀ k, Differentiable ℂ (A k) := by
    intro k
    exact (((hB k).comp ((differentiable_const _).add ((differentiable_const _).mul
      differentiable_id))).sub_const _).div_const _
  apply (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).2
  intro K _ hK
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  let C := max 0 R + ‖v‖ + 3
  have hC : 0 < C := by dsimp [C]; positivity
  apply Metric.tendstoUniformlyOn_iff.2
  intro ε hε
  have hδ : 0 < ε / (2 * C) := by positivity
  have hτ : 0 < d / (2 * C) := by positivity
  have hvε : ∀ᶠ k in l, ‖u k - v‖ < min 1 (ε / 2) :=
    (Metric.tendsto_nhds.1 hv (min 1 (ε / 2)) (lt_min zero_lt_one (by positivity))).mono
      (fun _ h => by simpa only [dist_eq_norm] using h)
  have ho1 : ∀ᶠ k in l, ‖o k‖ < 1 := by
    simpa only [dist_eq_norm, sub_zero] using Metric.tendsto_nhds.1 ho 1 zero_lt_one
  have htδ : ∀ᶠ k in l, ‖t k‖ < d / (2 * C) := by
    simpa only [dist_eq_norm, sub_zero] using Metric.tendsto_nhds.1 ht' _ hτ
  filter_upwards [derivative_error hd hdiff hA _ hδ, hse, hY, hvε, ho1, htδ]
    with k hD hk hBY hu ho' ht'' z hz
  have hs : (s k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.1.ne'
  have he : (e k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.2.ne'
  have hzR : ‖z‖ ≤ R := by simpa [mem_closedBall, dist_eq_norm] using hR hz
  have hu1 : ‖u k - v‖ < 1 := lt_of_lt_of_le hu (min_le_left _ _)
  have hub : ‖u k‖ ≤ ‖v‖ + 1 := by
    have hh := norm_sub_le (u k - v) (-v)
    rw [sub_neg_eq_add, sub_add_cancel, norm_neg] at hh
    linarith
  have hzsub : ‖z - o k‖ ≤ C :=
    (norm_sub_le _ _).trans (by dsimp [C]; linarith [le_max_right 0 R, norm_nonneg v])
  have huz : ‖z - o k - u k‖ ≤ C :=
    (norm_sub_le _ _).trans (by
      have hh := norm_sub_le z (o k)
      dsimp [C]
      linarith [le_max_right 0 R])
  have huc : ‖u k‖ ≤ C := hub.trans (by dsimp [C]; linarith [le_max_left 0 R])
  have hball (b : ℂ) (hb : ‖b‖ ≤ C) : t k * b ∈ closedBall (0 : ℂ) (d / 2) := by
    rw [mem_closedBall, dist_zero_right, norm_mul]
    calc
      _ ≤ ‖t k‖ * C := mul_le_mul_of_nonneg_left hb (norm_nonneg _)
      _ ≤ (d / (2 * C)) * C := mul_le_mul_of_nonneg_right ht''.le hC.le
      _ = d / 2 := by field_simp
  have hest := hD _ (hball _ hzsub) _ (hball _ huc)
  have harg₁ : a k + (e k : ℂ) * (t k * (z - o k)) = w + (s k : ℂ) * z := by
    dsimp [t, o]
    field_simp
    ring
  have harg₂ : a k + (e k : ℂ) * (t k * u k) = Y k := by
    dsimp [t, u]
    field_simp
    ring
  let W := (B k (w + (s k : ℂ) * z) - w) / (s k : ℂ)
  have herror : (A k (t k * (z - o k)) - t k * (z - o k)) -
      (A k (t k * u k) - t k * u k) = t k * (W - (z - u k)) := by
    simp only [A, harg₁, harg₂, hBY, sub_self, zero_div]
    dsimp [W, t, o]
    field_simp
    ring
  rw [herror, ← mul_sub, norm_mul, norm_mul] at hest
  have ht0 : 0 < ‖t k‖ := norm_pos_iff.mpr (div_ne_zero hs he)
  have hmain : ‖W - (z - u k)‖ ≤ ε / 2 := by
    calc
      _ ≤ (ε / (2 * C)) * ‖z - o k - u k‖ := by
        apply le_of_mul_le_mul_left _ ht0
        simpa only [mul_left_comm ‖t k‖] using hest
      _ ≤ (ε / (2 * C)) * C := mul_le_mul_of_nonneg_left huz hδ.le
      _ = ε / 2 := by field_simp
  have hfinal : ‖W - (z - v)‖ < ε := by
    calc
      _ = ‖(W - (z - u k)) + (v - u k)‖ := by
        congr 1
        ring
      _ ≤ ‖W - (z - u k)‖ + ‖v - u k‖ := norm_add_le _ _
      _ < ε := by rw [norm_sub_rev v]; linarith [lt_of_lt_of_le hu (min_le_right _ _)]
  simpa [dist_eq_norm, norm_sub_rev, W] using hfinal

open private radial_limit from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.L241

private theorem radial_nonneg {ι : Type*} {l : Filter ι} [NeBot l]
    {w v : ℂ} {α : ℝ} {s : ι → ℝ} {u : ι → ℂ}
    (hw : ‖w‖ = α) (hα : 0 < α) (hs : ∀ᶠ k in l, 0 < s k)
    (hs0 : Tendsto s l (𝓝 0)) (hu : Tendsto u l (𝓝 v))
    (hb : ∀ ε > (0 : ℝ), ∀ᶠ k in l, α - ε * s k ≤ ‖w + (s k : ℂ) * u k‖) :
    0 ≤ (v / (w / (α : ℂ))).re := by
  let η := w / (α : ℂ)
  have hη : ‖η‖ = 1 := by simp [η, hw, abs_of_pos hα, hα.ne']
  have hη0 : η ≠ 0 := by intro h; simp [h] at hη
  have hwη : w = (↑((1 : ℝ) * α) : ℂ) * η := by
    rw [one_mul, mul_comm]
    exact (div_mul_cancel₀ w (Complex.ofReal_ne_zero.mpr hα.ne')).symm
  have hh := radial_limit (ε := 1) (w := fun _ => w) (ξ := fun _ => η)
    hα (Or.inl rfl) hs0 (hs.mono fun _ h => ⟨h, hη, hwη⟩) (hu.div_const η)
    (fun δ hδ => by
      filter_upwards [hb δ hδ] with k hk
      rwa [mul_assoc, mul_div_cancel₀ _ hη0])
  simpa only [one_mul] using hh

private theorem oriented_tangent {w v v' : ℂ} {α : ℝ}
    (hα : 0 < α) (hw : ‖w‖ = α) (hv : ‖v‖ = 1) (hv' : ‖v'‖ ≤ 1)
    (ht : (v / (w / (α : ℂ))).re = 0)
    (ht' : (v' / (w / (α : ℂ))).re = 0) (hsep : 1 ≤ ‖v' - v‖) :
    ∃ (ξ : ℂ) (β : ℝ), (ξ = w / (α : ℂ) ∨ ξ = -(w / (α : ℂ))) ∧
      ‖ξ‖ = 1 ∧ β ∈ Icc (0 : ℝ) 1 ∧
      v = -(ξ * Complex.I) ∧ v' = ξ * (Complex.I * (β : ℂ)) := by
  let η := w / (α : ℂ)
  have hη : ‖η‖ = 1 := by simp [η, hw, abs_of_pos hα, hα.ne']
  have hη0 : η ≠ 0 := by intro h; simp [h] at hη
  have hrepr (z : ℂ) (hre : (z / η).re = 0) :
      z = η * ((z / η).im : ℂ) * Complex.I := by
    have heq : z / η = ((z / η).im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [hre]
    calc
      z = (z / η) * η := (div_mul_cancel₀ _ hη0).symm
      _ = _ := by
        calc
          (z / η) * η = (((z / η).im : ℂ) * Complex.I) * η :=
            congrArg (fun q : ℂ => q * η) heq
          _ = _ := by ring
  let b := (v / η).im
  let b' := (v' / η).im
  have hvb : v = η * (b : ℂ) * Complex.I := hrepr v ht
  have hvb' : v' = η * (b' : ℂ) * Complex.I := hrepr v' ht'
  have hn (u : ℝ) : ‖η * (u : ℂ) * Complex.I‖ = |u| := by
    simp [hη, Complex.norm_real, Real.norm_eq_abs]
  have hb : |b| = 1 := by rwa [hvb, hn] at hv
  have hb' : |b'| ≤ 1 := by rwa [hvb', hn] at hv'
  have hd : 1 ≤ |b' - b| := by
    rw [hvb, hvb', show η * (b' : ℂ) * Complex.I - η * (b : ℂ) * Complex.I =
      η * ((b' - b : ℝ) : ℂ) * Complex.I by push_cast; ring, hn] at hsep
    exact hsep
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hb with h | h
  · have hb'0 : b' ≤ 0 := by
      rw [h, le_abs] at hd
      rcases (abs_le.mp hb') with ⟨hlo, hhi⟩
      rcases hd with hd | hd <;> linarith
    refine ⟨-η, -b', Or.inr rfl, by simp [hη], ⟨neg_nonneg.mpr hb'0, by
      linarith [(abs_le.mp hb').1]⟩, ?_, ?_⟩
    · simp [hvb, h]
    · rw [hvb']
      push_cast
      ring
  · have hb'0 : 0 ≤ b' := by
      rw [h, le_abs] at hd
      rcases (abs_le.mp hb') with ⟨hlo, hhi⟩
      rcases hd with hd | hd <;> linarith
    refine ⟨η, b', Or.inl rfl, hη, ⟨hb'0, (abs_le.mp hb').2⟩, ?_, ?_⟩
    · simp [hvb, h]
    · rw [hvb']
      ring

private theorem rotate_translation {ι : Type*} {F : Filter ι} {B : ι → ℂ → ℂ}
    {v ξ : ℂ} (hξ : ‖ξ‖ = 1)
    (hB : TendstoLocallyUniformlyOn B (fun u => u - v) F univ) :
    TendstoLocallyUniformlyOn (fun k z => B k (ξ * z) / ξ)
      (fun z => z - v / ξ) F univ := by
  have hξ0 : ξ ≠ 0 := by intro h; simp [h] at hξ
  apply (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).2
  intro K _ hK
  have hK' := hK.image (continuous_const.mul continuous_id : Continuous (fun z => ξ * z))
  have h := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).mp hB
    _ (subset_univ _) hK'
  apply Metric.tendstoUniformlyOn_iff.2
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h ε hε] with k hk z hz
  have hdist := hk (ξ * z) ⟨z, hz, rfl⟩
  have heq : z - v / ξ = (ξ * z - v) / ξ := by field_simp
  rwa [heq, dist_eq_norm, ← sub_div, norm_div, hξ, div_one, ← dist_eq_norm]

private theorem gap_in_row {L : Filter ℕ} {a : ℕ → ℂ} {Y : ℕ → ℕ → ℂ}
    {p T : ℕ → ℕ} {w : ℂ} {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε)
    (ha : Tendsto a L (𝓝 w))
    (hd : Tendsto (fun n => ‖Y n (p n) - a n‖) L (𝓝 s))
    (hmin : ∀ᶠ n in L, ∀ i, 1 ≤ i → i < T n →
      ‖Y n (p n) - a n‖ ≤ ‖Y n i - a n‖) :
    ∀ᶠ n in L, ∀ i, 1 ≤ i → i < T n →
      (1 - ε) * s ≤ ‖Y n i - a n‖ ∧ (1 - ε) * s ≤ ‖Y n i - w‖ := by
  have hp : 0 < ε * s / 2 := half_pos (mul_pos hε hs)
  filter_upwards [hd.eventually_const_lt (sub_lt_self s hp),
    Metric.tendsto_nhds.mp ha _ hp, hmin] with n h hn hleast i hi hiT
  rw [dist_eq_norm] at hn
  have hlow := h.trans_le (hleast i hi hiT)
  have ht := norm_sub_le (Y n i - w) (a n - w)
  rw [sub_sub_sub_cancel_right] at ht
  constructor <;> linarith only [hp, hlow, hn, ht]

set_option maxHeartbeats 800000 in
private theorem record_axes
    (widths : positiveWidthsZeroInfimum_type) (records : consecutiveReturnRecords_type) :
  ∀ {c : ℂ} {Γ E : Set ℂ} {μ : ℂ → ℂ} {U : FreeUltrafilter}
    {r : ℕ → ℝ} {α : ℝ} {ν : ProbabilityMeasure ℂ},
    MRegime.MRegime c μ → PuzzleBoundary c Γ → IsScale U r →
    FirstEntrySource c Γ μ E → IsEntryRadius c U r α →
    IsEntryDistributionLimit c U r α E ν →
    ∀ (m : ℕ) {w : ℂ} {x : ℕ → ℂ},
      IsMarkedEntrySequence c U r α E ν w x →
      ∀ V : FreeUltrafilter,
      let F := jointFilter (freeFilter V) (freeFilter U)
      let Q n := orbitFirstEntryTime c r α n (x n)
      let a n := rescaledFirstEntry c r α n (x n)
      let y n j := CPuzzleDef.lagPoint c (x n) (Q n) j
      let Y n j := rescaledLagPoint c (x n) (r n) (Q n) j
      let Δ n j := ‖Y n j - a n‖
      ∃ (p T : ℕ × ℕ → ℕ) (s : ℕ → ℝ) (ξ : ℂ) (β : ℝ),
        (∀ h, (fun n => p (h, n)) ∈ effectiveTimes c U r ∧
          (fun n => T (h, n)) ∈ effectiveTimes c U r ∧
          ∀ᶠ n in freeFilter U,
            1 ≤ p (h, n) ∧ p (h, n) < T (h, n) ∧ T (h, n) ≤ Q n ∧
            (∀ j, 1 ≤ j → j < p (h, n) → Δ n (p (h, n)) < Δ n j) ∧
            (∀ j, 1 ≤ j → j < T (h, n) → Δ n (T (h, n)) < Δ n j ∧
              Δ n (p (h, n)) ≤ Δ n j)) ∧
        (∀ h, 0 < s h ∧
          Tendsto (fun n => Δ n (p (h, n))) (freeFilter U) (𝓝 (s h))) ∧
        Tendsto s atTop (𝓝 0) ∧
        (let e (k : ℕ × ℕ) := CWidthDef.relativeWidth c Γ (x k.2) (Q k.2) m (T k)
         Tendsto (fun k => (Exp.b c (T k)).toReal / r k.2) F (𝓝 0) ∧
         Tendsto e F (𝓝 0) ∧ Tendsto (fun k => s k.1 / e k) F (𝓝 0)) ∧
        (ξ = w / (α : ℂ) ∨ ξ = -(w / (α : ℂ))) ∧ β ∈ Icc (0 : ℝ) 1 ∧
        ‖ξ‖ = 1 ∧
        (let B (j : ℕ × ℕ → ℕ) (k : ℕ × ℕ) (z : ℂ) :=
           (Scales.rescaledIterate c r (fun _ => j k) k.2
             (w + (s k.1 : ℂ) * z) - w) / (s k.1 : ℂ)
         TendstoLocallyUniformlyOn (B p) (fun z => z - (-(ξ * Complex.I))) F univ ∧
         TendstoLocallyUniformlyOn (B T) (fun z => z - ξ * (Complex.I * (β : ℂ))) F univ ∧
         Tendsto (fun k => recordCoordinate (r k.2) (s k.1) w ξ (y k.2 (T k)))
           F (𝓝 (Complex.I * (β : ℂ)))) ∧
        ∀ ε > (0 : ℝ), ∀ᶠ k in F, ∀ j ≤ T k,
          α - ε * s k.1 ≤ ‖Y k.2 j‖ ∧
          α - ε * s k.1 ≤ ‖Scales.rescaledIterate c r (fun _ => j) k.2 w‖ := by
  intro c Γ E μ U r α ν hreg hΓ hr hE hα hν m w x hmark V
  let F := jointFilter (freeFilter V) (freeFilter U)
  let J := jointUltrafilter V.1 U.1
  have hJ : J.toFilter = F := rfl
  have : NeBot (freeFilter U) := free_neBot U
  have : NeBot F := hJ ▸ J.neBot
  let Q n := orbitFirstEntryTime c r α n (x n)
  let a n := rescaledFirstEntry c r α n (x n)
  let Y n j := rescaledLagPoint c (x n) (r n) (Q n) j
  let Δ n j := ‖Y n j - a n‖
  have hY0 (n : ℕ) : Y n 0 = a n := by
    simp [Y, a, Q, LMarkedBranches.rescaledLagPoint, CPuzzleDef.lagPoint,
      LEntries.rescaledFirstEntry]
  have hra (n : ℕ) : (r n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hr.1 n).ne'
  have hα0 : 0 < α := zero_lt_one.trans hα.1.1
  have hhit (n : ℕ) :
      ‖a n‖ ≤ α ∧ ∀ j, 1 ≤ j → j < Q n → α * r n < ‖(Exp.f c)^[j] (x n)‖ := by
    have hacc := (hE.2.2.2.2.1 (x n) (hmark.2.1 n)).2.2.2
    obtain ⟨j, hj, hj'⟩ := hacc (α * r n) (mul_pos hα0 (hr.1 n)) 1
    have hh := first_hit (c := c) (r := r n) (α := α) (x := x n) ⟨j, hj, hj'.le⟩
    change (1 ≤ Q n ∧ ‖(Exp.f c)^[Q n] (x n)‖ ≤ α * r n) ∧ _ at hh
    refine ⟨?_, hh.2⟩
    change ‖(Exp.f c)^[Q n] (x n) / (r n : ℂ)‖ ≤ α
    rw [norm_div, Complex.norm_of_nonneg (hr.1 n).le, div_le_iff₀ (hr.1 n)]
    exact hh.1.2
  obtain ⟨H, hH, p, T, s, hrepeat, hrow, hs, hs0, he, hWp, hWT, _⟩ :=
    records hreg hΓ hr hE hα hν m hmark V
  have htimes : ∀ᶠ k in F, 1 ≤ p k ∧ p k < T k ∧ T k ≤ Q k.2 ∧
      Δ k.2 (T k) ≤ Δ k.2 (p k) :=
    on_rows fun h => (hrow h).2.2.mono fun n hn =>
      ⟨hn.1, hn.2.1, hn.2.2.1, hn.2.2.2.1.trans (hn.2.2.2.2.1 _ hn.1 hn.2.1).1.le⟩
  have h232 := (widths hreg hΓ hr hE hα hν m hmark).2.2.2
  have h0 (n : ℕ) (z : ℂ) : Scales.rescaledIterate c r (fun _ => 0) n z = z := by
    simp [Scales.rescaledIterate, hra n]
  have hmin (h : ℕ) (z : ℕ → ℂ)
      (hz : α ≤ (freeFilter U).liminf (fun n => forwardMinimum c r n (T (h,n)) (z n)))
      (δ : ℝ) (hδ : 0 < δ) :
      ∀ᶠ n in freeFilter U, ∀ j ≤ T (h,n), α - δ ≤
        ‖Scales.rescaledIterate c r (fun _ => j) n (z n)‖ := by
    have hb : (freeFilter U).IsBoundedUnder (· ≥ ·)
        (fun n => forwardMinimum c r n (T (h,n)) (z n)) :=
      isBoundedUnder_of ⟨0, fun n => minimum_nonneg c r n (T (h,n)) (z n)⟩
    apply (eventually_lt_of_lt_liminf ((sub_lt_self α hδ).trans_le hz) hb).mono
    exact fun n hn j hj => hn.le.trans (minimum_le hj)
  have hwlo : α ≤ ‖w‖ := by
    by_contra! h
    have ht := hmin 0 (fun _ => w) (h232 _ (hrow 0).2.1).2.2.2
      ((α - ‖w‖) / 2) (by linarith)
    obtain ⟨n, hn⟩ := ht.exists
    have hh := hn 0 (Nat.zero_le _)
    rw [h0] at hh
    linarith
  have hw : ‖w‖ = α :=
    le_antisymm (le_of_tendsto hmark.2.2.norm (Eventually.of_forall fun n => (hhit n).1)) hwlo
  have hsF : Tendsto (fun k : ℕ × ℕ => s k.1) F (𝓝 0) := by
    apply (hs0.mono_left V.2).comp
    intro S hS
    apply eventually_curry_iff.2
    exact (show ∀ᶠ h in freeFilter V, h ∈ S from hS).mono
      (fun _ hn => Eventually.of_forall fun _ => hn)
  have ho : Tendsto (fun k : ℕ × ℕ => (a k.2 - w) / (s k.1 : ℂ)) F (𝓝 0) := by
    apply row_limit
    intro h
    simpa only [sub_self, zero_div] using (hmark.2.2.sub_const w).div_const (s h : ℂ)
  have hmod (ε : ℝ) (hε : 0 < ε) : ∀ᶠ k in F, ∀ j ≤ T k,
      α - ε * s k.1 ≤ ‖Y k.2 j‖ ∧
      α - ε * s k.1 ≤ ‖Scales.rescaledIterate c r (fun _ => j) k.2 w‖ := by
    apply on_rows
    intro h
    have hd : 0 < ε * s h := mul_pos hε (hs h).1
    have hforward := h232 _ (hrow h).2.1
    filter_upwards [hforward.1, hmin h a hforward.2.2.1 _ hd,
      hmin h (fun _ => w) hforward.2.2.2 _ hd] with n hn ha' hw' j hj
    change T (h, n) < Q n at hn
    refine ⟨?_, hw' j hj⟩
    by_cases hj0 : j = 0
    · subst j
      simpa [hY0, h0] using ha' 0 (Nat.zero_le _)
    · have hh := (hhit n).2 (Q n - j) (by omega) (by omega)
      have hy : α < ‖Y n j‖ := by
        change α < ‖(Exp.f c)^[Q n - j] (x n) / (r n : ℂ)‖
        rwa [norm_div, Complex.norm_of_nonneg (hr.1 n).le, lt_div_iff₀ (hr.1 n)]
      exact (sub_le_self _ hd.le).trans hy.le
  let u (j : ℕ × ℕ → ℕ) (k : ℕ × ℕ) := (Y k.2 (j k) - a k.2) / (s k.1 : ℂ)
  have unorm (j : ℕ × ℕ → ℕ) (k : ℕ × ℕ) :
      ‖u j k‖ = Δ k.2 (j k) / s k.1 := by
    dsimp [u, Δ]
    rw [norm_div, Complex.norm_of_nonneg (hs k.1).1.le]
  have hnormp : Tendsto (fun k => ‖u p k‖) F (𝓝 1) := by
    simp only [unorm]
    exact row_limit (fun h => (hs h).2.2)
  have hboundT : ∀ᶠ k in F, ‖u T k‖ ≤ ‖u p k‖ :=
    htimes.mono fun k hk => by
      rw [unorm, unorm]
      exact div_le_div_of_nonneg_right hk.2.2.2 (hs k.1).1.le
  have hcomp (j : ℕ × ℕ → ℕ) (hb : ∀ᶠ k in F, ‖u j k‖ < 2) :
      ∃ z : ℂ, Tendsto (u j) F (𝓝 z) := by
    have hh : closedBall (0 : ℂ) 2 ∈ J.map (u j) := by
      change _ ∈ Filter.map (u j) J.toFilter
      rw [hJ]
      exact hb.mono fun k hk => by simpa using hk.le
    obtain ⟨z, _, hz⟩ := (isCompact_closedBall _ _).ultrafilter_le_nhds' _ hh
    change Filter.map (u j) J.toFilter ≤ 𝓝 z at hz
    exact ⟨z, hJ ▸ hz⟩
  have hp2 := hnormp.eventually_lt_const (by norm_num : (1 : ℝ) < 2)
  obtain ⟨v, hv⟩ := hcomp p hp2
  obtain ⟨v', hv'⟩ := hcomp T (hboundT.mp (hp2.mono fun _ hk hb => hb.trans_lt hk))
  have hvnorm : ‖v‖ = 1 := tendsto_nhds_unique hv.norm hnormp
  have hv'norm : ‖v'‖ ≤ 1 := le_of_tendsto_of_tendsto hv'.norm hnormp hboundT
  let W (j : ℕ × ℕ → ℕ) (k : ℕ × ℕ) := CWidthDef.relativeWidth c Γ (x k.2) (Q k.2) m (j k)
  let B (j : ℕ × ℕ → ℕ) (k : ℕ × ℕ) (z : ℂ) :=
    (Scales.rescaledIterate c r (fun _ => j k) k.2 (w + (s k.1 : ℂ) * z) - w) / (s k.1 : ℂ)
  have hposT : ∀ᶠ k in F, 0 < W T k := by
    obtain ⟨_, _, _, _, _, hd, _, _⟩ := hWT
    exact hd.mono fun _ hk => hk.1
  have hsmall (j : ℕ × ℕ → ℕ) (hj : ∀ᶠ k in F, j k ≤ T k) :
      Tendsto (fun k => s k.1 / W j k) F (𝓝 0) := by
    have hle : ∀ᶠ k in F, W T k ≤ W j k :=
      hj.mono fun k hk => relative_width_antitone c Γ (x k.2) (Q k.2) m hk
    refine squeeze_zero' ?_ ?_ he.2.2
    · exact (hposT.and hle).mono fun k hk =>
        div_nonneg (hs k.1).1.le (hk.1.le.trans hk.2)
    · exact (hposT.and hle).mono fun k hk =>
        div_le_div_of_nonneg_left (hs k.1).1.le hk.1 hk.2
  have hf (j : ℕ × ℕ → ℕ) (z : ℂ) (hwid : WidthReturn c Γ U V r x Q a m j)
      (hj : ∀ᶠ k in F, 1 ≤ j k ∧ j k ≤ Q k.2)
      (hu : Tendsto (u j) F (𝓝 z))
      (hjT : ∀ᶠ k in F, j k ≤ T k) :
    TendstoLocallyUniformlyOn (B j) (fun t => t - z) F univ := by
    obtain ⟨_, _, d, hd, _, hWe, _, hA⟩ := hwid
    have hdiff (k : ℕ × ℕ) : Differentiable ℂ (Scales.rescaledIterate c r (fun _ => j k) k.2) := by
      have hexp : Differentiable ℂ (Exp.f c) :=
        (differentiable_const c).mul Complex.differentiable_exp
      exact (((hexp.iterate _).comp ((differentiable_const _).mul differentiable_id))).div_const _
    refine rescale_forward hd hdiff (hWe.mono fun k hk => ⟨(hs k.1).1, hk.1⟩)
      (hsmall j hjT) ho hu (hj.mono fun k hkj => ?_) hA
    rw [← hY0 k.2]
    exact rescaled_lag_iterate c (x k.2) (r k.2) (Q k.2) (j k) (j k)
      (hr.1 k.2).ne' hkj.2 le_rfl |>.trans (by rw [Nat.sub_self])
  have hBp := hf p v hWp (htimes.mono fun _ h => ⟨h.1, h.2.1.le.trans h.2.2.1⟩)
    hv (htimes.mono fun _ h => h.2.1.le)
  have hBT := hf T v' hWT (htimes.mono fun _ h => ⟨h.1.trans h.2.1.le, h.2.2.1⟩)
    hv' (Eventually.of_forall fun _ => le_rfl)
  have hpast (j : ℕ × ℕ → ℕ) (z : ℂ) (hh : Tendsto (u j) F (𝓝 z)) :
      Tendsto (fun k => (Y k.2 (j k) - w) / (s k.1 : ℂ)) F (𝓝 z) := by
    rw [← add_zero z]
    apply (hh.add ho).congr
    intro k
    dsimp [u]
    rw [← add_div]
    congr 1
    ring
  have htangent (j : ℕ × ℕ → ℕ) (z : ℂ) (hh : Tendsto (u j) F (𝓝 z))
      (hj : ∀ᶠ k in F, j k ≤ T k)
      (hB : TendstoLocallyUniformlyOn (B j) (fun t => t - z) F univ) :
      (z / (w / (α : ℂ))).re = 0 := by
    have hpos : ∀ᶠ k in F, 0 < s k.1 := Eventually.of_forall fun k => (hs k.1).1
    have hplus := radial_nonneg hw hα0 hpos hsF (hpast j z hh) (fun ε hε => by
      filter_upwards [hmod ε hε, hj] with k hk hn
      have hsk : (s k.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hs k.1).1.ne'
      have heq : w + (s k.1 : ℂ) * ((Y k.2 (j k) - w) / (s k.1 : ℂ)) =
          Y k.2 (j k) := by
        field_simp
        ring
      rw [heq]
      exact (hk _ hn).1)
    have hb0 : Tendsto (fun k => B j k 0) F (𝓝 (-z)) := by
      simpa using hB.tendsto_at (mem_univ (0 : ℂ))
    have hminus := radial_nonneg hw hα0 hpos hsF hb0 (fun ε hε => by
      filter_upwards [hmod ε hε, hj] with k hk hn
      have hsk : (s k.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hs k.1).1.ne'
      have heq : w + (s k.1 : ℂ) * B j k 0 =
          Scales.rescaledIterate c r (fun _ => j k) k.2 w := by
        simp only [B, mul_zero, add_zero]
        field_simp
        ring
      rw [heq]
      exact (hk _ hn).2)
    simp only [neg_div, Complex.neg_re] at hminus
    linarith
  have ht := htangent p v hv (htimes.mono fun _ h => h.2.1.le) hBp
  have ht' := htangent T v' hv' (Eventually.of_forall fun _ => le_rfl) hBT
  have hshift : Tendsto (u (fun k => T k - p k)) F (𝓝 (v' - v)) := by
    have htend : Tendsto
        (fun k => B p k ((Y k.2 (T k) - w) / (s k.1 : ℂ))) F (𝓝 (v' - v)) :=
      (tendstoLocallyUniformlyOn_univ.mp hBp).tendsto_comp (by fun_prop) (hpast T v' hv')
    rw [← sub_zero (v' - v)]
    apply (htend.sub ho).congr'
    filter_upwards [htimes] with k hk
    have hsk : (s k.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hs k.1).1.ne'
    have harg : w + (s k.1 : ℂ) * ((Y k.2 (T k) - w) / (s k.1 : ℂ)) = Y k.2 (T k) := by
      field_simp
      ring
    simp only [B, harg, u]
    have hlag : Scales.rescaledIterate c r (fun _ => p k) k.2 (Y k.2 (T k)) =
        Y k.2 (T k - p k) :=
      rescaled_lag_iterate c (x k.2) (r k.2) (Q k.2) (T k) (p k)
        (hr.1 k.2).ne' hk.2.2.1 hk.2.1.le
    rw [hlag]
    rw [← sub_div]
    congr 1
    ring
  have hsep : 1 ≤ ‖v' - v‖ := by
    apply le_of_tendsto_of_tendsto hnormp hshift.norm
    apply on_rows
    intro h
    filter_upwards [(hrow h).2.2] with n hn
    rw [unorm p (h,n), unorm (fun k => T k - p k) (h,n)]
    apply div_le_div_of_nonneg_right _ (hs h).1.le
    exact (hn.2.2.2.2.1 (T (h,n) - p (h,n)) (by omega) (by omega)).2
  obtain ⟨ξ, β, hξ, hnξ, hβ, hvξ, hv'ξ⟩ :=
    oriented_tangent hα0 hw hvnorm hv'norm ht ht' hsep
  have hξ0 : ξ ≠ 0 := by intro h; simp [h] at hnξ
  have hv'div : v' / ξ = Complex.I * (β : ℂ) := by rw [hv'ξ]; field_simp
  refine ⟨p, T, s, ξ, β, ?_, fun h => ⟨(hs h).1, (hs h).2.1⟩, hs0, he, hξ, hβ,
    hnξ, ⟨?_, ?_, ?_⟩, hmod⟩
  · intro h
    refine ⟨(hrow h).1, (hrow h).2.1, ?_⟩
    exact (hrow h).2.2.mono fun n hn =>
      ⟨hn.1, hn.2.1, hn.2.2.1, hn.2.2.2.2.2, fun j hj hjT =>
        ⟨hn.2.2.2.1.trans_lt (hn.2.2.2.2.1 j hj hjT).1, (hn.2.2.2.2.1 j hj hjT).2⟩⟩
  · simpa only [hvξ] using hBp
  · simpa only [hv'ξ] using hBT
  · change Tendsto (fun k => (Y k.2 (T k) - w) / ((s k.1 : ℂ) * ξ)) F
      (𝓝 (Complex.I * (β : ℂ)))
    simpa only [div_div, hv'div] using (hpast T v' hv').div_const ξ

/-- The consecutive-record translations from the two upstream propositions. -/
theorem consecutiveRecordTranslations_conditional
    (widths : positiveWidthsZeroInfimum_type) (records : consecutiveReturnRecords_type) :
    consecutiveRecordTranslations_type := by
  intro c Γ E μ U r α ν hreg hΓ hr hE hα hν m w x hmark V
  let F := jointFilter (freeFilter V) (freeFilter U)
  let Q n := orbitFirstEntryTime c r α n (x n)
  let Y n j := rescaledLagPoint c (x n) (r n) (Q n) j
  obtain ⟨p, T, s, ξ, β, htimes, hs, hs0, he, hξ, hβ, hnξ, ⟨hBp, hBT, hyT⟩, hmod⟩ :=
    record_axes widths records hreg hΓ hr hE hα hν m hmark V
  have hξ0 : ξ ≠ 0 := by intro h; simp [h] at hnξ
  let B (j : ℕ × ℕ → ℕ) (k : ℕ × ℕ) (z : ℂ) :=
    (Scales.rescaledIterate c r (fun _ => j k) k.2 (w + (s k.1 : ℂ) * z) - w) / (s k.1 : ℂ)
  have hM (j : ℕ × ℕ → ℕ) (z : ℂ)
      (hh : TendstoLocallyUniformlyOn (B j) (fun t => t - z) F univ) :
      TendstoLocallyUniformlyOn
        (fun k t => recordCoordinate (r k.2) (s k.1) w ξ
          ((Exp.f c)^[j k] (L234.recordChart (r k.2) (s k.1) w ξ t)))
        (fun t => t - z / ξ) F univ := by
    convert rotate_translation hnξ hh using 1
    funext k t
    simp only [B, recordCoordinate, L234.recordChart, Scales.rescaledIterate, div_div, mul_assoc]
  refine ⟨p, T, s, ξ, β, htimes, hs, hs0, he, hξ, hβ, ⟨?_, ?_, hyT⟩, ?_, hmod⟩
  · have hv : -(ξ * Complex.I) / ξ = -Complex.I := by field_simp
    simpa only [hv, sub_neg_eq_add] using hM p (-(ξ * Complex.I)) hBp
  · have hv : ξ * (Complex.I * (β : ℂ)) / ξ = Complex.I * (β : ℂ) := by field_simp
    simpa only [hv] using hM T (ξ * (Complex.I * (β : ℂ))) hBT
  · intro ε hε
    apply on_rows
    intro j
    exact gap_in_row (Y := Y) (p := fun n => p (j,n)) (T := fun n => T (j,n))
      (hs j).1 hε hmark.2.2 (hs j).2
      ((htimes j).2.2.mono fun _ hn i hi hiT => (hn.2.2.2.2 i hi hiT).2)

end YeChenExp

theorem _root_.«YeChenExp».«consecutiveRecordTranslations» : _root_.«Specs».«YeChenExp».«L234».«consecutiveRecordTranslations_type» :=
  @_root_.«YeChenExp».«consecutiveRecordTranslations_conditional» (@_root_.«YeChenExp».«positiveWidthsZeroInfimum») (@_root_.«YeChenExp».«consecutiveReturnRecords»)

import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MLastRadius
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.M141
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CPuzzle
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Quarter
import Mathlib.Order.Interval.Finset.SuccPred

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.M141
noncomputable section

open Set Function Filter Metric
open scoped ENNReal Topology

namespace YeChenExp

private theorem first_small_return {c : ℂ} (hrec : Recurs c) {s : ℝ} (hs : 0 < s)
    (hs₁ : s < (b c 1).toReal) :
    ∃ n : ℕ, 2 ≤ n ∧ b c n ≤ ENNReal.ofReal s ∧
      (∀ j < n, ENNReal.ofReal s < b c j) ∧ b c n = ENNReal.ofReal ‖a c n‖ := by
  have hex : ∃ n, b c n ≤ ENNReal.ofReal s :=
    ((hrec.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hs))).mono
      (fun _ hn => (mem_Iio.mp hn).le)).exists
  let n := Nat.find hex
  have hn : b c n ≤ ENNReal.ofReal s := Nat.find_spec hex
  have hbefore (j : ℕ) (hj : j < n) : ENNReal.ofReal s < b c j :=
    lt_of_not_ge (Nat.find_min hex hj)
  have hn₂ : 2 ≤ n := by
    by_contra! h
    have hb₁ := b_finite c (n := 1) Nat.one_pos
    have hlt : ENNReal.ofReal s < b c 1 := by
      rw [← ENNReal.ofReal_toReal hb₁.ne] at ⊢
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hs₁
    exact (not_le_of_gt hlt) ((b_antitone c (show n ≤ 1 by omega)).trans hn)
  refine ⟨n, hn₂, hn, hbefore, ?_⟩
  have he : b c n = min (ENNReal.ofReal ‖a c n‖) (b c (n - 1)) := by
    have hi : insert n (Finset.Icc 1 (n - 1)) = Finset.Icc 1 n := by
      have h := Finset.insert_Icc_right_eq_Icc_succ (a := 1) (b := n - 1)
      have hn' : Order.succ (n - 1) = n := by change n - 1 + 1 = n; omega
      rw [hn'] at h
      exact h (by omega)
    simp only [b]
    rw [← hi, Finset.inf_insert]
  rw [he] at hn ⊢
  rcases min_le_iff.mp hn with ha | hprev
  · exact min_eq_left (ha.trans (hbefore _ (by omega)).le)
  · exact False.elim ((not_le_of_gt (hbefore _ (by omega))) hprev)

private theorem norm_D_succ (c : ℂ) (k : ℕ) :
    ‖D c (k + 1)‖ = ‖a c (k + 1)‖ * ‖D c k‖ := by
  have h := (hasDerivAt_f c ((f c)^[k] 0)).comp (0 : ℂ)
    ((hasDerivAt_iterate c k 0).differentiableAt.hasDerivAt)
  change HasDerivAt (f c ∘ (f c)^[k]) (f c ((f c)^[k] 0) * D c k) 0 at h
  rw [← iterate_succ'] at h
  change ‖deriv ((f c)^[k + 1]) 0‖ = ‖(f c)^[k + 1] 0‖ * ‖D c k‖
  rw [h.deriv, norm_mul, iterate_succ_apply']

private theorem quarter_le_inverseRadius (c : ℂ) (k : ℕ) {R : ℝ} (hR : 0 < R)
    (huni : UnivalentOn (disk 0 R) ((f c)^[k])) :
    ENNReal.ofReal (R * ‖D c k‖ / 4) ≤ Specs.YeChenExp.MInverseRadius.inverseRadius c k 0 := by
  let F := (f c)^[k]
  let U := disk 0 R
  let t := R * ‖D c k‖ / 4
  by_cases ht : 0 < t
  · have hsub : disk (F 0) t ⊆ F '' U := quarter F 0 R hR huni
    obtain ⟨g, hg, _⟩ :=
      D12Complex.UnivalentHolomorphicInverse.injective_holomorphic_inverse U F
        ⟨⟨0, mem_ball_self hR⟩, isOpen_ball, (convex_ball 0 R).isPreconnected⟩ huni.1 huni.2
    have hmarked : Specs.YeChenExp.MInverseRadius.IsMarkedInverseBranch c k 0 t g :=
      ⟨⟨⟨isOpen_ball, fun w hw => hg.2.1.2 w (hsub hw)⟩,
        hg.2.2.2.2.2.injOn.mono hsub⟩,
        fun w hw => hg.2.2.2.2.2 (hsub hw), hg.2.2.2.2.1 (mem_ball_self hR)⟩
    exact le_sSup ⟨t, ⟨ht, g, hmarked⟩, rfl⟩
  · change ENNReal.ofReal t ≤ _
    rw [ENNReal.ofReal_of_nonpos (le_of_not_gt ht)]
    exact bot_le

open Specs.YeChenExp.MInverseRadius (inverseRadius)

private theorem inverseRadius_le_of_univalenceRadius {c : ℂ} {k : ℕ} {R : ℝ}
    (hR : 0 ≤ R)
    (h : univalenceRadius ((f c)^[k]) ≤ ENNReal.ofReal R) :
    inverseRadius c k 0 ≤ ENNReal.ofReal (4 * R * ‖D c k‖) := by
  apply sSup_le
  rintro _ ⟨t, ⟨ht, g, hg⟩, rfl⟩
  let F := (f c)^[k]
  let y := F 0
  have hy : y ∈ disk y t := mem_ball_self ht
  have hgy : g y = 0 := hg.2.2
  have he : F ∘ g =ᶠ[𝓝 y] id :=
    Filter.mem_of_superset (isOpen_ball.mem_nhds hy) fun z hz => hg.2.1 hz
  have hf : HasDerivAt F (D c k) (g y) := by
    rw [hgy]
    exact (hasDerivAt_iterate c k 0).differentiableAt.hasDerivAt
  have hd : D c k * deriv g y = 1 :=
    ((hf.comp y (hg.1.1.2 _ hy).hasDerivAt).congr_of_eventuallyEq he.symm).unique
      (hasDerivAt_id y)
  have hprod : ‖deriv g y‖ * ‖D c k‖ = 1 := by
    rw [mul_comm, ← norm_mul, hd, norm_one]
  have hgpos : 0 < ‖deriv g y‖ := by
    by_contra! hn
    rw [le_antisymm hn (norm_nonneg _), zero_mul] at hprod
    exact zero_ne_one hprod
  let u := t * ‖deriv g y‖ / 4
  have hu : 0 < u := by dsimp [u]; positivity
  have hsub : disk 0 u ⊆ g '' disk y t := by
    simpa only [hgy, u] using quarter g y t ht hg.1
  have huni : UnivalentOn (disk 0 u) F := by
    refine ⟨⟨isOpen_ball, fun z _ => (hasDerivAt_iterate c k z).differentiableAt⟩, ?_⟩
    intro z hz w hw heq
    obtain ⟨a, ha, rfl⟩ := hsub hz
    obtain ⟨b, hb, rfl⟩ := hsub hw
    exact congrArg g ((hg.2.1 ha).symm.trans (heq.trans (hg.2.1 hb)))
  have hur : ENNReal.ofReal u ≤ univalenceRadius F := le_sSup ⟨u, hu, rfl, huni⟩
  have huR := (ENNReal.ofReal_le_ofReal_iff hR).mp (hur.trans h)
  apply ENNReal.ofReal_le_ofReal
  calc
    t = t * (‖deriv g y‖ * ‖D c k‖) := by rw [hprod, mul_one]
    _ = 4 * u * ‖D c k‖ := by dsimp [u]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left huR (by norm_num : (0 : ℝ) ≤ 4)) (norm_nonneg _)

private theorem prefix_univalent_of_radius {c : ℂ} {m n : ℕ} (hmn : m ≤ n)
    {R : ℝ} (hR : ENNReal.ofReal R < Specs.YeChenExp.MRegime.univalenceRadius ((f c)^[n])) :
    UnivalentOn (disk 0 R) ((f c)^[m]) := by
  obtain ⟨_, ⟨u, hu, rfl, huni⟩, hlt⟩ := lt_sSup_iff.mp hR
  have hsub : disk (0 : ℂ) R ⊆ disk 0 u :=
    ball_subset_ball ((ENNReal.ofReal_lt_ofReal_iff hu).mp hlt).le
  refine ⟨⟨isOpen_ball, fun z _ => (hasDerivAt_iterate c m z).differentiableAt⟩, ?_⟩
  intro z hz w hw heq
  apply huni.2 (hsub hz) (hsub hw)
  rw [← Nat.sub_add_cancel hmn, iterate_add_apply, iterate_add_apply, heq]

private theorem last_inverse_of_steps
    (steps : ∀ c μ Γ, Specs.YeChenExp.MRegime.MRegime c μ → PuzzleBoundary c Γ →
      ∃ d B A : ℝ, 0 < d ∧ 0 < B ∧ 0 < A ∧
        (∀ p : ℕ, 2 ≤ p → (b c (p - 1)).toReal ≤ A * (b c p).toReal) ∧
        ∀ p : ℕ, 1 ≤ p →
          ENNReal.ofReal (d * (b c p).toReal) ≤ univalenceRadius ((f c)^[p]) ∧
          univalenceRadius ((f c)^[p]) ≤ ENNReal.ofReal (B * (b c p).toReal) ∧
          (b c p).toReal * ‖D c (p - 1)‖ ≤ B) :
    Specs.YeChenExp.MLastRadius.last_inverse_radius_bounds_type := by
  intro c μ Γ hreg hΓ
  obtain ⟨d, B, A, hd, hB, hA, hadj, hscales⟩ := steps c μ Γ hreg hΓ
  have hc : c ≠ 0 := hΓ.1
  have hrec : Recurs c := hreg.2
  have hb₁ : 0 < (b c 1).toReal :=
    ENNReal.toReal_pos (b_positive hc 1).ne' (b_finite c Nat.one_pos).ne
  let L := min (1 / A) (d / 16)
  let C := max (2 * B) (4 * B * A)
  have hL : 0 < L := lt_min (div_pos one_pos hA) (by positivity)
  refine ⟨(b c 1).toReal / 2, L, C, half_pos hb₁, hL,
    lt_of_lt_of_le (by positivity : 0 < 2 * B) (le_max_left _ _), ?_⟩
  intro s hs hsε
  obtain ⟨p₀, hp₀, hret, hbefore, hrecord⟩ :=
    first_small_return hrec hs (hsε.trans (half_lt_self hb₁))
  let r := (b c p₀).toReal
  have hr : 0 < r :=
    ENNReal.toReal_pos (b_positive hc p₀).ne' (b_finite c (by omega : 0 < p₀)).ne
  have hrs : r ≤ s := (ENNReal.toReal_le_toReal (b_finite c (by omega : 0 < p₀)).ne
    ENNReal.ofReal_ne_top).mpr hret |>.trans_eq (ENNReal.toReal_ofReal hs.le)
  have hsr : s ≤ A * r := by
    have hprev := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top
      (b_finite c (by omega : 0 < p₀ - 1)).ne).mpr (hbefore (p₀ - 1) (by omega))
    rw [ENNReal.toReal_ofReal hs.le] at hprev
    exact hprev.le.trans (hadj p₀ hp₀)
  have hLs : L * s ≤ r := by
    calc
      L * s ≤ (1 / A) * s := mul_le_mul_of_nonneg_right (min_le_left _ _) hs.le
      _ = s / A := by ring
      _ ≤ r := (div_le_iff₀ hA).mpr (by simpa only [mul_comm r A] using hsr)
  refine ⟨p₀, by omega, hbefore, ?_⟩
  change r = ‖a c p₀‖ ∧ L * s ≤ r ∧ r ≤ s ∧ _
  refine ⟨?_, hLs, hrs, ?_⟩
  · change (b c p₀).toReal = ‖a c p₀‖
    rw [hrecord, ENNReal.toReal_ofReal (norm_nonneg _)]
  intro p hp hpp hsmall
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
  let v := (b c (k + 1)).toReal
  change ‖a c (k + 1)‖ ≤ 2 * r at hsmall
  have hrv : r ≤ v := ENNReal.toReal_mono (b_finite c (by omega : 0 < k + 1)).ne
    (b_antitone c hpp)
  have hva : v ≤ ‖a c (k + 1)‖ := by
    have hb : b c (k + 1) ≤ ENNReal.ofReal ‖a c (k + 1)‖ :=
      Finset.inf_le (Finset.mem_Icc.mpr ⟨hp, le_rfl⟩)
    simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  have hD := norm_D_succ c k
  have hk : 1 ≤ k := by
    by_contra! hn
    have hk₀ : k = 0 := by omega
    have hb : v ≤ 2 * s := hva.trans (hsmall.trans
      (mul_le_mul_of_nonneg_left hrs (by norm_num)))
    have hb' : (b c 1).toReal ≤ 2 * s := by simpa only [v, hk₀, Nat.zero_add] using hb
    linarith only [hb', hsε]
  have hDv : v * ‖D c k‖ ≤ B := (hscales (k + 1) hp).2.2
  have hDp : ‖D c (k + 1)‖ ≤ 2 * B := by
    rw [hD]
    calc
      _ ≤ (2 * v) * ‖D c k‖ :=
        mul_le_mul_of_nonneg_right (hsmall.trans (mul_le_mul_of_nonneg_left hrv (by norm_num))) (norm_nonneg _)
      _ = 2 * (v * ‖D c k‖) := by ring
      _ ≤ 2 * B := by linarith
  have hrad : ENNReal.ofReal (d * r) ≤
      Specs.YeChenExp.MRegime.univalenceRadius ((f c)^[p₀]) :=
    (hscales p₀ (by omega)).1
  have hdisk : 0 < d * r / 2 := by positivity
  have huni := prefix_univalent_of_radius (by omega : k ≤ p₀)
    (((ENNReal.ofReal_lt_ofReal_iff (mul_pos hd hr)).mpr (by linarith [mul_pos hd hr])).trans_le hrad :
      ENNReal.ofReal (d * r / 2) <
        Specs.YeChenExp.MRegime.univalenceRadius ((f c)^[p₀]))
  have hlower : ENNReal.ofReal (L * ‖D c (k + 1)‖) ≤ inverseRadius c k 0 := by
    apply le_trans (ENNReal.ofReal_le_ofReal _) (quarter_le_inverseRadius c k hdisk huni)
    rw [hD]
    calc
      L * (‖a c (k + 1)‖ * ‖D c k‖) ≤ (d / 16) * ((2 * r) * ‖D c k‖) :=
        mul_le_mul (min_le_right _ _) (mul_le_mul_of_nonneg_right hsmall (norm_nonneg _))
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
      _ = (d * r / 2) * ‖D c k‖ / 4 := by ring
  have hprev : (b c k).toReal ≤ A * ‖a c (k + 1)‖ :=
    (hadj (k + 1) (by omega)).trans (mul_le_mul_of_nonneg_left hva hA.le)
  have hupper := inverseRadius_le_of_univalenceRadius (c := c) (k := k)
    (mul_nonneg hB.le ENNReal.toReal_nonneg) (hscales k hk).2.1
  refine ⟨hrv, hva, hDp.trans (le_max_left _ _), hlower, ?_⟩
  change min (inverseRadius c k 0) 1 ≤ ENNReal.ofReal (C * ‖D c (k + 1)‖)
  refine (min_le_left _ _).trans (hupper.trans (ENNReal.ofReal_le_ofReal ?_))
  rw [hD]
  calc
    _ ≤ 4 * (B * (A * ‖a c (k + 1)‖)) * ‖D c k‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hprev hB.le) (by norm_num)) (norm_nonneg _)
    _ = 4 * B * A * (‖a c (k + 1)‖ * ‖D c k‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

theorem last_inverse_radius_bounds_conditional
    (hscale : Specs.YeChenExp.M141.singular_orbit_scale_type) :
    Specs.YeChenExp.MLastRadius.last_inverse_radius_bounds_type := by
  apply last_inverse_of_steps
  intro c μ Γ hreg hΓ
  obtain ⟨d, B, _, hd, hB, _, hs, _⟩ := hscale c μ Γ hreg hΓ
  refine ⟨d, B, B, hd, hB, hB, ?_, ?_⟩
  · intro p hp
    obtain ⟨_, _, _, _, _, _, _, _, hdouble, _⟩ := hs (p - 1) (by omega)
    exact hdouble.trans (mul_le_mul_of_nonneg_left
      (ENNReal.toReal_mono (b_finite c (by omega : 0 < p)).ne
        (b_antitone c (show p ≤ 2 * (p - 1) by omega))) hB.le)
  · intro p hp
    obtain ⟨_, _, hlo, hhi, hder, _⟩ := hs p hp
    exact ⟨hlo, hhi, hder (p - 1) (by omega)⟩

end YeChenExp

theorem _root_.«YeChenExp».«last_inverse_radius_bounds» : _root_.«Specs».«YeChenExp».«MLastRadius».«last_inverse_radius_bounds_type» :=
  by
    apply YeChenExp.last_inverse_of_steps
    intro c μ Γ hreg _
    obtain ⟨d, B, hd, hB, hs⟩ := YeChenExp.return_univalence c μ hreg
    obtain ⟨A, hA, hadj⟩ := YeChenExp.adjacent_return_bound c μ hreg
    refine ⟨d, B, A, hd, hB, hA, hadj, ?_⟩
    intro p hp
    obtain ⟨_, _, hlo, hhi, hder⟩ := hs p hp
    exact ⟨hlo, hhi, hder (p - 1) (by omega)⟩

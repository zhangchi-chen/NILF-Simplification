import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MPreGermMarkedInverse
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MShiftMultiplier
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MSmallCharts
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CInverse
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MVanishingData
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MShiftMultiplier
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MSmallCharts
noncomputable section

open Filter Function Metric Set D12Complex
open scoped Topology ENNReal

namespace YeChenExp

open Specs.YeChenExp.CInverse (IsLagInverse)
open Specs.YeChenExp.MPreGermMarkedInverse (vanishing_width_marked_inverse_type)
open Specs.YeChenExp.MShiftMultiplier (vanishing_width_shift_multiplier_type)
open Specs.YeChenExp.MSmallCharts (small_relative_charts_type)
open Specs.YeChenExp.MVanishingData (RelativeOrbitHistory)

open private relative_from_logarithmic from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CInverse
open private univalent_deriv_ne from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Koebe

private theorem moving_deriv_ratio {l : Filter ℕ} (g : ℕ → ℂ → ℂ) (z : ℕ → ℂ)
    (R : ℝ) (hR : 0 < R) (hg : ∀ᶠ n in l, Specs.YeChenExp.Base.UnivalentOn (ball 0 R) (g n))
    (hz : Tendsto z l (𝓝 0)) :
    Tendsto (fun n => deriv (g n) (z n) / deriv (g n) 0) l (𝓝 1) := by
  obtain ⟨C, _, hC⟩ := koebe_halfDiskQuotients
  have hb := hz.eventually (closedBall_mem_nhds 0 (half_pos hR))
  have hu : Tendsto (fun n => C * (‖z n‖ / R)) l (𝓝 0) := by
    simpa using (hz.norm.div_const R).const_mul C
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hu
  filter_upwards [hg, hb] with n hn hzn
  simpa using (hC (g n) 0 R hR hn 0 (mem_closedBall_self (half_pos hR).le) (z n) hzn).1

private theorem half_disk_value_bound (C R B : ℝ) (hC : 0 < C)
    {g : ℂ → ℂ} (hg0 : g 0 = 0) (hg' : ‖deriv g 0‖ ≤ B)
    (hbound : ∀ z ∈ closedBall (0 : ℂ) (1 / 2 * R),
      z ≠ 0 → ‖(g z - g 0) / (z - 0)‖ ≤ C * ‖deriv g 0‖)
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) (1 / 2 * R)) :
    ‖g z‖ ≤ (C * B) * ‖z‖ := by
  by_cases hzero : z = 0
  · simp [hzero, hg0]
  · have he := hbound z hz hzero
    rw [hg0, sub_zero, sub_zero, norm_div] at he
    calc
      ‖g z‖ ≤ (C * ‖deriv g 0‖) * ‖z‖ :=
        (div_le_iff₀ (norm_pos_iff.mpr hzero)).mp he
      _ ≤ (C * B) * ‖z‖ := by gcongr

private theorem moving_univalent_value {l : Filter ℕ} (g : ℕ → ℂ → ℂ) (z : ℕ → ℂ)
    (R B : ℝ) (hR : 0 < R)
    (hg : ∀ᶠ n in l, Specs.YeChenExp.Base.UnivalentOn (ball 0 R) (g n) ∧
      g n 0 = 0 ∧ ‖deriv (g n) 0‖ ≤ B)
    (hz : Tendsto z l (𝓝 0)) : Tendsto (fun n => g n (z n)) l (𝓝 0) := by
  obtain ⟨_, C, _, hC, hbound⟩ := koebe_twoPoint (1 / 2) (by norm_num) (by norm_num)
  have hhalf : 0 ≤ 1 / 2 * R := by positivity
  have hb := hz.eventually (closedBall_mem_nhds 0 (show 0 < 1 / 2 * R by positivity))
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hlim : Tendsto (fun n => (C * B) * ‖z n‖) l (𝓝 0) := by
    simpa using hz.norm.const_mul (C * B)
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [hg, hb] with n hn hzn
  exact half_disk_value_bound C R B hC hn.2.1 hn.2.2
    (fun w hw hne => ((hbound (g n) 0 R hR hn.1 0
      (mem_closedBall_self hhalf) w hw).2 hne.symm).2) hzn

private theorem lag_iterate_mark (c x : ℂ) (q j i : ℕ) (hi : i ≤ j) (hj : j ≤ q) :
    (f c)^[i] (lagPoint c x q j) = lagPoint c x q (j - i) := by
  change (Specs.YeChenExp.Exp.f c)^[i] ((Specs.YeChenExp.Exp.f c)^[q - j] x) =
    (Specs.YeChenExp.Exp.f c)^[q - (j - i)] x
  rw [← iterate_add_apply, show i + (q - j) = q - (j - i) by omega]

private theorem derivative_commutation (c : ℂ) (T t : ℕ) (y : ℂ) :
    deriv ((Specs.YeChenExp.Exp.f c)^[T]) ((Specs.YeChenExp.Exp.f c)^[t] y) *
        deriv ((Specs.YeChenExp.Exp.f c)^[t]) y =
      deriv ((Specs.YeChenExp.Exp.f c)^[t]) ((Specs.YeChenExp.Exp.f c)^[T] y) *
        deriv ((Specs.YeChenExp.Exp.f c)^[T]) y := by
  have hD (i : ℕ) (z : ℂ) : DifferentiableAt ℂ ((Specs.YeChenExp.Exp.f c)^[i]) z :=
    (hasDerivAt_iterate c i z).differentiableAt
  rw [← deriv_comp y (hD T _) (hD t y), ← deriv_comp y (hD t _) (hD T y),
    ← iterate_add, ← iterate_add, Nat.add_comm T t]

private def UniformRelativeCharts (c : ℂ) (Γ : Set ℂ) (U : Specs.YeChenExp.Limits.FreeUltrafilter)
    (m : ℕ) (x : ℕ → ℂ) (q : ℕ → ℕ) : Prop :=
  ∃ R S d B : ℝ, 0 < R ∧ 0 < S ∧ 0 < d ∧ 0 < B ∧
    ∀ᶠ n in Specs.YeChenExp.Limits.freeFilter U,
      lagPoint c (x n) (q n) 0 ∈ centralPiece c Γ m ∧ PuzzleAdmissible c Γ (x n) (q n) m ∧
      ∀ i : ℕ, 1 ≤ i → i ≤ q n →
        let W := relativeWidth c Γ (x n) (q n) m i
        (∃ g, IsLagInverse c (lagPiece c Γ (x n) (q n) m i) i (lagPoint c (x n) (q n) i)
          (logarithmicTerminal (lagPoint c (x n) (q n) 0)) (d * W) g) ∧
        ∀ χ ψ, IsLagRiemannPair c Γ (x n) (q n) m i χ ψ →
          let L := relativeLagMap c (x n) (q n) i χ
          Specs.YeChenExp.Base.UnivalentOn (ball 0 R) L ∧
          (W ≤ 1 → ‖deriv L 0‖ ≤ B ∧
            Specs.YeChenExp.Base.UnivalentOn (ball 0 S) ((f c)^[i] ∘ χ))

private theorem rescaled_inverse_branch {c y₀ y₁ k : ℂ} {i : ℕ} {V : Set ℂ}
    {R ρ : ℝ} {g : ℂ → ℂ} (hk : k ≠ 0) (hy : y₀ ≠ 0)
    (_hR : 0 < R) (hsub : ρ ≤ R * ‖y₀ / k‖)
    (hg : IsLagInverse c V i y₁ (relativeTerminal y₀) R g) :
    ∃ J : ℂ → ℂ,
      Specs.YeChenExp.Base.UnivalentOn (ball (y₀ / k) ρ) J ∧
      RightInvOn J (fun z => (f c)^[i] (k * z) / k) (ball (y₀ / k) ρ) ∧
      J (y₀ / k) = y₁ / k := by
  let A := fun z : ℂ => (z - y₀ / k) / (y₀ / k)
  have hA0 : A (y₀ / k) = 0 := by simp [A]
  have hm : MapsTo A (ball (y₀ / k) ρ) (ball 0 R) := by
    intro z hz
    rw [mem_ball, dist_zero_right, show A z = _ by rfl, norm_div]
    exact (div_lt_iff₀ (norm_pos_iff.mpr (div_ne_zero hy hk))).mpr
      ((by simpa only [dist_eq_norm] using mem_ball.mp hz : ‖z - y₀ / k‖ < ρ).trans_le hsub)
  refine ⟨fun z => g (A z) / k, ⟨⟨isOpen_ball, ?_⟩, ?_⟩, ?_, ?_⟩
  · intro z hz
    have hAd : DifferentiableAt ℂ A z :=
      (differentiableAt_id.sub_const _).div_const _
    exact ((hg.2.2.1.1.2 _ (hm hz)).comp z hAd).div_const _
  · intro z hz v hv he
    have h := hg.2.2.1.2 (hm hz) (hm hv) ((div_left_inj' hk).mp he)
    dsimp [A] at h
    exact sub_left_inj.mp ((div_left_inj' (div_ne_zero hy hk)).mp h)
  · intro z hz
    change (f c)^[i] (k * (g (A z) / k)) / k = z
    have he : (f c)^[i] (g (A z)) = y₀ * (1 + A z) := hg.2.2.2.2 (hm hz)
    rw [mul_comm k, div_mul_cancel₀ _ hk, he]
    dsimp [A]
    field_simp
    ring
  · change g (A (y₀ / k)) / k = y₁ / k
    rw [hA0, hg.2.1]

private theorem shift_slope_eq {c : ℂ} (T t : ℕ) (ys yt yT : ℂ)
    (hc : c ≠ 0) (hs : (f c)^[t] ys = yT) (ht : (f c)^[T] ys = yt) :
    deriv ((f c)^[T]) yT = deriv ((f c)^[T]) ys /
      (deriv ((f c)^[t]) ys / deriv ((f c)^[t]) yt) := by
  have he := derivative_commutation c T t ys
  change deriv ((f c)^[T]) ((f c)^[t] ys) * deriv ((f c)^[t]) ys =
    deriv ((f c)^[t]) ((f c)^[T] ys) * deriv ((f c)^[T]) ys at he
  rw [hs, ht] at he
  rw [div_div_eq_mul_div, mul_comm (deriv ((f c)^[T]) ys)]
  exact (eq_div_iff ((iterate_conformal hc t).2 ys (mem_univ ys))).mpr he

private theorem derivative_ratio_in_chart {F : Filter ℕ} {c : ℂ}
    (t : ℕ → ℕ) (χ : ℕ → ℂ → ℂ) (z : ℕ → ℂ) (R S : ℝ)
    (hR : 0 < R) (hS : 0 < S) (hz : Tendsto z F (𝓝 0))
    (hc : c ≠ 0)
    (hchart : ∀ᶠ n in F, Specs.YeChenExp.Base.UnivalentOn (ball 0 R) (χ n) ∧
      Specs.YeChenExp.Base.UnivalentOn (ball 0 S) ((f c)^[t n] ∘ χ n)) :
    Tendsto (fun n => deriv ((f c)^[t n]) (χ n (z n)) /
      deriv ((f c)^[t n]) (χ n 0)) F (𝓝 1) := by
  have hχ := moving_deriv_ratio χ z R hR (hchart.mono fun _ h => h.1) hz
  have hcomp := moving_deriv_ratio (fun n => (f c)^[t n] ∘ χ n) z S hS
    (hchart.mono fun _ h => h.2) hz
  have hlim := hcomp.div hχ (one_ne_zero : (1 : ℂ) ≠ 0)
  rw [div_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [hchart, hz.eventually (ball_mem_nhds 0 hR)] with n hn hzn
  have hz0 : (0 : ℂ) ∈ ball 0 R := mem_ball_self hR
  have hd (w : ℂ) := (hasDerivAt_iterate c (t n) w).differentiableAt
  have hne (w : ℂ) (hw : w ∈ ball 0 R) :
      deriv (χ n) w ≠ 0 :=
    univalent_deriv_ne hR hn.1 hw
  have hf (w : ℂ) := (iterate_conformal hc (t n)).2 w (mem_univ w)
  change (deriv ((f c)^[t n] ∘ χ n) (z n) / deriv ((f c)^[t n] ∘ χ n) 0) /
    (deriv (χ n) (z n) / deriv (χ n) 0) = _
  rw [deriv_comp (z n) (hd _) (hn.1.1.2 _ hzn), deriv_comp 0 (hd _) (hn.1.1.2 _ hz0)]
  field_simp [hne _ hzn, hne _ hz0, hf (χ n 0)]

private theorem uniform_relative_charts_of_small_charts
    (smallCharts : Specs.YeChenExp.MSmallCharts.small_relative_charts_type) :
    ∀ c μ Γ U r m x q ζ, RelativeOrbitHistory c μ Γ U r x q ζ →
      UniformRelativeCharts c Γ U m x q := by
  intro c μ Γ U r m x q ζ h
  obtain ⟨_, a, b, M, R, S, d, _, _, _, hR, hS, _, hd, hlocal, herror⟩ :=
    smallCharts c μ Γ U r m x q ζ h
  refine ⟨R, S, d, 4, hR, hS, hd, by norm_num, ?_⟩
  filter_upwards [hlocal, herror 1 zero_lt_one] with n hn herr
  refine ⟨hn.1, hn.2.1, ?_⟩
  intro i hi hiq
  obtain ⟨hinv, hchart⟩ := hn.2.2.2 i hi hiq
  refine ⟨hinv, ?_⟩
  intro χ ψ hχ
  obtain ⟨_, hu, hf⟩ := hchart χ ψ hχ
  refine ⟨hu, fun hw => ⟨?_, hf hw⟩⟩
  have hder := (abs_le.mp (herr i hi hiq χ ψ hχ)).2
  rw [one_mul] at hder
  change ‖deriv (relativeLagMap c (x n) (q n) i χ) 0‖ / 2 -
    relativeWidth c Γ (x n) (q n) m i ≤ relativeWidth c Γ (x n) (q n) m i at hder
  linarith only [hder, hw]

open private disk_simplyConnected from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MetricLaws
open private chart_mark_norm_lt from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MShiftRotations
open private lagComponent lagPoint_mem from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CLocalWidth
open private lagPiece_mapsTo_iterate from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CStep

private theorem shift_slope_le {A B : Set ℂ} {x z : ℂ} {g χ ψ : ℂ → ℂ}
    (ha : IsRiemannComponent A x) (ea : connectedComponentIn A x = A)
    (hb : IsRiemannComponent B (g x)) (eb : connectedComponentIn B (g x) = B)
    (hx : IsRiemannComponent B x) (ex : connectedComponentIn B x = B)
    (hg : Differentiable ℂ g) (hm : MapsTo g A B)
    (hp : BiholomorphicPair unitDisk B χ ψ) (h0 : χ 0 = g x) (he : χ z = x)
    (hz : ‖z‖ < 1 / 2)
    (hd : 1 / 2 < ‖deriv χ z / deriv χ 0‖)
    (hr : 1 / 2 < conformalRadius A x / conformalRadius B x) :
    ‖deriv g x‖ ≤ 8 := by
  have hv : z ∈ unitDisk := mem_ball_zero_iff.mpr (hz.trans (by norm_num))
  have hproper : unitDisk ≠ univ := by
    intro h
    have h1 : (1 : ℂ) ∈ unitDisk := h ▸ mem_univ _
    have := mem_ball_zero_iff.mp h1
    simp at this
  have hu : IsRiemannComponent unitDisk z := isRiemannComponent_of_domain isOpen_ball disk_simplyConnected hproper hv
  have eu := disk_simplyConnected.isPathConnected.isConnected.isPreconnected.connectedComponentIn hv
  have hcv := conformalRadius_covariance (f := χ) hu (show IsRiemannComponent B (χ z)
    from he.symm ▸ hx) ⟨ψ, by rw [eu, he, ex]; exact hp⟩
  rw [he, conformalRadius_unitDisk hv] at hcv
  have hr0 := conformalRadius_eq_norm_deriv hb (eb.symm ▸ hp) h0
  have hp0 := conformalRadius_pos hb
  rw [hr0] at hp0
  rw [norm_div] at hd
  have hd' : 1 / 2 * ‖deriv χ 0‖ ≤ ‖deriv χ z‖ := ((lt_div_iff₀ hp0).mp hd).le
  have hz' : (1 : ℝ) / 2 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hcomp : Specs.YeChenExp.Geometry.conformalRadius B (g x) / 4 ≤ Specs.YeChenExp.Geometry.conformalRadius B x := by
    rw [hr0, hcv]
    calc
      _ = 1 / 2 * ‖deriv χ 0‖ * (1 / 2) := by ring
      _ ≤ _ := mul_le_mul hd' hz' (by norm_num) (norm_nonneg _)
  have hA : IsOpen A := ha.1
  have hsp := conformalRadius_comp_le (f := g) ha hb
    (by rw [ea]; exact ⟨hA, fun v _ => hg v⟩) (by rw [ea, eb]; exact hm)
  have hl := (lt_div_iff₀ (conformalRadius_pos hx)).mp hr
  apply le_of_mul_le_mul_right _ (conformalRadius_pos ha)
  linarith only [hsp, hcomp, hl]

private theorem inverse_of_close_shift
    {c : ℂ} {μ : ℂ → ℂ} {Γ : Set ℂ} {U : FreeUltrafilter}
    {r : ℕ → ℝ} {m : ℕ} {x : ℕ → ℂ} {q : ℕ → ℕ} {ζ : ℂ}
    {ε w C : ℝ} {a b T l hlast : ℕ → ℕ} (s : ℕ → ℕ)
    (h : Specs.YeChenExp.MVanishingData.VanishingWidthHistory c μ Γ U r m x q ζ)
    (hc : UniformRelativeCharts c Γ U m x q) (hw : 0 < w)
    (hthird : Specs.YeChenExp.MShiftProximity.ThirdsSelection
      c Γ U m x q ε w C a b T l hlast)
    (hst : ∀ᶠ n in freeFilter U, l n + T n ≤ s n ∧ s n ≤ hlast n ∧
      PuzzleActive c Γ (x n) (q n) m (s n))
    (hdist : Tendsto (fun n =>
      hyperbolicDistance (lagPiece c Γ (x n) (q n) m (s n - T n))
        (lagPoint c (x n) (q n) (s n - T n)) (lagPoint c (x n) (q n) (s n)))
      (freeFilter U) (𝓝 0)) :
    let F := freeFilter U
    let y := fun n => lagPoint c (x n) (q n)
    let G := Specs.YeChenExp.Scales.rescaledIterate c r T
    let u := fun n => y n 0 / (r n : ℂ)
    let v := fun n => y n (T n) / (r n : ℂ)
    ∃ (ρ : ℝ) (J : ℕ → ℂ → ℂ), 0 < ρ ∧
      (∀ᶠ n in F, 1 ≤ T n ∧ T n < q n ∧ w ≤ relativeWidth c Γ (x n) (q n) m (T n)) ∧
      Tendsto u F (𝓝 ζ) ∧ Tendsto v F (𝓝 ζ) ∧
      (∀ᶠ n in F, Differentiable ℂ (G n) ∧
        Specs.YeChenExp.Base.UnivalentOn (ball (u n) ρ) (J n) ∧
        RightInvOn (J n) (G n) (ball (u n) ρ) ∧ J n (u n) = v n) ∧
      (Tendsto (fun n => deriv ((f c)^[T n]) (y n (s n))) F (𝓝 1) →
        Tendsto (fun n => deriv (G n) (v n)) F (𝓝 1)) ∧
      (Tendsto (fun n => lagRadius c Γ (x n) (q n) m (s n) /
        conformalRadius (lagPiece c Γ (x n) (q n) m (s n - T n)) (y n (s n))) F (𝓝 1) →
        ∀ᶠ n in F, ‖deriv (G n) (v n)‖ ≤ 16) := by
  dsimp only
  let F := Specs.YeChenExp.Limits.freeFilter U
  let y := fun n => lagPoint c (x n) (q n)
  let W := fun n => relativeWidth c Γ (x n) (q n) m
  have hΓ : PuzzleBoundary c Γ := h.1.2.1
  have hr : ∀ n, 0 < r n := h.1.2.2.1.1
  have hζ : ζ ≠ 0 := h.1.2.2.2.1
  have haLim : Tendsto (fun n => y n 0 / (r n : ℂ)) F (𝓝 ζ) := h.1.2.2.2.2.2.1
  have hr0 (n : ℕ) : (r n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hr n).ne'
  obtain ⟨R, S, d, B, hR, hS, hd, _, hcharts⟩ := hc
  let t := fun n => s n - T n
  let V := fun n => lagPiece c Γ (x n) (q n) m
  let χ := fun n => (normalizedRiemannPair (V n (t n)) (y n (t n))).1
  let ψ := fun n => (normalizedRiemannPair (V n (t n)) (y n (t n))).2
  let z := fun n => ψ n (y n (s n))
  let L := fun n => relativeLagMap c (x n) (q n) (t n) (χ n)
  have hlags : ∀ᶠ n in F,
      1 ≤ T n ∧ T n < q n ∧ w ≤ W n (T n) ∧
      1 ≤ a n ∧ a n ≤ t n ∧ t n ≤ s n ∧ s n < q n ∧ T n + t n = s n := by
    filter_upwards [hthird.1, hst] with n hn hs
    obtain ⟨hls, hsh, _⟩ := hs
    rcases hn with ⟨ha, hal, hlh, hhb, hbq, hT, haT, haW, hwT, hWT, _⟩
    exact ⟨hT, by omega, hwT.trans hWT, ha, by dsimp [t]; omega,
      Nat.sub_le _ _, by omega, by dsimp [t]; omega⟩
  have hpair : ∀ᶠ n in F, IsLagRiemannPair c Γ (x n) (q n) m (t n) (χ n) (ψ n) := by
    filter_upwards [hlags, hcharts] with n hn hh
    have htq : t n ≤ q n := by omega
    obtain ⟨hdm, he⟩ := lagComponent hΓ hh.2.1 htq (lagPoint_mem hh.2.1 htq)
    obtain ⟨_, hp, h0, _⟩ := normalized_riemann_pair hdm
    rw [he] at hp
    exact ⟨hp, h0⟩
  have hmem : ∀ᶠ n in F, y n (s n) ∈ V n (t n) := by
    filter_upwards [hthird.1, hst, hcharts] with n hn hs hh
    obtain ⟨_, hal, _, hhb, hbq, _, _, _, _, _, _, _, _, hsub⟩ := hn
    obtain ⟨hls, hsh, hact⟩ := hs
    exact (hsub (s n) (by omega) (by omega) hact).2 (lagPoint_mem hh.2.1 (by omega))
  have hz : Tendsto z F (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro e he
    let δ := min (e / 2) (1 / 2)
    have hδ : 0 < δ := lt_min (half_pos he) (by norm_num)
    have hδ₁ : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
    have hδe : δ < e := (min_le_left _ _).trans_lt (half_lt_self he)
    have hδa := Real.artanh_pos ⟨hδ, hδ₁⟩
    have hnear := hdist.eventually_lt_const
      (show (0 : ℝ≥0∞) < ENNReal.ofReal (2 * Real.artanh δ) by positivity)
    filter_upwards [hnear, hpair, hlags, hcharts] with n hn hp hl hh
    have htq : t n ≤ q n := by omega
    have heq := (lagComponent hΓ hh.2.1 htq (lagPoint_mem hh.2.1 htq)).2
    rw [dist_zero_right]
    exact (chart_mark_norm_lt hp.1 heq hp.2 hδ hδ₁ hn).trans hδe
  have hW : ∀ᶠ n in F, W n (t n) ≤ 1 := by
    filter_upwards [hlags, hthird.1, hcharts] with n hn ht hc
    have hyz : y n 0 ≠ 0 := by
      exact iterate_ne_zero hΓ.1 (by omega : 0 < q n - 0) (x n)
    have hpiece : lagPiece c Γ (x n) (q n) m 0 = centralPiece c Γ m := by
      exact (connectedComponentIn_eq hc.1).symm
    have hcenter : (0 : ℂ) ∈ lagPiece c Γ (x n) (q n) m 0 := by
      rw [hpiece]
      exact mem_connectedComponentIn (centralOrbitAvoids_of_recurs c Γ hΓ h.1.1.2 m)
    exact ((width_steps true c Γ (x n) (q n) m hΓ hc.2.1
      (fun _ => ⟨hcenter, hyz⟩)).2.1 (a n) (t n) hn.2.2.2.1 hn.2.2.2.2.1
        (by omega : t n ≤ q n)).trans ht.2.2.2.2.2.2.2.1
  have hmarks : ∀ᶠ n in F, (f c)^[t n] (y n (s n)) = y n (T n) ∧
      (f c)^[T n] (y n (s n)) = y n (t n) ∧ (f c)^[t n] (y n (t n)) = y n 0 := by
    filter_upwards [hlags] with n hn
    rcases hn with ⟨_, _, _, _, _, hts, hsq, he⟩
    refine ⟨?_, lag_iterate_mark c (x n) (q n) (s n) (T n) (by omega) hsq.le, ?_⟩
    · simpa only [show s n - t n = T n by omega] using
        lag_iterate_mark c (x n) (q n) (s n) (t n) hts hsq.le
    · simpa using lag_iterate_mark c (x n) (q n) (t n) (t n) le_rfl (by omega)
  have hχz : ∀ᶠ n in F, χ n (z n) = y n (s n) ∧ χ n 0 = y n (t n) :=
    (hpair.and hmem).mono fun _ hh => ⟨hh.1.1.2.2.2.2.2 hh.2, hh.1.2⟩
  have hlocal : ∀ᶠ n in F,
      Specs.YeChenExp.Base.UnivalentOn (ball 0 R) (L n) ∧
      L n 0 = 0 ∧ ‖deriv (L n) 0‖ ≤ B ∧
      Specs.YeChenExp.Base.UnivalentOn (ball 0 S) ((f c)^[t n] ∘ χ n) := by
    filter_upwards [hlags, hW, hcharts, hpair] with n hn hwt hh hp
    have ht : 1 ≤ t n := hn.2.2.2.1.trans hn.2.2.2.2.1
    have htq : t n ≤ q n := by omega
    obtain ⟨hL, hft⟩ := (hh.2.2 (t n) ht htq).2 (χ n) (ψ n) hp
    refine ⟨hL, ?_, hft hwt⟩
    change (f c)^[t n - 1] (χ n 0) - y n 1 = 0
    have hχ0 : χ n 0 = y n (t n) := hp.2
    rw [hχ0, lag_iterate_mark c (x n) (q n) (t n) (t n - 1) (by omega) htq,
      show t n - (t n - 1) = 1 by omega, sub_self]
  have hLlim := moving_univalent_value L z R B hR
    (hlocal.mono fun n hn => ⟨hn.1, hn.2.1, hn.2.2.1⟩) hz
  have hyT : Tendsto (fun n => y n (T n) / (r n : ℂ)) F (𝓝 ζ) := by
    have hexp := (Complex.continuous_exp.continuousAt (x := (0 : ℂ))).tendsto.comp hLlim
    simp only [Complex.exp_zero] at hexp
    have hlim := haLim.mul hexp
    rw [mul_one] at hlim
    refine hlim.congr' ?_
    filter_upwards [hlags, hmarks, hpair, hχz] with n hn hm hp hzχ
    have ht : 1 ≤ t n := hn.2.2.2.1.trans hn.2.2.2.2.1
    have he := relativeLagMap_exp ht (by omega : t n ≤ q n) hp (z n)
    change (f c)^[t n] (χ n (z n)) = y n 0 * Complex.exp (L n (z n)) at he
    rw [hzχ.1, hm.1] at he
    change y n 0 / (r n : ℂ) * Complex.exp (L n (z n)) = y n (T n) / (r n : ℂ)
    rw [he]
    ring
  have hratio : Tendsto (fun n => deriv ((f c)^[t n]) (y n (s n)) /
      deriv ((f c)^[t n]) (y n (t n))) F (𝓝 1) := by
    apply (derivative_ratio_in_chart t χ z 1 S zero_lt_one hS hz hΓ.1 ?_).congr'
    · exact hχz.mono (fun n hn => by dsimp only; rw [hn.1, hn.2])
    · filter_upwards [hpair, hlocal] with n hp hl
      exact ⟨⟨hp.1.1, hp.1.2.2.2.2.1.injOn⟩, hl.2.2.2⟩
  let D' := fun n => deriv ((f c)^[t n]) (y n (s n)) / deriv ((f c)^[t n]) (y n (t n))
  let d₀ := fun n => deriv ((f c)^[T n]) (y n (s n))
  have hscaled : (fun n => deriv (Specs.YeChenExp.Scales.rescaledIterate c r T n)
      (y n (T n) / (r n : ℂ))) =ᶠ[F] (fun n => d₀ n / D' n) := by
    filter_upwards [hmarks] with n hn
    change deriv (rescaledIterate c r T n) (y n (T n) / (r n : ℂ)) = d₀ n / D' n
    rw [deriv_rescaledIterate c r T n _ (hr n).ne', mul_comm, div_mul_cancel₀ _ (hr0 n)]
    exact shift_slope_eq (T n) (t n) (y n (s n)) (y n (t n)) (y n (T n)) hΓ.1 hn.1 hn.2.1
  let D := min (d / 2) (1 / 2)
  have hD : 0 < D := lt_min (half_pos hd) (by norm_num)
  let R₀ := D * min 1 w
  have hR₀ : 0 < R₀ := mul_pos hD (lt_min zero_lt_one hw)
  let ρ := R₀ * (‖ζ‖ / 2)
  have hρ : 0 < ρ := mul_pos hR₀ (half_pos (norm_pos_iff.mpr hζ))
  have hBranch : ∀ᶠ n in F, ∃ J : ℂ → ℂ,
      Specs.YeChenExp.Base.UnivalentOn (ball (y n 0 / (r n : ℂ)) ρ) J ∧
      RightInvOn J (Specs.YeChenExp.Scales.rescaledIterate c r T n)
        (ball (y n 0 / (r n : ℂ)) ρ) ∧
      J (y n 0 / (r n : ℂ)) = y n (T n) / (r n : ℂ) := by
    filter_upwards [hlags, hcharts, haLim.norm.eventually_const_lt
      (half_lt_self (norm_pos_iff.mpr hζ))] with n hn hc hnorm
    have hTq := hn.2.1.le
    obtain ⟨g, hg⟩ := (hc.2.2 (T n) hn.1 hTq).1
    have hWp : 0 < W n (T n) := hw.trans_le hn.2.2.1
    have hsmall : ball (0 : ℂ) (2 * D * W n (T n)) ⊆ ball 0 (d * W n (T n)) :=
      ball_subset_ball (mul_le_mul_of_nonneg_right (by
        have hh : D ≤ d / 2 := min_le_left _ _
        linarith) hWp.le)
    obtain ⟨_, hg0, hgu, hgm, hge⟩ := hg
    have hg' : IsLagInverse c (lagPiece c Γ (x n) (q n) m (T n)) (T n)
        (y n (T n)) (logarithmicTerminal (y n 0)) (2 * D * W n (T n)) g :=
      ⟨by positivity, hg0, ⟨⟨isOpen_ball, fun _ hz => hgu.1.2 _ (hsmall hz)⟩,
        hgu.2.mono hsmall⟩, hgm.mono hsmall subset_rfl, hge.mono hsmall⟩
    have hrel := (relative_from_logarithmic hD (min_le_right _ _) hWp hg').1
    have hradius : R₀ ≤ D * min 1 (W n (T n)) :=
      mul_le_mul_of_nonneg_left (min_le_min_left 1 hn.2.2.1) hD.le
    have hsub : ρ ≤ (D * min 1 (W n (T n))) * ‖y n 0 / (r n : ℂ)‖ :=
      mul_le_mul hradius hnorm.le (by positivity) (hR₀.le.trans hradius)
    exact rescaled_inverse_branch (hr0 n)
      (iterate_ne_zero hΓ.1 (by omega : 0 < q n - 0) (x n))
      (mul_pos hD (lt_min zero_lt_one hWp)) hsub hrel
  classical
  let Branch := fun n (J : ℂ → ℂ) =>
    Specs.YeChenExp.Base.UnivalentOn (ball (y n 0 / (r n : ℂ)) ρ) J ∧
    RightInvOn J (Specs.YeChenExp.Scales.rescaledIterate c r T n)
      (ball (y n 0 / (r n : ℂ)) ρ) ∧ J (y n 0 / (r n : ℂ)) = y n (T n) / (r n : ℂ)
  let J := fun n => if hn : ∃ J, Branch n J then Classical.choose hn else id
  have hJ : ∀ᶠ n in F, Branch n (J n) := hBranch.mono fun n hn => by
    change ∃ J, Branch n J at hn
    simpa only [J, dite_eq_left hn] using Classical.choose_spec hn
  have hdiff (n : ℕ) :
      Differentiable ℂ (Specs.YeChenExp.Scales.rescaledIterate c r T n) := fun z =>
    ((hasDerivAt_iterate c (T n) ((r n : ℂ) * z)).differentiableAt.comp z
      (differentiableAt_id.const_mul (r n : ℂ))).div_const _
  refine ⟨ρ, J, hρ, hlags.mono (fun _ hn => ⟨hn.1, hn.2.1, hn.2.2.1⟩),
    haLim, hyT, hJ.mono (fun n hn => ⟨hdiff n, hn⟩), ?_, ?_⟩
  · intro hshift
    have hlim := hshift.div hratio (one_ne_zero : (1 : ℂ) ≠ 0)
    rw [div_one] at hlim
    exact hlim.congr' hscaled.symm
  · intro hrad
    have hχ := moving_deriv_ratio χ z 1 zero_lt_one
      (hpair.mono fun _ hp => ⟨hp.1.1, hp.1.2.2.2.2.1.injOn⟩) hz
    have hhalf : (1 : ℝ) / 2 < ‖(1 : ℂ)‖ := by norm_num
    filter_upwards [hscaled, hlags, hcharts, hmarks, hpair, hmem, hχz,
      hratio.norm.eventually_const_lt hhalf, hχ.norm.eventually_const_lt hhalf,
      hz.norm.eventually_lt_const (by norm_num : ‖(0 : ℂ)‖ < 1 / 2),
      hrad.eventually_const_lt (by norm_num : (1 : ℝ)/2 < 1)]
      with n he hl hh hm hp hx hχn hd' hdn hzn hrn
    obtain ⟨_, _, _, _, _, hts, hsq, heq⟩ := hl
    have hst' : s n - t n = T n := by omega
    have hmap := lagPiece_mapsTo_iterate hh.2.1 hts hsq.le
    rw [hst'] at hmap
    obtain ⟨ha, ea⟩ := lagComponent hΓ hh.2.1 hsq.le (lagPoint_mem hh.2.1 hsq.le)
    obtain ⟨hb, eb⟩ := lagComponent hΓ hh.2.1 (hts.trans hsq.le)
      (lagPoint_mem hh.2.1 (hts.trans hsq.le))
    obtain ⟨hc', ec⟩ := lagComponent hΓ hh.2.1 (hts.trans hsq.le) hx
    have hbound : ‖d₀ n‖ ≤ 8 := by
      refine shift_slope_le (g := (f c)^[T n]) (z := z n) (x := y n (s n))
        (B := V n (t n)) (χ := χ n) (ψ := ψ n) ha ea
        (by rw [hm.2.1]; exact hb) (by rw [hm.2.1]; exact eb) hc' ec
        (fun v => (hasDerivAt_iterate c (T n) v).differentiableAt)
        hmap hp.1 (hp.2.trans hm.2.1.symm) hχn.1 hzn hdn hrn
    change 1 / 2 < ‖D' n‖ at hd'
    change deriv (Specs.YeChenExp.Scales.rescaledIterate c r T n)
      (y n (T n) / (r n : ℂ)) = d₀ n / D' n at he
    rw [he, norm_div]
    exact (div_le_iff₀ (by linarith : 0 < ‖D' n‖)).mpr (by linarith only [hd', hbound])

private theorem marked_inverse_of_relative_charts
    (shift : vanishing_width_shift_multiplier_type)
    (charts : ∀ c μ Γ U r m x q ζ, RelativeOrbitHistory c μ Γ U r x q ζ →
      UniformRelativeCharts c Γ U m x q) :
    vanishing_width_marked_inverse_type := by
  intro c μ Γ U r m x q ζ h
  obtain ⟨ε, w, C, _, hw, _, a, b, T, l, hlast, s, e, hthird, _, hst, hdist,
    _, _, _, _, _, _, _, _, _, _, _, _, _, hshift⟩ := shift c μ Γ U r m x q ζ h
  obtain ⟨ρ, J, hρ, hlags, ha, hb, hbranch, htransfer, _⟩ :=
    inverse_of_close_shift s h (charts c μ Γ U r m x q ζ h.1) hw hthird
      (hst.mono fun _ hn => ⟨hn.1, hn.2.1, hn.2.2.1⟩) hdist
  exact ⟨T, w, ρ, J, hw, hρ, hlags, ha, hb, htransfer hshift, hbranch⟩

/-- Transfer the shift multiplier and construct an inverse on a disk of uniform radius. -/
theorem vanishing_width_marked_inverse_conditional
    (shift : vanishing_width_shift_multiplier_type)
    (smallCharts : small_relative_charts_type) :
    vanishing_width_marked_inverse_type :=
  marked_inverse_of_relative_charts shift (uniform_relative_charts_of_small_charts smallCharts)

end YeChenExp

theorem _root_.«YeChenExp».«vanishing_width_marked_inverse» : _root_.«Specs».«YeChenExp».«MPreGermMarkedInverse».«vanishing_width_marked_inverse_type» :=
  @_root_.«YeChenExp».«vanishing_width_marked_inverse_conditional» (@_root_.«YeChenExp».«vanishing_width_shift_multiplier») (@_root_.«YeChenExp».«small_relative_charts»)

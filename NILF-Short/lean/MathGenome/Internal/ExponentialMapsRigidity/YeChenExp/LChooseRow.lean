import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LChooseRow
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.L235
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CPuzzle
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LEntrySupport
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LRowData
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Orbit
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Ultra

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.L234
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.L235
noncomputable section

open Filter Function MeasureTheory Metric Set Specs.YeChenExp
open scoped ENNReal Topology

namespace YeChenExp

open LEntries Limits LMarkedBranches
open private choose_eventually from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.M162EscapingAdditive
open private matches_at_marks from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.L235

/-- A continuous right inverse of a map close to translation stays on the
bounded branch determined by its value at one mark. -/
private theorem inverse_close_to_translation
    {A G : ℂ → ℂ} {D : Set ℂ} {v a : ℂ} {H R ε : ℝ}
    (hD : IsPreconnected D) (ha : a ∈ D)
    (hdom : ∀ z ∈ D, ‖z‖ ≤ H) (hcont : ContinuousOn G D)
    (hinv : EqOn (A ∘ G) id D) (hmark : ‖G a‖ ≤ R)
    (hmargin : H + ‖v‖ + ε < R)
    (hforward : ∀ u, ‖u‖ ≤ R → ‖A u - (u - v)‖ ≤ ε) :
    ∀ z ∈ D, ‖G z - (z + v)‖ ≤ ε := by
  have hinside (z : ℂ) (hz : z ∈ D) (hb : ‖G z‖ ≤ R) :
      ‖G z - (z + v)‖ ≤ ε := by
    have hf := hforward (G z) hb
    have he : A (G z) = z := hinv hz
    rw [he] at hf
    rwa [← norm_neg, show -(G z - (z + v)) = z - (G z - v) by ring]
  have hstrict (z : ℂ) (hz : z ∈ D) (hb : ‖G z‖ ≤ R) : ‖G z‖ < R := by
    have hsum := norm_add_le (G z - (z + v)) (z + v)
    rw [sub_add_cancel] at hsum
    linarith [hinside z hz hb, norm_add_le z v, hdom z hz]
  intro z hz
  apply hinside z hz
  by_contra! hout
  have hiv := hD.intermediate_value ha hz hcont.norm
  obtain ⟨u, hu, he⟩ := hiv (show R ∈ Icc ‖G a‖ ‖G z‖ from ⟨hmark, hout.le⟩)
  exact (hstrict u hu he.le).ne he

private theorem lagPoint_from_later {c x : ℂ} {Q T j : ℕ}
    (hj : j ≤ T) (hT : T ≤ Q) :
    LRecordChart.recordPastPoint c T (CPuzzleDef.lagPoint c x Q T) j = CPuzzleDef.lagPoint c x Q j := by
  change (Specs.YeChenExp.Exp.f c)^[T - j] ((Specs.YeChenExp.Exp.f c)^[Q - T] x) =
    (Specs.YeChenExp.Exp.f c)^[Q - j] x
  rw [← iterate_add_apply, show T - j + (Q - T) = Q - j by omega]

private theorem uniform_chart_estimate {ι : Type} {l : Filter ι} {M : ι → ℂ → ℂ}
    {L : ℂ → ℂ} (hM : TendstoLocallyUniformlyOn M L l univ) (R : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ Z : ℂ, ‖Z‖ ≤ R → ‖M i Z - L Z‖ ≤ ε := by
  have hu := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
    (isCompact_closedBall (0 : ℂ) R)).mp (hM.mono (subset_univ _))
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu ε hε] with i hi Z hZ
  rw [← dist_eq_norm, dist_comm]
  exact (hi Z (by simpa using hZ)).le

private theorem chart_norm {r s : ℝ} {w ξ : ℂ} (hr : 0 < r) (hs : 0 < s)
    (hξ : ‖ξ‖ = 1) (Z : ℂ) :
    ‖recordChart r s w ξ Z / (r : ℂ) - w‖ = s * ‖Z‖ := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  change ‖(r : ℂ) * (w + (s : ℂ) * ξ * Z) / (r : ℂ) - w‖ = _
  rw [mul_div_cancel_left₀ _ hr', add_sub_cancel_left, norm_mul, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg hs.le, hξ, mul_one]

private theorem marked_inverse_chart_estimate {c : ℂ} {r s H ε : ℝ} {w ξ a y v : ℂ}
    {T : ℕ} {γ : ℂ → ℂ}
    (hr : 0 < r) (hs : 0 < s) (hξ : ‖ξ‖ = 1) (hH : 1 ≤ H)
    (ha : ‖a - w‖ < s) (hv : ‖v‖ ≤ 1) (hε : ε ≤ 1)
    (hu : Base.UnivalentOn (Base.disk w ((H + 1) * s)) γ)
    (hm : (r : ℂ) * γ a = y)
    (hi : EqOn (Specs.YeChenExp.Scales.rescaledIterate c (fun _ => r) (fun _ => T) 0 ∘ γ)
      id (Base.disk w ((H + 1) * s)))
    (hy : ‖recordChartInv r s w ξ y - v‖ ≤ ε)
    (hf : ∀ Z : ℂ, ‖Z‖ ≤ H + 4 → ‖recordChartIterate c r s w ξ T Z - (Z - v)‖ ≤ ε) :
    ∀ Z : ℂ, ‖Z‖ ≤ H →
      ‖recordChartInv r s w ξ ((r : ℂ) * γ (recordChart r s w ξ Z / (r : ℂ))) -
        (Z + v)‖ ≤ ε := by
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hξ' : ξ ≠ 0 := by intro h; simp [h] at hξ
  let C := recordChart r s w ξ
  let Cinv := recordChartInv r s w ξ
  have hl : LeftInverse Cinv C := recordChart_leftInverse r s w ξ hr.ne' hs.ne' hξ'
  have hright : RightInverse Cinv C := recordChart_rightInverse r s w ξ hr.ne' hs.ne' hξ'
  let z₀ := Cinv ((r : ℂ) * a)
  have hz₀ : C z₀ / (r : ℂ) = a := by
    change C (Cinv ((r : ℂ) * a)) / (r : ℂ) = a
    rw [hright, mul_div_cancel_left₀ _ hr']
  have hzn := chart_norm (w := w) hr hs hξ z₀
  change ‖C z₀ / (r : ℂ) - w‖ = _ at hzn
  rw [hz₀] at hzn
  have hz₀ball : z₀ ∈ closedBall (0 : ℂ) H := by
    have hz : ‖z₀‖ < 1 := by
      apply lt_of_not_ge
      intro hn
      exact (not_lt_of_ge (le_mul_of_one_le_right hs.le hn)) (hzn ▸ ha)
    simpa using hz.le.trans hH
  let X : ℂ → ℂ := fun Z => C Z / (r : ℂ)
  let G : ℂ → ℂ := fun Z => Cinv ((r : ℂ) * γ (X Z))
  have hX : MapsTo X (closedBall 0 H) (Base.disk w ((H + 1) * s)) := by
    intro Z hZ
    have hb : ‖Z‖ ≤ H := by simpa using hZ
    change dist (C Z / (r : ℂ)) w < _
    rw [dist_eq_norm, chart_norm hr hs hξ]
    exact (mul_lt_mul_of_pos_left (show ‖Z‖ < H + 1 by linarith) hs).trans_eq (mul_comm _ _)
  have hcontX : Continuous X := by unfold X C recordChart LRecordChart.recordChart; fun_prop
  have hcontInv : Continuous Cinv := by unfold Cinv recordChartInv LRecordChart.recordChartInv; fun_prop
  have hcontγ : ContinuousOn γ (Base.disk w ((H + 1) * s)) :=
    fun z hz => (hu.1.2 z hz).continuousAt.continuousWithinAt
  have hcontG : ContinuousOn G (closedBall 0 H) :=
    hcontInv.comp_continuousOn ((continuousOn_const.mul (hcontγ.comp hcontX.continuousOn hX)))
  have hIG : EqOn (recordChartIterate c r s w ξ T ∘ G) id (closedBall 0 H) := by
    intro Z hZ
    have hh : (Specs.YeChenExp.Exp.f c)^[T] ((r : ℂ) * γ (X Z)) / (r : ℂ) = X Z :=
      hi (hX hZ)
    have hh' := (div_eq_div_iff hr' hr').mp (hh.trans (show X Z = C Z / (r : ℂ) from rfl))
    have he := mul_right_cancel₀ hr' hh'
    change Cinv ((Specs.YeChenExp.Exp.f c)^[T] (C (Cinv ((r : ℂ) * γ (X Z))))) = Z
    rw [hright, he, hl]
  have hmG : ‖G z₀‖ ≤ H + 4 := by
    change ‖Cinv ((r : ℂ) * γ (C z₀ / (r : ℂ)))‖ ≤ _
    rw [hz₀, hm]
    have ht := norm_add_le (Cinv y - v) v
    rw [sub_add_cancel] at ht
    linarith
  have hres := inverse_close_to_translation (convex_closedBall (0 : ℂ) H).isPreconnected
    hz₀ball (fun Z hz => by simpa using hz) hcontG hIG hmG (by linarith) hf
  exact fun Z hZ => hres Z (by simpa using hZ)

open private record_axes gap_in_row from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.L234

private theorem chart_test_at_radius
    {c w ξ v : ℂ} {r s : ℕ → ℝ} {t : ℕ × ℕ → ℕ} {F : Filter (ℕ × ℕ)}
    {ε : ℝ} (hξ : ‖ξ‖ = 1) (R : ℝ) (hε : 0 < ε)
    (hb : TendstoLocallyUniformlyOn (fun (k : ℕ × ℕ) (z : ℂ) =>
      (Scales.rescaledIterate c r (fun _ => t k) k.2 (w + (s k.1 : ℂ) * z) - w) /
        (s k.1 : ℂ)) (fun z => z - v) F univ) :
    ∀ᶠ k in F, ∀ Z : ℂ, ‖Z‖ ≤ R →
      ‖recordChartIterate c (r k.2) (s k.1) w ξ (t k) Z - (Z - v / ξ)‖ ≤ ε := by
  have hξ0 : ξ ≠ 0 := by intro h; simp [h] at hξ
  let B (k : ℕ × ℕ) (z : ℂ) :=
    (Scales.rescaledIterate c r (fun _ => t k) k.2 (w + (s k.1 : ℂ) * z) - w) /
      (s k.1 : ℂ)
  filter_upwards [uniform_chart_estimate hb R hε] with k hk Z hZ
  have h := hk (ξ * Z) (by rwa [norm_mul, hξ, one_mul])
  have heq : recordChartIterate c (r k.2) (s k.1) w ξ (t k) Z = B k (ξ * Z) / ξ := by
    change ((Exp.f c)^[t k] ((r k.2 : ℂ) * (w + (s k.1 : ℂ) * ξ * Z)) /
      (r k.2 : ℂ) - w) / ((s k.1 : ℂ) * ξ) = _
    simp only [B, Scales.rescaledIterate, div_div, mul_assoc]
  rw [heq, show Z - v / ξ = (ξ * Z - v) / ξ by field_simp, ←sub_div, norm_div, hξ, div_one]
  exact h

set_option maxHeartbeats 1200000 in
private theorem row_at_mark
    (records : L234.consecutiveRecordTranslations_type ∨
      (L232.positiveWidthsZeroInfimum_type ∧ LRecordPair.consecutiveReturnRecords_type))
    (common : L235.commonInverseBranch_type ∨ LCommonContinuation.commonContinuation_type)
    {c : ℂ} {Γ E : Set ℂ} {μ : ℂ → ℂ} {U : FreeUltrafilter}
    {r : ℕ → ℝ} {α : ℝ} {ν : ProbabilityMeasure ℂ}
    (hreg : MRegime.MRegime c μ) (hΓ : CPuzzleDef.PuzzleBoundary c Γ) (hr : Scales.IsScale U r)
    (hE : FirstEntrySource c Γ μ E) (hα : IsEntryRadius c U r α)
    (hν : IsEntryDistributionLimit c U r α E ν) (m h : ℕ) (hh : 1 ≤ h)
    {w : ℂ} {x : ℕ → ℂ} (hmarked : IsMarkedEntrySequence c U r α E ν w x) :
    ∃ (s : ℝ) (ξ : ℂ) (β : ℝ) (p T : ℕ → ℕ) (ρ : ℕ → ℕ → ℝ) (g : ℕ → ℕ → ℂ → ℂ),
      LRowData.IsRecordRow c U r α E ν w h s ξ β p T Γ m x ρ g := by
  classical
  let l := freeFilter U
  let H : ℝ := h
  let ε : ℝ := 1 / H
  have hH : 1 ≤ H := by
    change (1 : ℝ) ≤ (h : ℝ)
    exact_mod_cast hh
  have hHpos : 0 < H := by linarith
  have hε : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := (div_le_iff₀ hHpos).mpr (by linarith)
  have hc : c ≠ 0 := hreg.1.1
  have hαpos : 0 < α := zero_lt_one.trans hα.1.1
  have hwNorm : ‖w‖ = α := (entrySupportCircle hc hE hr hα hν).2.2.2 hmarked.1
  have ha := hmarked.2.2
  obtain ⟨V⟩ := freeUltrafilter_nonempty
  let F := jointFilter (freeFilter V) l
  have : NeBot (freeFilter V) := V.1.neBot
  let Q n := orbitFirstEntryTime c r α n (x n)
  let a n := rescaledFirstEntry c r α n (x n)
  let y n j := CPuzzleDef.lagPoint c (x n) (Q n) j
  let Y n j := rescaledLagPoint c (x n) (r n) (Q n) j
  have hYa (n : ℕ) :
      LMarkedBranches.rescaledLagPoint c (x n) (r n) (LEntries.orbitFirstEntryTime c r α n (x n)) 0 =
        a n := rescaledLagPoint_firstEntry c r α n (x n)
  let Δ n i := ‖Y n i - a n‖
  have tests : ∃ (p T : ℕ × ℕ → ℕ) (s : ℕ → ℝ) (ξ : ℂ) (β : ℝ),
      (∀ j, (fun n => T (j,n)) ∈ Scales.effectiveTimes c U r ∧
        ∀ᶠ n in l, 1 ≤ p (j,n) ∧ p (j,n) < T (j,n) ∧ T (j,n) ≤ Q n ∧
          ∀ i, 1 ≤ i → i < T (j,n) → Δ n (p (j,n)) ≤ Δ n i) ∧
      (∀ j, 0 < s j ∧ Tendsto (fun n => Δ n (p (j,n))) l (𝓝 (s j))) ∧
      Tendsto s atTop (𝓝 0) ∧
      (let e (k : ℕ × ℕ) := CWidthDef.relativeWidth c Γ (x k.2) (Q k.2) m (T k)
       Tendsto (fun k => (Exp.b c (T k)).toReal / r k.2) F (𝓝 0) ∧
       Tendsto e F (𝓝 0) ∧ Tendsto (fun k => s k.1 / e k) F (𝓝 0)) ∧
      (ξ = w / (α : ℂ) ∨ ξ = -(w / (α : ℂ))) ∧ β ∈ Icc (0 : ℝ) 1 ∧
      (∀ᶠ k in F, ∀ Z : ℂ, ‖Z‖ ≤ H →
        ‖recordChartIterate c (r k.2) (s k.1) w ξ (p k) Z - (Z + Complex.I)‖ ≤ ε) ∧
      (∀ᶠ k in F, ∀ Z : ℂ, ‖Z‖ ≤ H + 4 →
        ‖recordChartIterate c (r k.2) (s k.1) w ξ (T k) Z -
          (Z - Complex.I * (β : ℂ))‖ ≤ ε) ∧
      Tendsto (fun k => recordChartInv (r k.2) (s k.1) w ξ (y k.2 (T k)))
        F (𝓝 (Complex.I * (β : ℂ))) ∧
      ∀ᶠ k in F, ∀ i ≤ T k, α - ε * s k.1 ≤ ‖Y k.2 i‖ ∧
        α - ε * s k.1 ≤ ‖Scales.rescaledIterate c r (fun _ => i) k.2 w‖ := by
    rcases records with old | ⟨widths, pairs⟩
    · obtain ⟨p, T, s, ξ, β, ht, hs, hsz, he, hξ, hβ, ⟨hMp, hMT, hy⟩, _, hmod⟩ :=
        old hreg hΓ hr hE hα hν m hmarked V
      refine ⟨p, T, s, ξ, β, ?_, hs, hsz, he, hξ, hβ, uniform_chart_estimate hMp H hε,
        uniform_chart_estimate hMT (H + 4) hε, hy, hmod ε hε⟩
      exact fun j => ⟨(ht j).2.1, (ht j).2.2.mono fun _ hn =>
        ⟨hn.1, hn.2.1, hn.2.2.1, fun i hi hiT => (hn.2.2.2.2 i hi hiT).2⟩⟩
    obtain ⟨p, T, s, ξ, β, ht, hs, hsz, he, hξ, hβ, hnorm, ⟨hBp, hBT, hy⟩, hmod⟩ :=
      record_axes widths pairs hreg hΓ hr hE hα hν m hmarked V
    have hξ0 : ξ ≠ 0 := by intro h; simp [h] at hnorm
    refine ⟨p, T, s, ξ, β, ?_, hs, hsz, he, hξ, hβ, ?_, ?_, hy, hmod ε hε⟩
    · exact fun j => ⟨(ht j).2.1, (ht j).2.2.mono fun _ hn =>
        ⟨hn.1, hn.2.1, hn.2.2.1, fun i hi hiT => (hn.2.2.2.2 i hi hiT).2⟩⟩
    · have hv : -(ξ * Complex.I) / ξ = -Complex.I := by field_simp
      simpa only [hv, sub_neg_eq_add] using
        chart_test_at_radius (t := p) (s := s) (r := r) (w := w) (c := c) hnorm H hε hBp
    · have hv : ξ * (Complex.I * (β : ℂ)) / ξ = Complex.I * (β : ℂ) := by field_simp
      simpa only [hv] using
        chart_test_at_radius (t := T) (s := s) (r := r) (w := w) (c := c) hnorm (H + 4) hε hBT
  obtain ⟨p, T, s, ξ, β, htimes, hs, hsz, ⟨hbz, hez, hsez⟩, hξ, hβ,
    hforwardP, hforwardT, hyT, hmod⟩ := tests
  let e (k : ℕ × ℕ) := CWidthDef.relativeWidth c Γ (x k.2) (Q k.2) m (T k)
  let v : ℂ := Complex.I * (β : ℂ)
  have hv : ‖v‖ ≤ 1 := by
    simpa [v, norm_mul, Complex.norm_real, Real.norm_of_nonneg hβ.1] using hβ.2
  have hξNorm : ‖ξ‖ = 1 := by
    rcases hξ with hξ | hξ <;>
      rw [hξ] <;>
      simp [Complex.norm_real, Real.norm_of_nonneg hαpos.le, hwNorm, hαpos.ne']
  have hTrows (j : ℕ) : (fun n => T (j, n)) ∈ Specs.YeChenExp.Scales.effectiveTimes c U r ∧
      ∀ᶠ n in l, 1 ≤ T (j, n) ∧ T (j, n) ≤ Q n :=
    ⟨(htimes j).1, (htimes j).2.mono (fun _ h => ⟨by omega, h.2.2.1⟩)⟩
  obtain ⟨_, c₀, _, _, hc₀, _, hbounds⟩ :=
    markedRescaledBranchBounds c μ Γ E m U r α ν w hreg hΓ hE hr hα
  obtain ⟨ρ, hρ⟩ := choose_eventually (hbounds x hmarked)
  obtain ⟨g, hhistory⟩ := choose_eventually hρ
  have hepos : ∀ᶠ k in F, 0 < e k := by
    refine eventually_curry_iff.mpr (Eventually.of_forall fun j => ?_)
    filter_upwards [hhistory, (hTrows j).2] with n hhist ht
    have hpos := (hhist.1.2.2 (T (j,n)) ht.1 ht.2).2.1
    change 0 < c₀ * min 1 (e (j,n)) at hpos
    exact (lt_min_iff.mp (pos_of_mul_pos_right hpos hc₀.le)).2
  have hcompeting :=
    (matches_at_marks common (V := V) hreg hΓ hr hE hα hν m hmarked T s hTrows
      (fun j => (hs j).1) hsz hez hsez hepos).2 H (α / 2) (half_pos hαpos)
  have hratio : ∀ᶠ k in F, s k.1 / e k < c₀ / (H + 3) ∧ e k < 1 :=
    (hsez.eventually_lt_const (div_pos hc₀ (by positivity))).and
      (hez.eventually_lt_const zero_lt_one)
  have bsmall : ∀ᶠ k in F, (Specs.YeChenExp.Exp.b c (T k)).toReal / r k.2 < ε :=
    hbz.eventually_lt_const hε
  have hmarkerr : ∀ᶠ k in F, ‖recordChartInv (r k.2) (s k.1) w ξ (y k.2 (T k)) - v‖ ≤ ε :=
    ((Metric.tendsto_nhds.mp hyT) ε hε).mono fun k hk => by
      rw [dist_eq_norm] at hk
      exact hk.le
  have hsmallS : ∀ᶠ j in freeFilter V, H * s j < ε := by
    have hsV : Tendsto s (freeFilter V) (𝓝 0) := hsz.mono_left V.2
    have hh : Tendsto (fun j => H * s j) (freeFilter V) (𝓝 (H * 0)) := hsV.const_mul H
    rw [mul_zero] at hh
    exact hh.eventually_lt_const hε
  -- Choose the outer index after all the fixed-radius tests have been imposed.
  have hrows := (eventually_curry_iff.mp
    (hratio.and (bsmall.and (hforwardP.and (hforwardT.and (hmarkerr.and
    (hmod.and (hepos.and hcompeting))))))))
  obtain ⟨j, hsj, hj⟩ := (hsmallS.and hrows).exists
  have hjpos := (hs j).1
  have hclose : ∀ᶠ n in l, ‖a n - w‖ < s j := by
    simpa [dist_eq_norm] using (Metric.tendsto_nhds.mp ha (s j) hjpos)
  refine ⟨s j, ξ, β, (fun n => p (j, n)), (fun n => T (j, n)), ρ, g, ?_⟩
  refine ⟨hh, hr, hmarked, hαpos, hwNorm, hjpos, hξ, hβ, hsj, (hTrows j).1, ?_⟩
  have hgap := gap_in_row (Y := Y) (p := fun n => p (j,n)) (T := fun n => T (j,n))
    hjpos hε ha (hs j).2 ((htimes j).2.mono fun _ hn => hn.2.2.2)
  filter_upwards [(htimes j).2, hj, hclose, hhistory, hgap] with n htime htests hac hhist hdistn
  obtain ⟨hp, hpT, hTQ, _⟩ := htime
  have hTp : 0 < T (j, n) := by omega
  obtain ⟨⟨hse, hel⟩, hb, hfp, hft, hy, hmodn, hep, hcomp⟩ := htests
  have hrn := hr.1 n
  have hrC : (r n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrn.ne'
  have hben : Specs.YeChenExp.Exp.b c (T (j, n)) / ENNReal.ofReal (r n) < ENNReal.ofReal ε := by
    have hfinite : Specs.YeChenExp.Exp.b c (T (j, n)) ≠ ⊤ := (b_finite c hTp).ne
    rw [← ENNReal.ofReal_toReal hfinite, ← ENNReal.ofReal_div_of_pos hrn]
    exact (ENNReal.ofReal_lt_ofReal_iff hε).mpr hb
  refine ⟨hp, hpT, hTQ, hben, hhist.1.1, hy, ?_, ?_⟩
  · constructor
    · intro i hi hiT
      rw [lagPoint_from_later hiT.le hTQ]
      change s j - ε * s j ≤ ‖Y n i - w‖
      rw [show s j - ε * s j = (1 - ε) * s j by ring]
      exact (hdistn i hi hiT).2
    · intro i hi
      rw [lagPoint_from_later hi hTQ]
      obtain ⟨hprev, hnext⟩ := hmodn i hi
      change α - ε * s j ≤ ‖y n i / (r n : ℂ)‖ at hprev
      rw [Complex.norm_div, Complex.norm_real, Real.norm_of_nonneg hrn.le] at hprev
      exact ⟨hprev, hnext⟩
  · let D := Base.disk w ((H + 1) * s j)
    let γ₀ := rescaledHistoryBranch (r n) (a n) (g n) (T (j, n))
    obtain ⟨_, _, hrad, hu, hm, hi, _⟩ := hhist.1.2.2 (T (j,n)) hTp hTQ
    rw [hYa n] at hrad hu hm hi
    have hscale := (div_lt_div_iff₀ hep (show 0 < H + 3 by positivity)).mp hse
    have hsub₀ : D ⊆ Base.disk (a n) (c₀ * min 1 (e (j,n))) := by
      rw [min_eq_right hel.le]
      apply ball_subset_ball'
      rw [dist_comm, dist_eq_norm]
      linarith only [hscale, hac, hjpos]
    have haD : a n ∈ D := mem_ball.mpr (by
      rw [dist_eq_norm]
      exact hac.trans_le (le_mul_of_one_le_left hjpos.le (by linarith)))
    have huD : Base.UnivalentOn D γ₀ :=
      ⟨⟨isOpen_ball, fun z hz => hu.1.2 z (hsub₀ hz)⟩, hu.2.mono hsub₀⟩
    have hgmark : (r n : ℂ) * γ₀ (a n) = y n (T (j, n)) := by
      change γ₀ (a n) = Y n (T (j,n)) at hm
      rw [hm]
      change (r n : ℂ) * (y n (T (j, n)) / (r n : ℂ)) = _
      exact mul_div_cancel₀ _ hrC
    have hinverse := marked_inverse_chart_estimate hrn hjpos hξNorm hH hac hv hε1
      huD hgmark (hi.mono hsub₀) hy hft
    intro Z hZ
    let z := recordChart (r n) (s j) w ξ Z / (r n : ℂ)
    have hzNorm : ‖z - w‖ ≤ H * s j := by
      rw [chart_norm hrn hjpos hξNorm, mul_comm H]
      exact mul_le_mul_of_nonneg_left hZ hjpos.le
    have hzD : z ∈ D := by
      change dist z w < _
      rw [dist_eq_norm]
      exact hzNorm.trans_lt (by linarith)
    have hzR := hsub₀ hzD
    have hzρ : z ∈ Base.disk (a n) (‖a n‖ * ρ n (T (j,n))) :=
      ball_subset_ball hrad hzR
    refine ⟨hfp Z hZ, hft Z (by linarith), hzρ, ?_, ?_⟩
    · change ‖recordChartInv (r n) (s j) w ξ ((r n : ℂ) * γ₀ z) - (Z + v)‖ ≤ ε
      exact hinverse Z hZ
    · intro x' Q' hx' horbit hend
      have hend' : LMarkedBranches.rescaledLagPoint c x' (r n) Q' 0 = z :=
        congrArg (fun u : ℂ => u / (r n : ℂ)) hend
      have hz' : ‖LMarkedBranches.rescaledLagPoint c x' (r n) Q' 0 - w‖ ≤ H * s j := by rwa [hend']
      obtain ⟨hlen, hlift⟩ := hcomp Q' x' hx' hz'
        (fun i hi => by simpa [div_mul_eq_mul_div] using horbit i hi)
      refine ⟨hlen, ?_⟩
      have heq := hlift ((H + 1) * s j) γ₀
        (show Y n 0 ∈ D by rw [show Y n 0 = a n from hYa n]; exact haD)
        (show LMarkedBranches.rescaledLagPoint c x' (r n) Q' 0 ∈ D by rwa [hend'])
        (fun u hu => (huD.1.2 u hu).continuousAt.continuousWithinAt)
        (show γ₀ (Y n 0) = Y n (T (j,n)) by rw [show Y n 0 = a n from hYa n]; exact hm)
        (hi.mono hsub₀)
      change LMarkedBranches.rescaledLagPoint c x' (r n) Q' (T (j,n)) =
        γ₀ (LMarkedBranches.rescaledLagPoint c x' (r n) Q' 0) at heq
      rw [hend'] at heq
      exact heq

private theorem row_times {c w ξ : ℂ} {E Γ : Set ℂ} {U : FreeUltrafilter}
    {r : ℕ → ℝ} {α s β : ℝ} {ν : ProbabilityMeasure ℂ} {h m : ℕ}
    {p T : ℕ → ℕ} {x : ℕ → ℂ} {ρ : ℕ → ℕ → ℝ} {g : ℕ → ℕ → ℂ → ℂ}
    (hc : c ≠ 0) (row : LRowData.IsRecordRow c U r α E ν w h s ξ β p T Γ m x ρ g) :
    Tendsto T (freeFilter U) atTop := by
  obtain ⟨_, hr, _, _, _, _, _, _, _, _, htail⟩ := row
  let ε : ℝ := 1 / (h : ℝ)
  have hz : Tendsto (fun n => ENNReal.ofReal (ε * r n)) (freeFilter U) (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (hr.2.const_mul ε)
  refine tendsto_atTop.2 fun N => ?_
  filter_upwards [htail, hz.eventually_lt_const (b_positive hc N)] with n hn hN
  have hq : Exp.b c (T n) / ENNReal.ofReal (r n) < ENNReal.ofReal ε := hn.2.2.2.1
  have hb := (ENNReal.div_lt_iff (Or.inl (ENNReal.ofReal_pos.mpr (hr.1 n)).ne')
    (Or.inl ENNReal.ofReal_ne_top)).mp hq
  rw [← ENNReal.ofReal_mul (show 0 ≤ ε by unfold ε; positivity)] at hb
  exact le_of_not_gt fun h => (hb.trans hN).not_ge (b_antitone c h.le)

private theorem chooseRowFromLocalData
    (records : L234.consecutiveRecordTranslations_type ∨
      (L232.positiveWidthsZeroInfimum_type ∧ LRecordPair.consecutiveReturnRecords_type))
    (common : L235.commonInverseBranch_type ∨ LCommonContinuation.commonContinuation_type) :
    LChooseRow.chooseRecordRow_type := by
  intro c Γ E μ U r α ν hreg hΓ hr hE hα hν m h hh w hw
  obtain ⟨x, hx, ha⟩ := (entrySupportApproximation hE.2.1 hν w hw).2
  obtain ⟨s, ξ, β, p, T, ρ, g, row⟩ :=
    row_at_mark records common hreg hΓ hr hE hα hν m h hh (w := w) (x := x) ⟨hw, hx, ha⟩
  exact ⟨x, s, ξ, β, p, T, ρ, g, row, row_times hreg.1.1 row⟩

theorem chooseRecordRow_conditional
    (records : L234.consecutiveRecordTranslations_type)
    (common : L235.commonInverseBranch_type) :
    LChooseRow.chooseRecordRow_type :=
  chooseRowFromLocalData (.inl records) (.inl common)

theorem _root_.«YeChenExp».«chooseRecordRow» : _root_.«Specs».«YeChenExp».«LChooseRow».«chooseRecordRow_type» :=
  chooseRowFromLocalData (.inr ⟨positiveWidthsZeroInfimum, consecutiveReturnRecords⟩)
    (.inr commonContinuation)

end YeChenExp

import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LExtraTime
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LEntrySupport
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Ultra
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.L232
open Filter Function Set
open scoped Topology

namespace YeChenExp

open Specs.YeChenExp

open private choose_small_errors from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LEntrySupport

private theorem window_of_marked_minimum
    {c : ℂ} {Γ E : Set ℂ} {μ : ℂ → ℂ} {U : Limits.FreeUltrafilter}
    {r : ℕ → ℝ} {α : ℝ} {ν : MeasureTheory.ProbabilityMeasure ℂ}
    (hc : c ≠ 0) (hr : Scales.IsScale U r) (hE : LEntries.FirstEntrySource c Γ μ E)
    (hα : LEntries.IsEntryRadius c U r α) (hν : LEntries.IsEntryDistributionLimit c U r α E ν)
    (i : ℕ → ℕ) (ε : ℝ) (hε : 0 < ε)
    (hmin : ∀ {w : ℂ} {x : ℕ → ℂ},
      LMarkedBranches.IsMarkedEntrySequence c U r α E ν w x →
        α ≤ (freeFilter U).liminf (fun n =>
          L232.forwardMinimum c r n (i n) (rescaledFirstEntry c r α n (x n)))) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in freeFilter U, ∀ x ∈ E,
      Metric.infDist (rescaledFirstEntry c r α n x) (entrySupport ν) < δ →
      ∀ k ≤ orbitFirstEntryTime c r α n x + i n, α - ε ≤ ‖(Exp.f c)^[k] x‖ / r n := by
  classical
  let : NeBot (freeFilter U) := inferInstanceAs (NeBot U.1.toFilter)
  let W := entrySupport ν
  let a := rescaledFirstEntry c r α
  let Q := orbitFirstEntryTime c r α
  let Bad (n : ℕ) (x : ℂ) :=
    ∃ k ≤ Q n x + i n, ‖(Exp.f c)^[k] x‖ / r n < α - ε

  obtain ⟨hWne, hWcompact, _, _⟩ := entrySupportCircle hc hE hr hα hν
  by_contra hUniform
  have hBad (δ : ℝ) (hδ : 0 < δ) :
      ∀ᶠ n in freeFilter U, ∃ x ∈ E, Metric.infDist (a n x) W < δ ∧ Bad n x := by
    have hNot : ¬ ∀ᶠ n in U.1.toFilter, ∀ x ∈ E, Metric.infDist (a n x) W < δ →
        ∀ k ≤ Q n x + i n, α - ε ≤ ‖(Exp.f c)^[k] x‖ / r n :=
      fun h => hUniform ⟨δ, hδ, h⟩
    have hn := U.1.eventually_not.mpr hNot
    filter_upwards [hn] with n hn
    push Not at hn
    exact hn
  obtain ⟨x, hx, hdist, hxBad⟩ := choose_small_errors (fun n z => Metric.infDist (a n z) W)
    Bad (fun _ _ => Metric.infDist_nonneg) hBad
  choose y hy hd using fun n => hWcompact.exists_infDist_eq_dist hWne (a n (x n))
  obtain ⟨w, hw, hyw⟩ := hWcompact.ultrafilter_le_nhds' (U.1.map y)
    (by exact Ultrafilter.mem_map.mpr (Eventually.of_forall hy))
  have hd0 : Tendsto (fun n => dist (a n (x n)) (y n)) (freeFilter U) (𝓝 0) :=
    hdist.congr' (Eventually.of_forall hd)
  have haLim : Tendsto (fun n => a n (x n)) (freeFilter U) (𝓝 w) :=
    (tendsto_iff_of_dist hd0).mpr (show Tendsto y (freeFilter U) (𝓝 w) from hyw)
  have hMarked : LMarkedBranches.IsMarkedEntrySequence c U r α E ν w x :=
    ⟨hw, hx, haLim⟩
  have hForward := hmin hMarked
  have hForwardBounded : (freeFilter U).IsBoundedUnder (· ≥ ·)
      (fun n => L232.forwardMinimum c r n (i n) (a n (x n))) :=
    isBoundedUnder_of_eventually_ge (a := 0) <| Eventually.of_forall fun n =>
      Finset.le_inf' _ _ (fun _ _ => norm_nonneg _)
  have hForwardEventually := eventually_lt_of_lt_liminf
    ((sub_lt_self α hε).trans_le hForward) hForwardBounded
  obtain ⟨ρ, hρ, hBefore⟩ := firstEntryRecordBounds hc hE hα 1 zero_lt_one
  have hScaleSmall : ∀ᶠ n in freeFilter U, r n < ρ := hr.2.eventually (gt_mem_nhds hρ)
  have hAll : ∀ᶠ n in freeFilter U, ¬ Bad n (x n) := by
    filter_upwards [hForwardEventually, hScaleSmall] with n hForwardN hrn
    rintro ⟨k, hk, hBadk⟩
    by_cases hEarly : k < Q n (x n)
    · have hNorm := (hBefore n (hr.1 n) hrn (x n) (hx n)).1 k hEarly
      have hScaled := (lt_div_iff₀ (hr.1 n)).mpr hNorm
      exact hBadk.not_ge ((sub_lt_self α hε).trans hScaled).le
    · let j := k - Q n (x n)
      have hj : j ≤ i n := Nat.sub_le_iff_le_add'.mpr hk
      have hkEq : j + Q n (x n) = k := Nat.sub_add_cancel (Nat.le_of_not_gt hEarly)
      have hMin : L232.forwardMinimum c r n (i n) (a n (x n)) ≤
          ‖Scales.rescaledIterate c r (fun _ => j) n (a n (x n))‖ :=
        Finset.inf'_le _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
      have hNormEq : ‖Scales.rescaledIterate c r (fun _ => j) n (a n (x n))‖ =
          ‖(Exp.f c)^[k] (x n)‖ / r n := by
        have hReal : (r n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (hr.1 n))
        have hCancel : (r n : ℂ) * a n (x n) = (Exp.f c)^[Q n (x n)] (x n) := by
          change (r n : ℂ) * ((Exp.f c)^[Q n (x n)] (x n) / (r n : ℂ)) = _
          rw [mul_comm, div_mul_cancel₀ _ hReal]
        rw [Scales.rescaledIterate, hCancel, ← iterate_add_apply, hkEq,
          norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hr.1 n)]
      exact hBadk.not_ge ((hForwardN.trans_le hMin).le.trans (le_of_eq hNormEq))
  obtain ⟨_, hn, hNotBad⟩ := (hxBad.and hAll).exists
  exact hNotBad hn

theorem firstEntryExtraTime_conditional
    (widths : L232.positiveWidthsZeroInfimum_type) :
    LExtraTime.firstEntryExtraTime_type := by
  intro c Γ E μ U r α ν hRegime hPuzzle hr hE hα hν i hi ε hε
  exact window_of_marked_minimum hRegime.1.1 hr hE hα hν i ε hε
    (fun {w x} hm => ((widths hRegime hPuzzle hr hE hα hν 0 hm).2.2.2 i hi).2.2.1)

end YeChenExp

theorem _root_.«YeChenExp».«firstEntryExtraTime» : _root_.«Specs».«YeChenExp».«LExtraTime».«firstEntryExtraTime_type» :=
  @_root_.«YeChenExp».«firstEntryExtraTime_conditional» (@_root_.«YeChenExp».«positiveWidthsZeroInfimum»)

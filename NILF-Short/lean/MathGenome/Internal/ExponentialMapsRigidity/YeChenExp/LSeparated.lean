import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LSeparated
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.KoebeLimit
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LEntrySupport
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LMarkedBranches
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.NoTrapping
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.L232
noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped Topology

namespace YeChenExp

open Specs.YeChenExp
open Specs.YeChenExp.Base (disk UnivalentOn)
open Specs.YeChenExp.LEntries
open Specs.YeChenExp.LMarkedBranches
open Specs.YeChenExp.LSeparated
open private freeFilter_neBot from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Ultra
open private ball_domain from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Koebe
open private tendsto_at_moving_point from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.KoebeLimit

open private univalent_of_affine_limit rescaled_differentiable prefix_univalent
  univalent_mono rescaledIterate_apply_lag rescaled_nonzero from
  MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.L232
open private effectiveTime_of_eventually_le from
  MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.M151

private theorem no_effective_coincidence
    (inputs : L232.positiveWidthsZeroInfimum_type ∨ LSmallReturns.smallReturns_type)
    {c : ℂ} {Γ E : Set ℂ} {μ : ℂ → ℂ} {U : Limits.FreeUltrafilter}
    {r : ℕ → ℝ} {α : ℝ} {ν : ProbabilityMeasure ℂ}
    (regime : MRegime.MRegime c μ) (puzzle : CPuzzleDef.PuzzleBoundary c Γ)
    (scale : Scales.IsScale U r) (source : FirstEntrySource c Γ μ E)
    (radius : IsEntryRadius c U r α) (law : IsEntryDistributionLimit c U r α E ν)
    (m : ℕ) {w : ℂ} {x : ℕ → ℂ} (mark : IsMarkedEntrySequence c U r α E ν w x)
    (j : ℕ → ℕ) (jeff : j ∈ Scales.effectiveTimes c U r)
    (jpos : ∀ᶠ n in Limits.freeFilter U, 1 ≤ j n) :
    ¬ Tendsto (fun n => rescaledLagPoint c (x n) (r n)
        (orbitFirstEntryTime c r α n (x n)) (j n)) (Limits.freeFilter U) (𝓝 w) := by
  intro hb
  let l := Limits.freeFilter U
  let : l.NeBot := freeFilter_neBot U
  let Q n := orbitFirstEntryTime c r α n (x n)
  let a n := rescaledFirstEntry c r α n (x n)
  let b n := rescaledLagPoint c (x n) (r n) (Q n) (j n)
  let F := Scales.rescaledIterate c r j
  change Tendsto b l (𝓝 w) at hb
  have ha : Tendsto a l (𝓝 w) := mark.2.2
  have hc : c ≠ 0 := regime.1.1
  have hw : ‖w‖ = α := (entrySupportCircle hc source scale radius law).2.2.2 mark.1
  have hwfixed : w ∉ entryFixedPoints c U r := by
    intro h
    exact radius.2 ⟨w, Or.inl h, hw⟩
  -- Fix one row of the affine limit before shrinking to a disk about w.
  have hwindow : ∃ R : ℝ, 0 < R ∧ ∀ᶠ n in l,
      j n ≤ Q n ∧ UnivalentOn (disk w R) (F n) := by
    rcases inputs with widths | returns
    · obtain ⟨hbefore, ⟨R, hR, hu⟩, _⟩ :=
        (widths regime puzzle scale source radius law m mark).2.2.2 j jeff
      exact ⟨R, hR, (hbefore.and hu).mono fun n hn => ⟨hn.1.le, hn.2 (j n) le_rfl⟩⟩
    obtain ⟨η, hanti, hη, hlim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
    obtain ⟨_, D, _, d, hd, hrow, _, _, hf, hpass⟩ :=
      returns regime puzzle scale source radius law m mark U η hη hanti.antitone hlim
    have hu := univalent_of_affine_limit (l := l.curry l) (a := fun p => a p.2)
      (η := fun p => η p.1) hd (fun p => hη p.1)
      (fun p => rescaled_differentiable c r (D p.1) p.2) hf
    obtain ⟨h, hh⟩ := (Filter.eventually_curry_iff.mp (hu.and (hpass j jeff))).exists
    let R := (d / 2 * η h) / 2
    have hR : 0 < R := half_pos (mul_pos (half_pos hd) (hη h))
    refine ⟨R, hR, ?_⟩
    filter_upwards [hh, (hrow h).2.2, Metric.tendsto_nhds.mp ha R hR] with n hn hr han
    have hjD : j n ≤ D h n := hn.2.le
    have hsub : disk w R ⊆ disk (a n) (d / 2 * η h) := by
      apply ball_subset_ball'
      rw [dist_comm]
      dsimp only [R] at han ⊢
      linarith
    exact ⟨hjD.trans (hr.2.1.trans hr.2.2.1), univalent_mono
      (prefix_univalent (r := r) (n := n) (scale.1 n) hjD hn.1) hsub⟩
  obtain ⟨R, hR, hwin⟩ := hwindow
  have hFu := hwin.mono fun _ hn => hn.2
  have hFa : Tendsto (fun n => F n (b n)) l (𝓝 w) := by
    refine ha.congr' (hwin.mono ?_)
    intro n hn
    have heq := (rescaledIterate_apply_lag (c := c) (x := x n) (q := Q n) (n := n)
        (D := j n) (j := j n) (r := r) (scale.1 n)).symm
    rw [Nat.sub_add_cancel hn.1] at heq
    exact heq
  have hK : closedBall w (R / 2) ⊆ disk w R := closedBall_subset_ball (half_lt_self hR)
  obtain ⟨_, C, _, hC, hbound⟩ := koebe_compact_bounds l (fun _ => disk w R)
    (disk w R) F b w (ball_domain hR) (mem_ball_self hR) hb hFu
    (fun _ _ h => Eventually.of_forall fun _ => h) _ (isCompact_closedBall _ _) hK
  let M := ‖w‖ + 1
  let B := closedBall (0 : ℂ) M
  let D := closedBall (0 : ℂ) (4 * M / (R / 2)) \ ball 0 (R / 4 / C)
  have hD : IsCompact D := (isCompact_closedBall _ _).diff isOpen_ball
  have hD0 : (0 : ℂ) ∉ D := fun h => h.2 (mem_ball_self (by positivity))
  have hrows : ∀ᶠ n in l, UnivalentOn (disk w R) (F n) ∧
      F n (b n) ∈ B ∧ deriv (F n) (b n) ∈ D := by
    filter_upwards [hFu, jpos, hbound, Metric.tendsto_nhds.mp hb _ (half_pos hR),
      Metric.tendsto_nhds.mp hFa (R / 4) (by positivity),
      hFa.norm.eventually_lt_const (lt_add_one ‖w‖)] with n hu hj he hbn hn hM
    refine ⟨hu, mem_closedBall_zero_iff.mpr hM.le, ?_, ?_⟩
    · have hsub : disk (b n) (R / 2) ⊆ disk w R := ball_subset_ball' (by linarith)
      have hd : R / 2 * ‖deriv (F n) (b n)‖ / 4 ≤ ‖F n (b n)‖ := by
        by_contra! h
        obtain ⟨z, _, hz⟩ := quarter (F n) (b n) (R / 2) (half_pos hR)
          (univalent_mono hu hsub) (mem_ball.mpr (show dist (0 : ℂ) (F n (b n)) < _ by
            rwa [dist_zero_left]))
        exact rescaled_nonzero (r := r) (n := n) (j := j n) hc (scale.1 n) hj z hz
      rw [mem_closedBall, dist_zero_right, le_div_iff₀ (half_pos hR)]
      dsimp only [M]
      linarith
    -- A vanishing derivative would put a closed disk strictly inside itself.
    · intro hd
      rw [mem_ball, dist_zero_right, lt_div_iff₀ hC] at hd
      apply no_trapping_affine (c := ⟨c, hc⟩) (a := 0) (b := (r n : ℂ)) (x := w)
        (not_hyperbolic_of_all_repelling (c := ⟨c, hc⟩) regime.1.2.2.1)
        hj (Complex.ofReal_ne_zero.mpr (scale.1 n).ne') (half_pos hR)
      simp only [zero_add, sub_zero]
      change MapsTo (F n) (closedBall w (R / 2)) (ball w (R / 2))
      intro z hz
      have he' := (he z hz).1
      rw [← dist_eq_norm] at he'
      exact mem_ball.mpr ((dist_triangle _ (F n (b n)) w).trans_lt (by linarith))
  obtain ⟨G, hG, _, _, hGconv⟩ := koebe_marked_ultralimit U (fun _ => disk w R)
    (disk w R) F b w B D (ball_domain hR) (mem_ball_self hR) hb
    (isCompact_closedBall _ _) hD hD0 hrows (fun _ _ h => Eventually.of_forall fun _ => h)
  have hGw : G w = w :=
    tendsto_nhds_unique
      (tendsto_at_moving_point (hGconv.2.2 (isCompact_closedBall _ _) hK).2
        (closedBall_mem_nhds w (half_pos hR)) hb
        ((hG.1.2 w (mem_ball_self hR)).continuousAt))
      hFa
  exact hwfixed ⟨j, jeff, jpos, R, hR, G, hG, hGw,
    fun K hK hKV => ⟨Eventually.of_forall fun _ => subset_univ _, (hGconv.2.2 hK hKV).2⟩⟩

private theorem separated_of_returns
    (inputs : L232.positiveWidthsZeroInfimum_type ∨ LSmallReturns.smallReturns_type) :
    effectiveReturnDistancesSeparated_type := by
  classical
  intro c Γ E μ U r α ν regime puzzle scale source radius law m w x mark i ieff ipos
  let l := Limits.freeFilter U
  let : l.NeBot := freeFilter_neBot U
  let Q n := orbitFirstEntryTime c r α n (x n)
  let a n := rescaledLagPoint c (x n) (r n) (Q n) 0
  let Δ n j := ‖rescaledLagPoint c (x n) (r n) (Q n) j - a n‖
  let d n := minimumReturnDistance c (x n) (r n) (Q n) (i n)
  let L := limUnder l (fun n => (d n : EReal))
  have hlim : Tendsto (fun n => (d n : EReal)) l (𝓝 L) :=
    (U.1.map (fun n => (d n : EReal))).le_nhds_lim
  change 0 < L ∧ _
  refine ⟨?_, hlim⟩
  have hmin n (hn : 1 ≤ i n) : ∃ j, 1 ≤ j ∧ j ≤ i n ∧ d n = Δ n j := by
    obtain ⟨j, hj, heq⟩ := Finset.exists_mem_eq_inf' ⟨i n, Finset.mem_Icc.mpr ⟨hn, le_rfl⟩⟩ (Δ n)
    exact ⟨j, (Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2, by
      simpa only [d, minimumReturnDistance, dite_eq_left hn] using heq⟩
  -- The minimizing lag may vary with the index, but inherits the effective bound.
  let j n := if hn : 1 ≤ i n then (hmin n hn).choose else 1
  have hj : ∀ᶠ n in l, 1 ≤ j n ∧ j n ≤ i n ∧ d n = Δ n (j n) := by
    filter_upwards [ipos] with n hn
    simpa only [j, dite_eq_left hn] using (hmin n hn).choose_spec
  have jeff : j ∈ Scales.effectiveTimes c U r :=
    effectiveTime_of_eventually_le ieff (hj.mono fun _ h => h.2.1)
  have hnonneg : 0 ≤ L := ge_of_tendsto hlim
    (hj.mono fun n hn => by
      rw [hn.2.2]
      exact EReal.coe_nonneg.mpr (norm_nonneg _))
  by_contra! hn
  have hL : L = 0 := le_antisymm hn hnonneg
  have hd0 : Tendsto d l (𝓝 0) := EReal.tendsto_coe.mp (by simpa only [hL, EReal.coe_zero] using hlim)
  have hΔ0 : Tendsto (fun n => Δ n (j n)) l (𝓝 0) :=
    hd0.congr' (hj.mono fun _ h => h.2.2)
  have hdiff : Tendsto (fun n => rescaledLagPoint c (x n) (r n) (Q n) (j n) - a n) l (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hΔ0
  have ha : Tendsto a l (𝓝 w) := by
    simpa only [a, Q, rescaledLagPoint_firstEntry] using mark.2.2
  exact no_effective_coincidence inputs regime puzzle scale source radius law m mark j
    jeff (hj.mono fun _ h => h.1) (by simpa only [sub_add_cancel, zero_add] using hdiff.add ha)

theorem effectiveReturnDistancesSeparated_conditional
    (widths : L232.positiveWidthsZeroInfimum_type) :
    effectiveReturnDistancesSeparated_type :=
  separated_of_returns (.inl widths)

theorem effectiveReturnDistancesSeparated : effectiveReturnDistancesSeparated_type :=
  separated_of_returns (.inr smallReturns)

end YeChenExp

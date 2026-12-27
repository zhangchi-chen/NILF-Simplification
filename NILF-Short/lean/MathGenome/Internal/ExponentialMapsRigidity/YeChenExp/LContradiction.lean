import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LContradiction
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LAreaBound
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LSourceSet
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.SingularRecurrence
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.TwoBands
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LChooseRadius
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LEntrySupport
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Ultra
import Mathlib.Analysis.SpecificLimits.Basic

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LAreaBound
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LSourceSet
open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace YeChenExp

open Specs.YeChenExp
open Specs.YeChenExp.Limits
open private source_pool from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LSourceSet
open private stretchDomain labels_at_depth from
  MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LRecoverLabels
open private LAreaBound.sample_area LAreaBound.disk_area_le from
  MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LAreaBound

private theorem no_standing_from_sample
    (src : Specs.YeChenExp.LSourceSet.exists_compact_first_entry_source_type ∨
      (L192.successiveMinimaLogRatio_type ∧ M121.accumulation_at_zero_type))
    (input : Specs.YeChenExp.LAreaBound.competitionAreaBound_type ∨
      (LSelectedStretch.competitionSelectedStretch_type ∧ L252.competitionCrossingDepth_type)) :
    Specs.YeChenExp.LContradiction.no_standing_type := by
  intro c μ standing
  have regime : Specs.YeChenExp.MRegime.MRegime c μ :=
    ⟨standing, singular_recurrence c μ standing⟩
  obtain ⟨_, _, _, _, _, _, k, _, boundary, _, _⟩ :=
    two_bands standing.1 (∅ : Set ℂ) isCompact_empty
  obtain ⟨E, source⟩ : ∃ E : Set ℂ, LEntries.FirstEntrySource c
      (Specs.YeChenExp.TwoBands.highBandBoundary c k) μ E := by
    rcases src with sourceSet | ⟨ratio, acc⟩
    · obtain ⟨E, _, hE⟩ := sourceSet c μ _ regime boundary
      exact ⟨E, hE⟩
    obtain ⟨B, hB, hpos, good⟩ := source_pool ratio acc c μ _ regime boundary
    exact ⟨B, good B Subset.rfl hB hpos⟩
  obtain ⟨R, hR⟩ := source.1.subset_ball (0 : ℂ)
  obtain ⟨U⟩ := (freeUltrafilter_nonempty : Nonempty Specs.YeChenExp.Limits.FreeUltrafilter)
  let r : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have scale : Specs.YeChenExp.Scales.IsScale U r :=
    ⟨fun n => by dsimp [r]; positivity,
      tendsto_one_div_add_atTop_nhds_zero_nat.mono_left U.2⟩
  obtain ⟨_, α, radius⟩ := choose_entry_radius c μ U r regime scale
  obtain ⟨ν, law, _⟩ := entryDistributionLimitExists source scale radius
  obtain ⟨V⟩ := (freeUltrafilter_nonempty : Nonempty Specs.YeChenExp.Limits.FreeUltrafilter)
  let A : ℕ → ℕ := fun h => h + 1
  have hA : Tendsto A (Specs.YeChenExp.Limits.freeFilter V) atTop :=
    (tendsto_atTop_mono (fun h => Nat.le_succ h) tendsto_id).mono_left V.2
  let mass := (Specs.YeChenExp.Base.planeArea E).toReal
  have hfinite : Base.planeArea E ≠ ∞ := (source.1.measure_lt_top (μ := Base.planeArea)).ne
  have hmass : 0 < mass := ENNReal.toReal_pos source.2.2.1.ne' hfinite
  let bound := Real.pi * (R + 1) ^ 2
  have hbound : 0 ≤ bound := mul_nonneg Real.pi_pos.le (sq_nonneg _)
  let N := max 1 (bound / (mass / 2)) + 1
  have hN : 1 < N := lt_add_of_le_of_pos (le_max_left _ _) zero_lt_one
  have hlarge : bound / (mass / 2) < N :=
    lt_add_of_le_of_pos (le_max_right _ _) zero_lt_one
  have inequality : ENNReal.ofReal N * (Base.planeArea E / 2) ≤ ENNReal.ofReal bound := by
    rcases input with areaBound | ⟨stretch, crossing⟩
    · obtain ⟨_, _, _, hstretch⟩ :=
        areaBound V (A := A) regime boundary scale source radius law (fun _ => Nat.succ_pos _) hA 0
      obtain ⟨_, _, _, _, hle⟩ := hstretch R hR N hN
      exact hle
    obtain ⟨F, δ, W, hS, _, hcoord, hAnn, hSlice, hSection, hcover, hstretch⟩ :=
      stretch V (A := A) regime boundary scale source radius law (fun _ => Nat.succ_pos _) hA 0
    let M := 4 * N
    have hM : 1 < M := by unfold M; linarith
    obtain ⟨J, _, hchart, _, happrox, hdeep⟩ := hstretch M hM
    obtain ⟨H, hH, hdom, hseg⟩ := stretchDomain hM
    have hcharts := hchart H hH
    obtain ⟨K, _, hboundK⟩ := crossing V regime boundary scale source radius law hA
      F δ W M H J hM hH hdom hseg hAnn hSlice hSection
      (hcharts.mono fun j hj x hx a ha =>
        let hc := hj x hx a ha
        ⟨hc.1, hc.2.1, hc.2.2.2⟩)
    have : NeBot (jointFilter (freeFilter V) (freeFilter U)) := (jointUltrafilter V.1 U.1).neBot
    obtain ⟨j, hφj, hcov, hj, hnear, hd, hk⟩ :=
      (hcoord.and (hcover.and (hcharts.and ((happrox (1 / 2) (by norm_num)).and
        ((hdeep K).and hboundK))))).exists
    let S := LCompetition.competitionSource (F j.1) (δ j.1) j.2
    let X := fun x => J j x (M : ℂ)
    have hlabels := labels_at_depth (F j.1) (δ j.1) j.2 (W j) X K hcov.2 hd hk
    have hweight : ∀ x ∈ S, N ≤ M * ‖deriv (J j x) (M : ℂ) / deriv (J j x) 1‖ ^ 2 := by
      intro x hx
      let z := deriv (J j x) (M : ℂ) / deriv (J j x) 1
      have hsmall : ‖z - 1‖ < 1 / 2 := (hnear x hx).2.2
      have ht := norm_sub_le z (z - 1)
      rw [sub_sub_cancel, norm_one] at ht
      have hsq : 1 ≤ 4 * ‖z‖ ^ 2 := by nlinarith [sq_nonneg (‖z‖ - 1 / 2)]
      change N ≤ 4 * N * ‖z‖ ^ 2
      nlinarith only [mul_le_mul_of_nonneg_left hsq (zero_lt_one.trans hN).le]
    let D := fun i => LCompetition.competitionDisk (F j.1) i j.2 (W j i)
    let φ := fun i => LCompetition.competitionCoordinate (F j.1) i j.2 (W j i)
    let ψ := fun i => (Geometry.normalizedRiemannPair (D i)
      (LCompetition.competitionCenter (F j.1) i j.2 (W j i))).1
    have hf : Differentiable ℂ (Exp.f c) := by
      change Differentiable ℂ (fun z => c * Complex.exp z)
      fun_prop
    have hlow : ENNReal.ofReal N * Base.planeArea S ≤ Base.planeArea (X '' S) :=
      (LAreaBound.sample_area (B := N) D φ ψ (fun i => (F j.1).T i j.2) (J j) hM hH hseg
        hf (hS j) (fun i => (hφj i).2.1) hcov.2 hj hlabels hweight).2
    have hinside : X '' S ⊆ Base.disk 0 (R + 1) := by
      rintro _ ⟨x, hx, rfl⟩
      have hxR : ‖x‖ < R := mem_ball_zero_iff.mp (hR hx.1.1)
      have hdist : ‖X x - x‖ < 1 / 2 := (hnear x hx).1
      have ht := norm_add_le (X x - x) x
      rw [sub_add_cancel] at ht
      exact mem_ball_zero_iff.mpr (by linarith)
    exact ((mul_le_mul_right hcov.1 _).trans hlow).trans
      ((measure_mono hinside).trans (LAreaBound.disk_area_le _))
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top inequality
  rw [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_ofReal (zero_le_one.trans hN.le),
    ENNReal.toReal_ofReal hbound, ENNReal.toReal_ofNat] at hreal
  exact (not_lt_of_ge hreal) ((div_lt_iff₀ (half_pos hmass)).mp hlarge)

/-- The final area contradiction, conditional on the source-set construction
and the product-limit area estimate. -/
theorem no_standing_conditional :
    Specs.YeChenExp.LSourceSet.exists_compact_first_entry_source_type →
    Specs.YeChenExp.LAreaBound.competitionAreaBound_type →
    Specs.YeChenExp.LContradiction.no_standing_type :=
  fun sourceSet areaBound => no_standing_from_sample (.inl sourceSet) (.inl areaBound)

theorem _root_.«YeChenExp».«no_standing» : _root_.«Specs».«YeChenExp».«LContradiction».«no_standing_type» :=
  no_standing_from_sample (.inr ⟨successiveMinimaLogRatio, accumulation_at_zero⟩)
    (.inr ⟨competitionSelectedStretch, competitionCrossingDepth⟩)

end YeChenExp

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LSmallCrossing
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LInfimum
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.L191
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.L231
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LCutoffWidth
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LEntrySupport
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.L191
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.L231
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LCutoffWidth
open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace YeChenExp

open Specs.YeChenExp

open private relativeWidth_nonneg from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CLocalWidth
open private lagPoint_truncate relativeWidth_truncate from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LSmallCrossing

open private relative_width_antitone uniform_source from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.L191
open private marked_entry_excludes_component from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.L231
open private first_entry_estimates from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.L231
open private effectiveTime_of_eventually_le from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.M151

open CWidthDef LEntries Limits LMarkedBranches Scales in
private def EffectiveWidthRows : Prop :=
  ∀ {c : ℂ} {Γ E : Set ℂ} {μ : ℂ → ℂ} {U : FreeUltrafilter}
    {r : ℕ → ℝ} {α : ℝ} {ν : ProbabilityMeasure ℂ},
    MRegime.MRegime c μ → CPuzzleDef.PuzzleBoundary c Γ → IsScale U r →
    FirstEntrySource c Γ μ E → IsEntryRadius c U r α →
    IsEntryDistributionLimit c U r α E ν →
    ∀ (m : ℕ) {w : ℂ} {x : ℕ → ℂ},
      IsMarkedEntrySequence c U r α E ν w x →
      let l := freeFilter U
      let Q n := orbitFirstEntryTime c r α n (x n)
      let W n i := relativeWidth c Γ (x n) (Q n) m i
      let I := {i ∈ effectiveTimes c U r | ∀ᶠ n in l, 1 ≤ i n ∧ i n ≤ Q n}
      (∀ i ∈ I, ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in l, δ < W n (i n)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ i ∈ effectiveTimes c U r,
        ∀ᶠ n in l, 1 ≤ i n ∧ i n ≤ Q n ∧ W n (i n) < ε

open CWidthDef LEntries Limits LMarkedBranches Scales in
private theorem lower_at_marked_lag
    (input : LInfimum.markedWidthInfimum_type ∨ LCutoffWidth.cutoffWidth_spec) :
  ∀ {c : ℂ} {Γ E : Set ℂ} {μ : ℂ → ℂ} {U : FreeUltrafilter}
    {r : ℕ → ℝ} {α : ℝ} {ν : ProbabilityMeasure ℂ},
    MRegime.MRegime c μ → CPuzzleDef.PuzzleBoundary c Γ → IsScale U r →
    FirstEntrySource c Γ μ E → IsEntryRadius c U r α →
    IsEntryDistributionLimit c U r α E ν →
    ∀ (m : ℕ) {w : ℂ} {x : ℕ → ℂ},
      IsMarkedEntrySequence c U r α E ν w x →
      let l := freeFilter U
      let Q n := orbitFirstEntryTime c r α n (x n)
      let W n i := relativeWidth c Γ (x n) (Q n) m i
      let I := {i ∈ effectiveTimes c U r | ∀ᶠ n in l, 1 ≤ i n ∧ i n ≤ Q n}
      ∀ i ∈ I, ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in l, δ < W n (i n) := by
  intro c Γ E μ U r α ν hreg hΓ hr hE hα hν m w x hmark l Q W I i hi
  rcases input with full | hcutoff
  · obtain ⟨hpos, ht⟩ := (full hreg hΓ hr hE hα hν m hmark).2.1 i hi
    obtain ⟨δ, hδ, hδu⟩ := EReal.exists_between_coe_real hpos
    exact ⟨δ, EReal.coe_pos.mp hδ,
      (ht.eventually (eventually_gt_nhds hδu)).mono fun _ h => EReal.coe_lt_coe_iff.mp h⟩
  have hαpos : 0 < α := zero_lt_one.trans hα.1.1
  obtain ⟨_, _, horbit⟩ := first_entry_estimates hΓ.1 hE hr hα m hmark.2.1
  have hterminal : Tendsto (fun n => CPuzzleDef.lagPoint c (x n) (Q n) 0 / (r n : ℂ))
      l (𝓝 w) := hmark.2.2
  obtain ⟨δ, hδ, htime⟩ := hi.1
  obtain ⟨ε, hε, hwidth⟩ := hcutoff hreg hΓ hr hE hα hν w hmark.1 m α δ hαpos hδ
  have hnear : ∀ᶠ n in l,
      ‖CPuzzleDef.lagPoint c (x n) (Q n) 0 / (r n : ℂ) - w‖ < ε := by
    simpa only [dist_eq_norm] using hterminal.eventually (Metric.ball_mem_nhds w hε)
  refine ⟨ε / 2, half_pos hε, ?_⟩
  filter_upwards [htime, hi.2, hwidth, hnear, horbit] with n ht hn hbound hclose ho
  have hpoint (k : ℕ) (hk : k ≤ i n) := lagPoint_truncate c (x n) hn.2 hk
  have hadm' : CPuzzleDef.PuzzleAdmissible c Γ
      (CPuzzleDef.lagPoint c (x n) (Q n) (i n)) (i n) m := by
    intro k hk
    rw [hpoint k hk]
    exact ho.2.1 k (hk.trans hn.2)
  have hbound' := hbound _ _ hn.1 hadm'
    (by rwa [hpoint 0 (Nat.zero_le _)])
    (fun k hk hk' => by rw [hpoint k hk'.le]; exact ho.2.2 k hk (hk'.le.trans hn.2)) ht
  rw [relativeWidth_truncate (m := m) c Γ (x n) hn.2] at hbound'
  exact (half_lt_self hε).trans_le hbound'

private theorem width_rows_of_obstruction
    (hcutoff : LCutoffWidth.cutoffWidth_spec)
    (block : ∀ {c : ℂ} {Γ E : Set ℂ} {μ : ℂ → ℂ} {U : Limits.FreeUltrafilter}
      {r : ℕ → ℝ} {α : ℝ} {ν : ProbabilityMeasure ℂ},
      MRegime.MRegime c μ → CPuzzleDef.PuzzleBoundary c Γ → Scales.IsScale U r →
      LEntries.FirstEntrySource c Γ μ E → LEntries.IsEntryRadius c U r α →
      LEntries.IsEntryDistributionLimit c U r α E ν →
      ∀ (m : ℕ) (w : ℂ) (x : ℕ → ℂ), w ∈ LEntries.entrySupport ν →
      (∀ n, x n ∈ E) →
      (∀ n, Field.IsLebesguePoint μ (x n) ∧ ‖μ (x n)‖ = 1) →
      (∃ a b : ℝ, 0 < a ∧ (∀ n, a ≤ ‖x n‖ ∧ ‖x n‖ ≤ b) ∧
        ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
          ∀ n s, 0 < s → s < δ → |Field.meanNormError μ (x n) s| < ε) →
      let l := Limits.freeFilter U
      let Q n := LEntries.orbitFirstEntryTime c r α n (x n)
      let y n i := CPuzzleDef.lagPoint c (x n) (Q n) i
      let W n i := CWidthDef.relativeWidth c Γ (x n) (Q n) m i
      (∀ᶠ n in l, 1 ≤ Q n) → w ≠ 0 →
      Tendsto (fun n => y n 0 / (r n : ℂ)) l (𝓝 w) →
      (∃ κ : ℝ, 0 < κ ∧ ∀ᶠ n in l, ∀ i, 1 ≤ i → i ≤ Q n → κ * r n ≤ ‖y n i‖) →
      ¬ ∃ γ : ℝ, 0 < γ ∧ ∀ i ∈ Scales.effectiveTimes c U r,
        (∀ᶠ n in l, 1 ≤ i n ∧ i n ≤ Q n) →
        ∃ L : EReal, (γ : EReal) ≤ L ∧ Tendsto (fun n => (W n (i n) : EReal)) l (𝓝 L)) :
    EffectiveWidthRows := by
  intro c Γ E μ U r α ν hreg hΓ hr hE hα hν m w x hmark l Q W I
  obtain ⟨hw, hx, hentry⟩ := hmark
  let : l.NeBot := U.1.neBot
  have hαpos : 0 < α := zero_lt_one.trans hα.1.1
  have hnorm : ‖w‖ = α := (entrySupportCircle hΓ.1 hE hr hα hν).2.2.2 hw
  have hw₀ : w ≠ 0 := norm_pos_iff.mp (hnorm ▸ hαpos)
  have hterminal : Tendsto (fun n => CPuzzleDef.lagPoint c (x n) (Q n) 0 / (r n : ℂ))
      l (𝓝 w) := by
    exact hentry
  obtain ⟨hLeb, huniform, horbit⟩ := first_entry_estimates hΓ.1 hE hr hα m hx
  have hQ := horbit.mono fun _ h => h.1
  have hlags := horbit.mono fun _ h => h.2.2
  have hnoCommon := block hreg hΓ hr hE hα hν m w x hw hx hLeb huniform
    hQ hw₀ hterminal ⟨α, hαpos, hlags⟩
  constructor
  · exact lower_at_marked_lag (.inr hcutoff) hreg hΓ hr hE hα hν m
      (w := w) (x := x) ⟨hw, hx, hentry⟩
  · intro ε hε
    by_contra hbad
    refine hnoCommon ⟨ε, hε, fun i hi hq => ?_⟩
    have hn : ¬ ∀ᶠ n in l, W n (i n) < ε :=
      fun hs => hbad ⟨i, hi, (hq.and hs).mono fun _ h => ⟨h.1.1, h.1.2, h.2⟩⟩
    let F := U.1.map (fun n => (W n (i n) : EReal))
    have ht : Tendsto (fun n => (W n (i n) : EReal)) l (𝓝 F.lim) := F.le_nhds_lim
    refine ⟨F.lim, ge_of_tendsto ht ?_, ht⟩
    exact (U.1.eventually_not.mpr hn).mono fun _ h => EReal.coe_le_coe_iff.mpr (le_of_not_gt h)

private theorem infimum_of_width_rows (rows : EffectiveWidthRows) :
    LInfimum.markedWidthInfimum_type := by
  intro c Γ E μ U r α ν hreg hΓ hr hE hα hν m w x hmark l Q W I L
  let : l.NeBot := U.1.neBot
  obtain ⟨lower, upper⟩ := rows hreg hΓ hr hE hα hν m hmark
  have hQlim : Tendsto (fun n => W n (Q n)) l (𝓝 0) := by
    refine tendsto_order.2 ⟨fun _ ha => Eventually.of_forall fun n =>
      ha.trans_le (relativeWidth_nonneg c Γ (x n) (Q n) m (Q n)), ?_⟩
    intro ε hε
    obtain ⟨i, _, hi⟩ := upper ε hε
    exact hi.mono fun n hn =>
      (relative_width_antitone c Γ (x n) (Q n) m hn.2.1).trans_lt hn.2.2
  have hpositive (i : ℕ → ℕ) (hi : i ∈ I) :
      0 < L i ∧ Tendsto (fun n => (W n (i n) : EReal)) l (𝓝 (L i)) := by
    obtain ⟨δ, hd, hb⟩ := lower i hi
    let F := U.1.map (fun n => (W n (i n) : EReal))
    have ht : Tendsto (fun n => (W n (i n) : EReal)) l (𝓝 (L i)) :=
      tendsto_nhds_limUnder ⟨F.lim, F.le_nhds_lim⟩
    exact ⟨(EReal.coe_pos.mpr hd).trans_le
      (ge_of_tendsto ht (hb.mono fun _ h => EReal.coe_le_coe_iff.mpr h.le)), ht⟩
  refine ⟨hQlim, hpositive, ?_, ?_⟩
  · apply le_antisymm _ (le_iInf fun i : I => (hpositive i i.2).1.le)
    by_contra! hpos
    obtain ⟨γ, hγ, hlt⟩ := EReal.exists_between_coe_real hpos
    obtain ⟨i, hi, hu⟩ := upper γ (EReal.coe_pos.mp hγ)
    have hI : i ∈ I := ⟨hi, hu.mono fun _ h => ⟨h.1, h.2.1⟩⟩
    have hle : L i ≤ (γ : EReal) := le_of_tendsto (hpositive i hI).2
      (hu.mono fun _ h => EReal.coe_le_coe_iff.mpr h.2.2.le)
    exact hlt.not_ge ((iInf_le (fun j : I => L j) ⟨i, hI⟩).trans hle)
  · intro i hi
    by_contra hn
    have hle : ∀ᶠ n in l, Q n ≤ i n :=
      (U.1.eventually_not.mpr hn).mono fun _ h => le_of_not_gt h
    have hQI : Q ∈ I := ⟨effectiveTime_of_eventually_le hi hle, Eventually.of_forall fun n =>
      ⟨(firstEntryTime hE hr hα n (x n) (hmark.2.1 n)).1, le_rfl⟩⟩
    obtain ⟨δ, hd, hb⟩ := lower Q hQI
    exact hd.not_ge (ge_of_tendsto hQlim (hb.mono fun _ h => h.le))

theorem markedWidthInfimum_conditional
    (hcriterion : L191.commonInverseRadius_type)
    (hsupport : L231.entrySupport_subset_closedSingularSet_type)
    (hcutoff : LCutoffWidth.cutoffWidth_spec) :
    LInfimum.markedWidthInfimum_type := by
  refine infimum_of_width_rows (width_rows_of_obstruction hcutoff ?_)
  intro c Γ E μ U r α ν hreg hΓ hr hE hα hν m w x hw hx hLeb huniform
    l Q y W hQ hw₀ hterm haway hbound
  have htest := hcriterion c μ Γ U r x Q m w hreg hΓ hr hLeb
    (Or.inr huniform) hQ hw₀ hterm haway
  exact (htest.1.mpr hbound) ((hsupport hreg hΓ hE hr hα hν).1 hw)

open private positive_return_of_width from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LWidthReturn

private theorem width_rows_at_entry (pair : MMatchPair.source_matching_pair_type) :
    EffectiveWidthRows := by
  refine width_rows_of_obstruction cutoffWidth ?_
  intro c Γ E μ U r α ν hreg hΓ hr hE hα hν m w x hw hx hLeb huniform
    l Q y W hQ hw₀ hterm haway hbound
  have hsource := uniform_source hLeb (Or.inr huniform)
    ⟨0, fun h => hE.2.2.2.1 (h ▸ subset_closure (hx 0))⟩
  obtain ⟨D, hD, hwD, hsep⟩ :=
    positive_return_of_width pair c μ Γ U r x Q m w hreg hΓ hr hsource hQ hw₀ hterm haway hbound
  obtain ⟨d, _, _, hwd, _, _, _, _, _, _, _, _, _, hdata⟩ :=
    returnDomain_component hreg hΓ hr hw₀ hD hwD hsep
  exact marked_entry_excludes_component exclusion_of_rotations
    limiting_automorphisms_parabolic (Or.inr ⟨fixed_disk_first_entry_lift, fixed_disk_same_entry⟩)
    hΓ hE hr hα hν
    hw hx hterm hdata (mem_connectedComponentIn hwd)

theorem markedWidthInfimum : LInfimum.markedWidthInfimum_type :=
  infimum_of_width_rows (width_rows_at_entry source_matching_pair)

end YeChenExp

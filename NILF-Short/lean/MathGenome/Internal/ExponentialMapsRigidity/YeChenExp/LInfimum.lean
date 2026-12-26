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

private theorem markedWidthInfimum_of_obstruction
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
    LInfimum.markedWidthInfimum_type := by
  intro c Γ E μ U r α ν hreg hΓ hr hE hα hν m w x hmark l Q W I L
  obtain ⟨hw, hx, hentry⟩ := hmark
  let : l.NeBot := U.1.neBot
  have hαpos : 0 < α := zero_lt_one.trans hα.1.1
  have hnorm : ‖w‖ = α := (entrySupportCircle hΓ.1 hE hr hα hν).2.2.2 hw
  have hw₀ : w ≠ 0 := norm_pos_iff.mp (hnorm ▸ hαpos)
  have hterminal : Tendsto (fun n => CPuzzleDef.lagPoint c (x n) (Q n) 0 / (r n : ℂ))
      l (𝓝 w) := by
    exact hentry
  have hQ : ∀ᶠ n in l, 1 ≤ Q n := Eventually.of_forall fun n =>
    (firstEntryTime hE hr hα n (x n) (hx n)).1
  have hbefore : ∀ᶠ n in l, ∀ j < Q n, α * r n < ‖(Exp.f c)^[j] (x n)‖ := by
    obtain ⟨d, hd, hrecord⟩ := firstEntryRecordBounds hΓ.1 hE hα 1 zero_lt_one
    filter_upwards [hr.2.eventually_lt_const hd] with n hn
    exact (hrecord n (hr.1 n) hn (x n) (hx n)).1
  have hlags : ∀ᶠ n in l, ∀ j, 1 ≤ j → j ≤ Q n →
      α * r n ≤ ‖CPuzzleDef.lagPoint c (x n) (Q n) j‖ := by
    filter_upwards [hQ, hbefore] with n hqn hn
    intro j hj _
    exact (hn (Q n - j) (by omega)).le
  have hpiece (n j : ℕ) :
      CPuzzleDef.PuzzlePieceDefined c Γ j (x n) := (hE.2.2.2.2.1 (x n) (hx n)).2.2.1 j
  have hadm (n : ℕ) : CPuzzleDef.PuzzleAdmissible c Γ (x n) (Q n) m := by
    intro j _
    change (Exp.f c)^[m + j] ((Exp.f c)^[Q n - j] (x n)) ∉ Γ
    rw [← Function.iterate_add_apply]
    exact hpiece n _
  have hLeb (n : ℕ) : Field.IsLebesguePoint μ (x n) ∧ ‖μ (x n)‖ = 1 := by
    obtain ⟨hunit, hpoint, _, _⟩ := hE.2.2.2.2.1 (x n) (hx n)
    exact ⟨hpoint, hunit⟩
  have huniform : ∃ a b : ℝ, 0 < a ∧ (∀ n, a ≤ ‖x n‖ ∧ ‖x n‖ ≤ b) ∧
      ∀ ε : ℝ, 0 < ε → ∃ d : ℝ, 0 < d ∧
        ∀ n s, 0 < s → s < d → |Field.meanNormError μ (x n) s| < ε := by
    obtain ⟨a, ha, haball⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl (0 : ℂ)
      hE.2.2.2.1
    obtain ⟨b, hb⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℂ)).mp hE.1
    refine ⟨a, b, ha, fun n => ⟨?_, ?_⟩, ?_⟩
    · apply le_of_not_gt
      intro hn
      exact haball (by simpa only [Metric.mem_ball, dist_zero_right] using hn)
        (subset_closure (hx n))
    · simpa only [Metric.mem_closedBall, dist_zero_right] using hb (hx n)
    · intro ε hε
      obtain ⟨hbdd, hsup⟩ := hE.2.2.2.2.2.1
      have hev := hbdd.and (hsup.eventually_lt_const hε)
      obtain ⟨d, hd, hds⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
      refine ⟨d, hd, fun n s hs hsd => ?_⟩
      have hmem : Field.meanNormError μ (x n) s ∈
          (fun z => Field.meanNormError μ z s) '' E := ⟨x n, hx n, rfl⟩
      obtain ⟨hbounded, hlt⟩ := hds ⟨hs, hsd⟩
      have hnonneg : 0 ≤ Field.meanNormError μ (x n) s :=
        div_nonneg (integral_nonneg fun z => norm_nonneg _) (by positivity)
      rw [abs_of_nonneg hnonneg]
      exact (le_csSup hbounded hmem).trans_lt hlt
  have hnoCommon := block hreg hΓ hr hE hα hν m w x hw hx hLeb huniform
    hQ hw₀ hterminal ⟨α, hαpos, hlags⟩
  have hQsmall (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in l, W n (Q n) < ε := by
    have h : ∀ᶠ n in U.1, ¬ ε ≤ W n (Q n) := by
      apply Ultrafilter.eventually_not.mpr
      intro hbound
      refine hnoCommon ⟨ε, hε, fun i _ hi => ?_⟩
      let F := U.1.map (fun n => (W n (i n) : EReal))
      have ht : Tendsto (fun n => (W n (i n) : EReal)) l (𝓝 F.lim) := F.le_nhds_lim
      refine ⟨F.lim, ge_of_tendsto ht ?_, ht⟩
      filter_upwards [hbound, hi] with n hn hni
      exact EReal.coe_le_coe_iff.mpr
        (hn.trans (relative_width_antitone c Γ (x n) (Q n) m hni.2))
    exact h.mono fun _ hn => lt_of_not_ge hn
  have hQlim : Tendsto (fun n => W n (Q n)) l (𝓝 0) :=
    tendsto_order.2 ⟨fun _ ha => Eventually.of_forall fun n =>
      ha.trans_le (relativeWidth_nonneg c Γ (x n) (Q n) m (Q n)), hQsmall⟩
  have hwidthAtCutoff (δ : ℝ) (hδ : 0 < δ) : ∃ ε : ℝ, 0 < ε ∧
      ∀ᶠ n in l, ∀ j, 1 ≤ j → j ≤ Q n → ENNReal.ofReal (δ * r n) ≤ Exp.b c j →
        ε ≤ W n j := by
    obtain ⟨ε, hε, hwidth⟩ := hcutoff hreg hΓ hr hE hα hν w hw m α δ hαpos hδ
    have hnear : ∀ᶠ n in l,
        ‖CPuzzleDef.lagPoint c (x n) (Q n) 0 / (r n : ℂ) - w‖ < ε := by
      simpa only [dist_eq_norm] using hterminal.eventually (Metric.ball_mem_nhds w hε)
    refine ⟨ε, hε, ?_⟩
    filter_upwards [hwidth, hnear, hlags] with n hbound hclose hlag
    intro j hj hjQ ht
    have hpoint (k : ℕ) (hk : k ≤ j) :=
      lagPoint_truncate c (x n) hjQ hk
    have hadm' : CPuzzleDef.PuzzleAdmissible c Γ
        (CPuzzleDef.lagPoint c (x n) (Q n) j) j m := by
      intro k hk
      rw [hpoint k hk]
      exact hadm n k (hk.trans hjQ)
    have hbound' := hbound _ _ hj hadm'
      (by rwa [hpoint 0 (Nat.zero_le _)])
      (fun k hk hk' => by rw [hpoint k hk'.le]; exact hlag k hk (hk'.le.trans hjQ)) ht
    rw [relativeWidth_truncate (m := m) c Γ (x n) hjQ] at hbound'
    exact hbound'
  have hpositive (i : ℕ → ℕ) (hi : i ∈ I) :
      0 < L i ∧ Tendsto (fun n => (W n (i n) : EReal)) l (𝓝 (L i)) := by
    obtain ⟨δ, hδ, htime⟩ := hi.1
    obtain ⟨ε, hε, hwidth⟩ := hwidthAtCutoff δ hδ
    have hlower : ∀ᶠ n in l, (ε : EReal) ≤ (W n (i n) : EReal) := by
      filter_upwards [htime, hi.2, hwidth] with n ht hn hb
      exact EReal.coe_le_coe_iff.mpr (hb (i n) hn.1 hn.2 ht)
    let F := U.1.map (fun n => (W n (i n) : EReal))
    have hlim : Tendsto (fun n => (W n (i n) : EReal)) l (𝓝 (L i)) :=
      tendsto_nhds_limUnder ⟨F.lim, F.le_nhds_lim⟩
    exact ⟨(EReal.coe_pos.mpr hε).trans_le
      (le_of_tendsto_of_tendsto tendsto_const_nhds hlim hlower), hlim⟩
  refine ⟨hQlim, hpositive, ?_, ?_⟩
  · apply le_antisymm _ (le_iInf fun i : I => (hpositive i i.2).1.le)
    by_contra! hpos
    obtain ⟨γ, hγ, hγinf⟩ := EReal.exists_between_coe_real hpos
    exact hnoCommon ⟨γ, EReal.coe_pos.mp hγ, fun i hi hle =>
      ⟨L i, hγinf.le.trans (iInf_le (fun j : I => L j) ⟨i, hi, hle⟩),
        (hpositive i ⟨hi, hle⟩).2⟩⟩
  · intro i hi
    obtain ⟨δ, hδ, htime⟩ := hi
    obtain ⟨ε, hε, hwidth⟩ := hwidthAtCutoff δ hδ
    filter_upwards [htime, hwidth, hQ, hQsmall ε hε] with n ht hb hq hs
    by_contra! hqi
    have hbQ : Exp.b c (i n) ≤ Exp.b c (Q n) := by
      unfold Exp.b
      exact Finset.le_inf fun j hj =>
        Finset.inf_le (Finset.Icc_subset_Icc le_rfl hqi hj)
    exact hs.not_ge (hb (Q n) hq le_rfl (ht.trans hbQ))

theorem markedWidthInfimum_conditional
    (hcriterion : L191.commonInverseRadius_type)
    (hsupport : L231.entrySupport_subset_closedSingularSet_type)
    (hcutoff : LCutoffWidth.cutoffWidth_spec) :
    LInfimum.markedWidthInfimum_type := by
  refine markedWidthInfimum_of_obstruction hcutoff ?_
  intro c Γ E μ U r α ν hreg hΓ hr hE hα hν m w x hw hx hLeb huniform
    l Q y W hQ hw₀ hterm haway hbound
  have htest := hcriterion c μ Γ U r x Q m w hreg hΓ hr hLeb
    (Or.inr huniform) hQ hw₀ hterm haway
  exact (htest.1.mpr hbound) ((hsupport hreg hΓ hE hr hα hν).1 hw)

theorem markedWidthInfimum : LInfimum.markedWidthInfimum_type := by
  refine markedWidthInfimum_of_obstruction cutoffWidth ?_
  intro c Γ E μ U r α ν hreg hΓ hr hE hα hν m w x hw hx hLeb huniform
    l Q y W hQ hw₀ hterm haway hbound
  have hsource := uniform_source hLeb (Or.inr huniform)
    ⟨0, fun h => hE.2.2.2.1 (h ▸ subset_closure (hx 0))⟩
  obtain ⟨D, s, hs, hD, _, hlim, _, hsep, _⟩ :=
    width_return c μ Γ U r x Q m w hreg hΓ hr hsource hQ hw₀ hterm haway hbound
  have hwD : w ∈ LReturns.identityConvergenceSet c U r D :=
    mem_sUnion.mpr ⟨Metric.ball w s, ⟨w, s, hs, rfl, hlim⟩, Metric.mem_ball_self hs⟩
  obtain ⟨d, _, _, hwd, _, _, _, _, _, _, _, _, _, hdata⟩ :=
    returnDomain_component hreg hΓ hr hw₀ (hD.mono fun _ hn => hn.1) hwD hsep
  exact marked_entry_excludes_component exclusion_of_rotations
    limiting_automorphisms_parabolic fixed_disk_vanishing_area hΓ hE hr hα hν
    hw hx hterm hdata (mem_connectedComponentIn hwd)

end YeChenExp

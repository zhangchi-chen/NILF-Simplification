import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LSourceSet
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.L192
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.M121
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CDiff
import Mathlib.MeasureTheory.Function.Egorov
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.L192
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.M121
noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology
open Specs.YeChenExp

namespace YeChenExp

open private record_gap_upper priorOrbitMin_attained priorOrbitMin_le from
  MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.L192

private theorem priorOrbitMin_eq_inf (c x : ℂ) {k : ℕ} (hk : 0 < k) :
    L192.priorOrbitMin c x k =
      (Finset.range k).inf' ⟨0, Finset.mem_range.mpr hk⟩
        (fun j => ‖(Exp.f c)^[j] x‖) := by
  obtain ⟨i, hi, hv⟩ := priorOrbitMin_attained c x hk
  apply le_antisymm
  · exact Finset.le_inf' _ _ fun j hj => priorOrbitMin_le c x (Finset.mem_range.mp hj)
  · exact (Finset.inf'_le _ (Finset.mem_range.mpr hi)).trans hv.le

private theorem entry_gap_measurable (c : ℂ) (k : ℕ) :
    Measurable (fun x => LEntries.entryRecordGap c x k) := by
  have hc (j : ℕ) : Continuous (fun x => ‖(Exp.f c)^[j] x‖) :=
    ((continuous_const.mul Complex.continuous_exp : Continuous (Exp.f c)).iterate j).norm
  by_cases hk : 0 < k
  · have hmin := Continuous.finset_inf'_apply ⟨0, Finset.mem_range.mpr hk⟩
      (fun j _ => hc j)
    simpa only [LEntries.entryRecordGap, dite_eq_left hk, Function.comp_apply, Pi.div_apply] using
      measurable_const.max (Real.measurable_log.comp (hmin.measurable.div (hc k).measurable))
  · simp only [LEntries.entryRecordGap, dite_eq_right hk]
    exact measurable_const

private theorem entry_gap_nonneg (c x : ℂ) (k : ℕ) :
    0 ≤ LEntries.entryRecordGap c x k := by
  unfold LEntries.entryRecordGap
  split
  · exact le_max_left _ _
  · exact le_rfl

private theorem entry_gap_limit {c x : ℂ} (hc : c ≠ 0)
    (h : ∀ b : ℝ, 0 < b → ∀ᶠ k in (atTop ⊓ 𝓟 (L192.orbitStrictRecords c x)),
      Real.log (L192.priorOrbitMin c x k / ‖(Exp.f c)^[k] x‖) < b) :
    Tendsto (LEntries.entryRecordGap c x) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  refine ⟨fun a ha => Eventually.of_forall fun k => ha.trans_le (entry_gap_nonneg c x k), ?_⟩
  intro b hb
  filter_upwards [eventually_gt_atTop 0, eventually_inf_principal.mp (h b hb)] with k hk hrec
  rw [LEntries.entryRecordGap, dite_eq_left hk, ← priorOrbitMin_eq_inf c x hk, max_lt_iff]
  refine ⟨hb, ?_⟩
  by_contra! hbad
  refine (hrec ?_).not_ge hbad
  refine ⟨hk, fun j hj => ?_⟩
  by_contra! hle
  obtain ⟨i, _, hi⟩ := priorOrbitMin_attained c x hk
  have hm : 0 ≤ L192.priorOrbitMin c x k := (norm_nonneg _).trans hi.le
  have hr := norm_pos_iff.mpr (iterate_ne_zero hc hk x)
  exact (hb.trans_le hbad).not_ge (Real.log_nonpos (div_nonneg hm hr.le)
    ((div_le_one hr).mpr ((priorOrbitMin_le c x hj).trans hle)))

private theorem uniform_sup_limit {ι : Type*} {l : Filter ι} {E : Set ℂ}
    {g : ι → ℂ → ℝ} (hE : E.Nonempty) (hn : ∀ i x, 0 ≤ g i x)
    (hsmall : ∀ a > 0, ∀ᶠ i in l, ∀ x ∈ E, g i x ≤ a) :
    (∀ᶠ i in l, BddAbove (g i '' E)) ∧
      Tendsto (fun i => sSup (g i '' E)) l (𝓝 0) := by
  have hb : ∀ᶠ i in l, BddAbove (g i '' E) :=
    (hsmall 1 zero_lt_one).mono fun i hi =>
      ⟨1, fun _ ⟨x, hx, hxy⟩ => hxy ▸ hi x hx⟩
  refine ⟨hb, Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  filter_upwards [hb, hsmall (ε / 2) (by positivity)] with i hi hsmall'
  obtain ⟨x, hx⟩ := hE
  have hxImage := mem_image_of_mem (g i) hx
  have hpos := (hn i x).trans (le_csSup hi hxImage)
  have hsup : sSup (g i '' E) ≤ ε / 2 :=
    csSup_le ⟨_, hxImage⟩ fun _ ⟨y, hy, hyy⟩ => hyy ▸ hsmall' y hy
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hpos]
  linarith

private theorem source_pool :
    (L192.successiveMinimaLogRatio_type ∨ L191.commonInverseRadius_type) →
    M121.accumulation_at_zero_type →
    ∀ (c : ℂ) (μ : ℂ → ℂ) (Γ : Set ℂ),
      MRegime.MRegime c μ → CPuzzleDef.PuzzleBoundary c Γ →
      ∃ B : Set ℂ, MeasurableSet B ∧ 0 < Base.planeArea B ∧
        ∀ E ⊆ B, MeasurableSet E → 0 < Base.planeArea E →
          LEntries.FirstEntrySource c Γ μ E := by
  intro hratio haccumulation c μ Γ hreg hΓ
  obtain ⟨hc, hJulia, _, hfield⟩ := hreg.1
  obtain ⟨hμ, S, _, hS, hSpos, hind⟩ := hfield.1
  have hbound : ∀ᵐ x ∂Base.planeArea, ‖μ x‖ ≤ 1 := by
    filter_upwards [hind] with x hx
    change ‖μ x‖ = _ at hx
    rw [hx]
    by_cases hm : x ∈ S <;> simp [hm]
  have hunit : ∀ᵐ x ∂Base.planeArea, x ∈ S → ‖μ x‖ = 1 := by
    filter_upwards [hind] with x hx hxS
    simpa [hxS] using hx
  have hnz : ∀ᵐ x ∂Base.planeArea, x ≠ (0 : ℂ) := by
    rw [ae_iff]
    simp
  obtain ⟨hacc, hav⟩ := haccumulation c μ hreg.1
  obtain ⟨K, _, hK, _, hKpos, hgood⟩ := exists_positive_compact_subset S
    (fun x => ‖μ x‖ = 1 ∧ x ≠ 0 ∧ (∀ j : ℕ, (Exp.f c)^[j] x ∉ Γ) ∧
      MapClusterPt (0 : ℂ) atTop (fun j : ℕ => (Exp.f c)^[j] x)) hS hSpos (by
    apply (ae_restrict_iff'₀ hS).2
    filter_upwards [hunit, hnz, hacc, hav Γ hΓ.2.2.1 hΓ.2.2.2.1 hΓ.2.2.2.2.1] with x hu h0 ha hv hx
    exact ⟨hu hx, h0, hv (hu hx), ha (hu hx)⟩)
  -- The bounded representative agrees with the original coefficient at every mark of K.
  let ν : ℂ → ℂ := fun x => if ‖μ x‖ ≤ 1 then μ x else 0
  have heq : μ =ᵐ[Base.planeArea] ν := hbound.mono fun x hx => (ite_eq_left hx).symm
  have hνbound (x : ℂ) : ‖ν x‖ ≤ 1 := by dsimp [ν]; split <;> simp_all
  have heqK (x : ℂ) (hx : x ∈ K) : μ x = ν x := by
    simp [ν, (hgood x hx).1]
  obtain ⟨D, hDK, hDpos, _, hD, _, hDbdd, hDlim⟩ :=
    exists_compact_uniform_differentiation ν K (hμ.congr heq) hνbound
      hK.measurableSet.nullMeasurableSet hKpos
      (fun x hx => (heqK x hx) ▸ (hgood x hx).1)
  have hmean {x : ℂ} (hx : x ∈ D) (r : ℝ) :
      Field.meanNormError μ x r = Field.meanNormError ν x r := by
    unfold Field.meanNormError
    congr 1
    apply setIntegral_congr_ae measurableSet_ball
    filter_upwards [heq] with y hy _
    rw [hy, heqK x (hDK hx)]
  have hnonneg (x : ℂ) (r : ℝ) : 0 ≤ Field.meanNormError μ x r :=
    div_nonneg (integral_nonneg fun _ => norm_nonneg _) (by positivity)
  have hsmall (a : ℝ) (ha : 0 < a) : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ∀ x ∈ D, Field.meanNormError μ x r ≤ a := by
    filter_upwards [hDbdd, Metric.tendsto_nhds.mp hDlim a ha] with r hb hr x hx
    have hle := le_csSup hb (mem_image_of_mem (fun x => Field.meanNormError ν x r) hx)
    rw [← hmean hx] at hle
    exact hle.trans (le_trans (le_abs_self _) (by simpa [Real.dist_eq] using hr.le))
  have hloc : LocallyIntegrable μ Base.planeArea :=
    (locallyIntegrable_const (1 : ℂ)).mono hμ.aestronglyMeasurable
      (hbound.mono fun x hx => by simpa using hx)
  have hleb (x : ℂ) (hx : x ∈ D) : Field.IsLebesguePoint μ x := by
    refine ⟨⟨1, zero_lt_one, ?_⟩, Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
    · exact (hloc.integrableOn_isCompact (isCompact_closedBall x 1)).mono_set
        Metric.ball_subset_closedBall
    · filter_upwards [hsmall (ε / 2) (by positivity)] with r hr
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnonneg x r)]
      exact (hr x hx).trans_lt (by linarith)
  have hpw (x : ℂ) (hx : x ∈ D) :
      Tendsto (LEntries.entryRecordGap c x) atTop (𝓝 0) := by
    obtain ⟨hu, h0, hva, ha⟩ := hgood x (hDK hx)
    apply entry_gap_limit hc
    rcases hratio with ratio | radius
    · have h := ratio c μ Γ x hreg hΓ (by simp [hJulia]) h0 (hleb x hx)
        (fun he => by simp [he] at hu) hva ha
      exact fun _ hb => h.eventually_lt_const hb
    exact record_gap_upper radius hreg hΓ (hleb x hx) hu hva ha
  -- D has finite area. Remove an Egorov exceptional set of strictly smaller area.
  obtain ⟨δ, hδ, hδD⟩ := exists_between hDpos
  obtain ⟨T, hTD, hT, hTδ, hU⟩ := tendstoUniformlyOn_of_ae_tendsto
    (μ := Base.planeArea) (fun k => (entry_gap_measurable c k).stronglyMeasurable)
    stronglyMeasurable_const hD.measurableSet hD.measure_lt_top.ne
    (Eventually.of_forall hpw) hδ
  have hdiffpos : 0 < Base.planeArea (D \ T) := by
    rw [measure_sdiff hTD hT.nullMeasurableSet ((hTδ.trans_lt hδD).trans_le le_top).ne]
    exact tsub_pos_of_lt (hTδ.trans_lt hδD)
  refine ⟨D \ T, hD.measurableSet.diff hT, hdiffpos, ?_⟩
  intro E hEsub hE hEpos
  have hED : E ⊆ D := fun x hx => (hEsub hx).1
  have hEne : E.Nonempty := by
    by_contra! hempty
    simp [hempty] at hEpos
  refine ⟨hD.isBounded.subset hED, hE, hEpos, ?_, ?_, ?_, ?_⟩
  · intro hz
    have hzero : (0 : ℂ) ∈ D := closure_minimal hED hD.isClosed hz
    exact (hgood 0 (hDK hzero)).2.1 rfl
  · intro x hx
    obtain ⟨hu, _, hva, ha⟩ := hgood x (hDK (hED hx))
    refine ⟨hu, hleb x (hED hx), hva, fun ε hε N => ?_⟩
    have hf := ha.frequently (Metric.ball_mem_nhds (0 : ℂ) hε)
    simpa [Metric.mem_ball, dist_zero_right] using frequently_atTop.mp hf N
  · exact uniform_sup_limit hEne (fun r x => hnonneg x r)
      (fun a ha => (hsmall a ha).mono fun r hr x hx => hr x (hED hx))
  · apply uniform_sup_limit hEne (fun k x => entry_gap_nonneg c x k)
    intro a ha
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hU a ha] with k hk x hx
    have hdist := (hk x (hEsub hx)).le
    rwa [dist_comm, Real.dist_eq, sub_zero, abs_of_nonneg (entry_gap_nonneg c x k)] at hdist

/-- The compact first-entry source from the successive minima and accumulation theorems. -/
theorem exists_compact_first_entry_source_conditional :
    L192.successiveMinimaLogRatio_type →
    M121.accumulation_at_zero_type →
    Specs.YeChenExp.LSourceSet.exists_compact_first_entry_source_type := by
  intro ratio acc c μ Γ regime boundary
  obtain ⟨B, hB, hpos, good⟩ := source_pool (.inl ratio) acc c μ Γ regime boundary
  obtain ⟨E, hsub, hE, hEpos⟩ := hB.exists_lt_isCompact hpos
  exact ⟨E, hE, good E hsub hE.measurableSet hEpos⟩

end YeChenExp

theorem _root_.«YeChenExp».«exists_compact_first_entry_source» : _root_.«Specs».«YeChenExp».«LSourceSet».«exists_compact_first_entry_source_type» :=
  @_root_.«YeChenExp».«exists_compact_first_entry_source_conditional» (@_root_.«YeChenExp».«successiveMinimaLogRatio») (@_root_.«YeChenExp».«accumulation_at_zero»)

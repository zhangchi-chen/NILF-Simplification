import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LEntrySupport
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LEntryBounds
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MeasureLimit
import Mathlib.Analysis.SpecificLimits.Basic

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace YeChenExp

private theorem entryDistribution_apply {c : ℂ} {r : ℕ → ℝ} {α : ℝ} {E O : Set ℂ}
    (n : ℕ) (hO : MeasurableSet O) :
    entryDistribution c r α E n O =
      planeArea {x ∈ E | rescaledFirstEntry c r α n x ∈ O} / planeArea E := by
  have hm := (measurableFirstEntry c r α n).2
  change Measure.map (rescaledFirstEntry c r α n)
    ((planeArea E)⁻¹ • planeArea.restrict E) O = _
  rw [Measure.map_apply hm hO, Measure.smul_apply, Measure.restrict_apply (hm hO)]
  simp only [smul_eq_mul, div_eq_mul_inv, mul_comm]
  congr 2
  exact inter_comm _ _

theorem entryDistributionLimitExists : Specs.YeChenExp.LEntrySupport.entryDistributionLimitExists_spec := by
  classical
  intro c Γ E μ U r α hE hr hα
  have hα₀ : 0 ≤ α := zero_le_one.trans hα.1.1.le
  let D := Metric.closedBall (0 : ℂ) α
  let : CompactSpace D := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let p : Measure ℂ := (planeArea E)⁻¹ • planeArea.restrict E
  have : IsProbabilityMeasure p := by
    constructor
    change ((planeArea E)⁻¹ • planeArea.restrict E) univ = 1
    rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hE.2.2.1.ne' (hE.1.measure_lt_top (μ := planeArea)).ne
  let g (n : ℕ) := E.piecewise (rescaledFirstEntry c r α n) (fun _ => 0)
  have hg (n : ℕ) : Measurable (g n) :=
    (measurableFirstEntry c r α n).2.piecewise hE.2.1 measurable_const
  have hgD (n : ℕ) (x : ℂ) : g n x ∈ D := by
    by_cases hx : x ∈ E
    · have hhit := (firstEntryTime hE hr hα n x hx).2.1
      rw [Metric.mem_closedBall, dist_zero_right]
      change ‖E.piecewise (rescaledFirstEntry c r α n) (fun _ => 0) x‖ ≤ α
      rw [piecewise_eq_of_mem E _ _ hx]
      change ‖(f c)^[orbitFirstEntryTime c r α n x] x / (r n : ℂ)‖ ≤ α
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hr.1 n),
        div_le_iff₀ (hr.1 n)]
      exact hhit
    · change E.piecewise (rescaledFirstEntry c r α n) (fun _ => 0) x ∈ D
      rw [piecewise_eq_of_notMem E _ _ hx]
      exact Metric.mem_closedBall_self hα₀
  let b (n : ℕ) (x : ℂ) : D := ⟨g n x, hgD n x⟩
  let ps (n : ℕ) : ProbabilityMeasure D := ProbabilityMeasure.map (⟨p, inferInstance⟩ : ProbabilityMeasure ℂ) (b n)
  let i : D → ℂ := Subtype.val
  have hi : Continuous i := continuous_subtype_val
  have hmap (n : ℕ) : ((ps n).map i : Measure ℂ) = entryDistribution c r α E n := by
    change (p.map (b n)).map i = p.map (rescaledFirstEntry c r α n)
    rw [Measure.map_map hi.measurable ((hg n).subtype_mk)]
    apply Measure.map_congr
    have hae : ∀ᵐ x ∂planeArea.restrict E, x ∈ E := ae_restrict_mem hE.2.1
    have haep : ∀ᵐ x ∂p, x ∈ E :=
      Measure.smul_absolutelyContinuous.ae_le hae
    filter_upwards [haep] with x hx
    change g n x = rescaledFirstEntry c r α n x
    exact piecewise_eq_of_mem E _ _ hx
  obtain ⟨νD, hνD, _⟩ := weak_ultralimit_existsUnique U.1 ps
  let ν := νD.map i
  have hweak : Tendsto (fun n => (ps n).map i) (freeFilter U) (𝓝 ν) :=
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous ps νD hνD hi
  refine ⟨ν, ⟨_, hmap, hweak⟩, ?_⟩
  intro ν' hν'
  obtain ⟨qs, hqs, hlim⟩ := hν'
  have heq : qs = fun n => (ps n).map i := by
    funext n
    exact Subtype.ext ((hqs n).trans (hmap n).symm)
  rw [heq] at hlim
  let : NeBot (freeFilter U) := inferInstanceAs (NeBot U.1.toFilter)
  exact tendsto_nhds_unique hlim hweak

theorem entryOpenProportion : Specs.YeChenExp.LEntrySupport.entryOpenProportion_spec := by
  intro c E U r α ν _hE hν O hO
  obtain ⟨νs, hνs, hlim⟩ := hν
  have h := weak_limit_open_le_liminf hlim O hO
  simpa only [hνs, entryDistribution_apply _ hO.measurableSet] using h

theorem entrySupportCircle : Specs.YeChenExp.LEntrySupport.entrySupportCircle_spec := by
  intro c Γ E μ U r α ν hc hE hr hα hν
  let : NeBot (freeFilter U) := inferInstanceAs (NeBot U.1.toFilter)
  have hannulus (ε : ℝ) (hε : 0 < ε) :
      entrySupport ν ⊆ {z : ℂ | α * Real.exp (-ε) ≤ ‖z‖ ∧ ‖z‖ ≤ α} := by
    let F := {z : ℂ | α * Real.exp (-ε) ≤ ‖z‖ ∧ ‖z‖ ≤ α}
    have hF : IsClosed F :=
      (isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)
    obtain ⟨δ, hδ, hrecord⟩ := firstEntryRecordBounds hc hE hα ε hε
    have havoid : ∀ᶠ n in freeFilter U,
        {x ∈ E | rescaledFirstEntry c r α n x ∈ Fᶜ} = ∅ := by
      filter_upwards [hr.2.eventually (gt_mem_nhds hδ)] with n hn
      apply eq_empty_iff_forall_notMem.mpr
      rintro x ⟨hx, hout⟩
      exact hout (hrecord n (hr.1 n) hn x hx).2
    have hz : (ν : Measure ℂ) Fᶜ = 0 := by
      have hbound := entryOpenProportion hE.2.1 hν Fᶜ hF.isOpen_compl
      have heq : (fun n => planeArea {x ∈ E | rescaledFirstEntry c r α n x ∈ Fᶜ} /
          planeArea E) =ᶠ[freeFilter U] (fun _ => (0 : ℝ≥0∞)) :=
        havoid.mono fun n hn => by
          change planeArea {x ∈ E | rescaledFirstEntry c r α n x ∈ Fᶜ} / planeArea E = 0
          rw [hn, measure_empty, ENNReal.zero_div]
      rw [liminf_congr heq, liminf_const] at hbound
      exact nonpos_iff_eq_zero.mp hbound
    intro w hw
    by_contra hnot
    exact (mem_probability_support ν w).mp hw _ (hF.isOpen_compl.mem_nhds hnot) |>.ne' hz
  have hcircle : entrySupport ν ⊆ {z | ‖z‖ = α} := by
    intro w hw
    have hupper := (hannulus 1 zero_lt_one hw).2
    have ht : Tendsto (fun ε : ℝ => α * Real.exp (-ε)) (𝓝[>] 0) (𝓝 α) := by
      have hc₀ : Continuous (fun ε : ℝ => α * Real.exp (-ε)) :=
        continuous_const.mul (Real.continuous_exp.comp continuous_neg)
      have ht₀ := (hc₀.continuousAt (x := 0)).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa using ht₀
    have hI : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
    have hlower : α ≤ ‖w‖ := le_of_tendsto ht <|
      hI.mono fun ε hε => (hannulus ε hε hw).1
    exact hupper.antisymm hlower
  have hcompact : IsCompact (entrySupport ν) :=
    (isCompact_closedBall (0 : ℂ) α).of_isClosed_subset Measure.isClosed_support
      (fun w hw => by simpa [Metric.mem_closedBall, dist_zero_right] using (hcircle hw).le)
  exact ⟨Measure.nonempty_support (NeZero.ne _), hcompact,
    (prob_compl_eq_zero_iff Measure.isClosed_support.measurableSet).mp
      Measure.measure_compl_support, hcircle⟩

private theorem choose_small_errors {E : Set ℂ} {U : FreeUltrafilter}
    (d : ℕ → ℂ → ℝ) (P : ℕ → ℂ → Prop) (hn : ∀ n x, 0 ≤ d n x)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in freeFilter U, ∃ x ∈ E, d n x < ε ∧ P n x) :
    ∃ x : ℕ → ℂ, (∀ n, x n ∈ E) ∧ Tendsto (fun n => d n (x n)) (freeFilter U) (𝓝 0) ∧
      ∀ᶠ n in freeFilter U, P n (x n) := by
  classical
  let : NeBot (freeFilter U) := U.1.neBot
  obtain ⟨_, x₀, hx₀, _⟩ := (h 1 zero_lt_one).exists
  let A (n : ℕ) := d n '' {x ∈ E | P n x}
  let τ (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hτ (n : ℕ) : 0 < τ n := Nat.one_div_pos_of_nat
  have pick (n : ℕ) : ∃ x ∈ E, ∀ y ∈ E, P n y → P n x ∧ d n x < d n y + τ n := by
    by_cases ha : (A n).Nonempty
    · have hu : ∃ u ∈ A n, u < sInf (A n) + τ n := by
        by_contra! hf
        exact (lt_add_of_pos_right (sInf (A n)) (hτ n)).not_ge (le_csInf ha hf)
      obtain ⟨_, ⟨x, hx, rfl⟩, hlt⟩ := hu
      have hb : BddBelow (A n) := ⟨0, by rintro _ ⟨z, _, rfl⟩; exact hn n z⟩
      refine ⟨x, hx.1, fun y hy hp => ⟨hx.2, hlt.trans_le ?_⟩⟩
      exact add_le_add (csInf_le hb ⟨y, ⟨hy, hp⟩, rfl⟩) le_rfl
    exact ⟨x₀, hx₀, fun y hy hp => (ha ⟨_, y, ⟨hy, hp⟩, rfl⟩).elim⟩
  choose x hx hbest using pick
  have ht : Tendsto τ (freeFilter U) (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left U.2
  have hall (b : ℝ) (hb : 0 < b) : ∀ᶠ n in freeFilter U, P n (x n) ∧ d n (x n) < b := by
    filter_upwards [h (b / 2) (half_pos hb), ht.eventually_lt_const (half_pos hb)] with n hh hs
    obtain ⟨y, hy, hdy, hp⟩ := hh
    obtain ⟨hpx, hd⟩ := hbest n y hy hp
    exact ⟨hpx, hd.trans (by linarith)⟩
  exact ⟨x, hx, tendsto_order.mpr ⟨fun b hb => Eventually.of_forall fun n => hb.trans_le (hn n (x n)),
    fun b hb => (hall b hb).mono fun _ => And.right⟩, (hall 1 zero_lt_one).mono fun _ => And.left⟩

theorem entrySupportApproximation : Specs.YeChenExp.LEntrySupport.entrySupportApproximation_spec := by
  classical
  intro c E U r α ν hE hν w hw
  let : NeBot (freeFilter U) := inferInstanceAs (NeBot U.1.toFilter)
  have hpositive (O : Set ℂ) (hO : IsOpen O) (hwO : w ∈ O) :
      0 < (ν : Measure ℂ) O ∧ (ν : Measure ℂ) O ≤ (freeFilter U).liminf
        (fun n => planeArea {x ∈ E | rescaledFirstEntry c r α n x ∈ O} / planeArea E) :=
    ⟨(mem_probability_support ν w).mp hw _ (hO.mem_nhds hwO), entryOpenProportion hE hν O hO⟩
  refine ⟨hpositive, ?_⟩
  let a := rescaledFirstEntry c r α
  have hits (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in freeFilter U, ∃ x ∈ E, dist (a n x) w < ε ∧ True := by
    obtain ⟨hp, hb⟩ := hpositive _ Metric.isOpen_ball (Metric.mem_ball_self hε)
    filter_upwards [eventually_lt_of_lt_liminf (hp.trans_le hb)] with n hn
    change 0 < planeArea {x ∈ E | a n x ∈ Metric.ball w ε} / planeArea E at hn
    have hne : {x ∈ E | a n x ∈ Metric.ball w ε}.Nonempty := by
      by_contra! he
      rw [he] at hn
      simp at hn
    obtain ⟨x, hx, hwx⟩ := hne
    exact ⟨x, hx, Metric.mem_ball.mp hwx, trivial⟩
  obtain ⟨x, hx, ht, _⟩ := choose_small_errors (fun n z => dist (a n z) w)
    (fun _ _ => True) (fun _ _ => dist_nonneg) hits
  exact ⟨x, hx, tendsto_iff_dist_tendsto_zero.mpr ht⟩

end YeChenExp

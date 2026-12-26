import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CLift
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LCompetition
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LEntrySupport
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LExtraTime
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LSourceSet
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LChooseRadius
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.SingularRecurrence
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.TwoBands
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Ultra
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LContradiction
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Analysis.SpecificLimits.Basic

noncomputable section
open Filter Function MeasureTheory Set
open scoped ENNReal Topology Function

namespace YeChenExp.FixedFinish

open Specs.YeChenExp
open Specs.YeChenExp.Base (planeArea unitDisk UnivalentOn)
open Specs.YeChenExp.CLiftDef (CLiftChart CLiftData endpoint)
open Specs.YeChenExp.LCompetition
open Specs.YeChenExp.Limits (FreeUltrafilter freeFilter)
open Specs.YeChenExp.LEntries
open Specs.YeChenExp.Scales (IsScale effectiveTimes)

abbrev N : ℝ := 1.01
abbrev R := Metric.ball (1 : ℂ) (3 / 4)
abbrev weight (J : ℂ → ℂ) : ℝ := N * ‖deriv J (N : ℂ) / deriv J 1‖ ^ 2
abbrev Chart (f : ℂ → ℂ) (D : Set ℂ) (φ : ℂ → ℂ) (x : ℂ) (k : ℕ) :=
  CLiftChart N ((f^[k]) ⁻¹' D) (φ ∘ f^[k]) x

def Safe (f : ℂ → ℂ) (r A d : ℝ) (x : ℂ) (L : ℕ) : Prop :=
  ∀ m ≤ L, A - d ≤ ‖(f^[m]) x‖ / r

def Small (f : ℂ → ℂ) (D : Set ℂ) (φ : ℂ → ℂ) (x : ℂ) (k T : ℕ) (τ : ℝ) : Prop :=
  ∃ u : Chart f D φ x k, u.domain = R ∧ UnivalentOn R (f^[k + T] ∘ u.J) ∧
    ‖u.J (N : ℂ) - x‖ < τ ∧ 1.002 < weight u.J

def Back (f : ℂ → ℂ) (E D : Set ℂ) (A r s : ℝ) (T : ℕ) : Prop :=
  ∀ (J : ℂ → ℂ) (L : ℕ), J 1 ∈ E → UnivalentOn R J → UnivalentOn R (f^[L] ∘ J) →
    Safe f r A (s ^ 2) (J 1) L → ∀ l : ℕ, l + T ≤ L →
    (f^[l]) (J (N : ℂ)) ∈ D → (f^[l]) (J 1) ∈ D

def Good (f : ℂ → ℂ) (E D : Set ℂ) (φ : ℂ → ℂ) (A r τ s : ℝ) (T : ℕ) : Prop :=
  (∃ ψ, D12Complex.BiholomorphicPair D unitDisk φ ψ) ∧
  (∀ x ∈ E, ∀ k : ℕ, (f^[k]) x ∈ D → (∀ j < k, (f^[j]) x ∉ D) →
    Safe f r A (s ^ 2) x (k + T) → Small f D φ x k T τ) ∧ Back f E D A r s T

private theorem area_of_gain {L : Type} [Countable L] (d : CLiftData N L)
    {G : Set ℂ} (hG : IsOpen G) (hs : range (endpoint d) ⊆ G)
    (hl : ∀ x y : d.A, endpoint d x = endpoint d y → d.label x = d.label y)
    (hw : ∀ x : d.A, 1.002 < weight (d.chart x).J) :
    ENNReal.ofReal 1.002 * planeArea d.A ≤ planeArea G := by
  classical
  let w := fun x : ℂ => if hx : x ∈ d.A then
    ENNReal.ofReal (‖deriv (d.chart ⟨x,hx⟩).J (N : ℂ) /
      deriv (d.chart ⟨x,hx⟩).J 1‖ ^ 2) else 0
  have hb := (YeChenExp.CLiftData.lift_area d G hl hs
    hG.measurableSet.nullMeasurableSet).2.2.2.2
  calc
    _ = ∫⁻ _ in d.A, ENNReal.ofReal 1.002 ∂planeArea := by
      rw [lintegral_const, Measure.restrict_apply_univ]
    _ ≤ ∫⁻ x in d.A, ENNReal.ofReal N * w x ∂planeArea := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem₀ d.measurable_A] with x hx
      rw [show w x = _ from dite_eq_left hx, ← ENNReal.ofReal_mul (by norm_num [N] : 0 ≤ N)]
      exact ENNReal.ofReal_le_ofReal (hw ⟨x,hx⟩).le
    _ ≤ planeArea G := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact hb

private theorem measurable_entry_fiber {M : ℕ} {S : Set ℂ} {f : ℂ → ℂ}
    {D : Fin M → Set ℂ} {T : Fin M → ℕ} (hS : MeasurableSet S)
    (hf : Continuous f) (hD : ∀ i, IsOpen (D i)) (a : ℕ × Fin M) :
    MeasurableSet {x ∈ S | selectCompetitionEntry f D T x = some a} := by
  classical
  let hit (b : ℕ × Fin M) := (f^[b.1]) ⁻¹' (D b.2)
  have hm (b : ℕ × Fin M) : MeasurableSet (hit b) :=
    ((hD b.2).preimage (hf.iterate b.1)).measurableSet
  -- Only strictly earlier labels can exclude a point from this fiber.
  let earlier := {b : ℕ × Fin M // competitionEntryKey T b < competitionEntryKey T a}
  convert (hS.inter (hm a)).diff (MeasurableSet.iUnion (fun b : earlier => hm b.val)) using 1
  ext x
  change (x ∈ S ∧ selectCompetitionEntry f D T x = some a) ↔ _
  rw [YeChenExp.selectCompetitionEntry_eq_some, Set.mem_sdiff]
  constructor
  · rintro ⟨hx, ha, hmin⟩
    refine ⟨⟨hx, ha⟩, fun h => ?_⟩
    obtain ⟨b, hb⟩ := Set.mem_iUnion.mp h
    exact b.property.not_ge (hmin b.val hb)
  · rintro ⟨⟨hx, ha⟩, hno⟩
    exact ⟨hx, ha, fun b hb => le_of_not_gt fun hlt => hno (Set.mem_iUnion.mpr ⟨⟨b, hlt⟩, hb⟩)⟩

private theorem end_le {M : ℕ} {T : Fin M → ℕ} {a b : ℕ × Fin M}
    (h : competitionEntryKey T a ≤ competitionEntryKey T b) :
    a.1 + T a.2 ≤ b.1 + T b.2 := by
  rcases Prod.Lex.le_iff.mp h with h | h
  · exact h.le
  · exact h.1.le

private theorem choose_chart {M : ℕ} {D : Fin M → Set ℂ} {φ : Fin M → ℂ → ℂ}
    {T : Fin M → ℕ} {s : Fin M → ℝ} {A r τ d : ℝ} {E : Set ℂ} {f : ℂ → ℂ}
    (good : ∀ i, Good f E (D i) (φ i) A r τ (s i) (T i))
    (hd : ∀ i, d ≤ (s i)^2)
    {x : ℂ} (hx : x ∈ E) (hstart : ∃ k i, (f^[k]) x ∈ D i ∧ Safe f r A d x (k + T i))
    {a : ℕ × Fin M} (ha : selectCompetitionEntry f D T x = some a) :
    ∃ u : Chart f (D a.2) (φ a.2) x a.1, ‖u.J (N : ℂ) - x‖ < τ ∧
      1.002 < weight u.J ∧ selectCompetitionEntry f D T (u.J (N : ℂ)) = some a := by
  have he := YeChenExp.selectCompetitionEntry_eq_some.mp ha
  obtain ⟨k, i, hi, hb⟩ := hstart
  have hle : a.1 + T a.2 ≤ k + T i := end_le (he.2 (k,i) hi)
  have hh (j : Fin M) : Safe f r A (s j ^ 2) x (a.1 + T a.2) := by
    intro m hm
    exact (sub_le_sub_left (hd j) A).trans (hb m (hm.trans hle))
  have hfirst (j : ℕ) (hj : j < a.1) : (f^[j]) x ∉ D a.2 := by
    intro hj'
    have hl : a.1 + T a.2 ≤ j + T a.2 := end_le (he.2 (j,a.2) hj')
    omega
  obtain ⟨u, hu, hT, hdisp, hw⟩ :=
    (good a.2).2.1 x hx a.1 he.1 hfirst (hh a.2)
  have hJ := u.univalent
  rw [hu] at hJ
  refine ⟨u, hdisp, hw, YeChenExp.selectCompetitionEntry_eq_some.mpr ⟨?_, ?_⟩⟩
  · exact u.mapsTo (u.segment_subset ⟨N, right_mem_Icc.mpr (by norm_num [N]), rfl⟩)
  · intro b hhit
    apply le_of_not_gt
    intro hlt
    have hprev := (good b.2).2.2 u.J (a.1 + T a.2) (by rwa [u.at_one])
      hJ hT (by rw [u.at_one]; exact hh b.2) b.1 (end_le hlt.le) hhit
    rw [u.at_one] at hprev
    exact hlt.not_ge (he.2 b hprev)

theorem finite_area {M : ℕ} {D : Fin M → Set ℂ} {φ : Fin M → ℂ → ℂ}
    {T : Fin M → ℕ} {s : Fin M → ℝ} {A r τ d : ℝ} {E S G : Set ℂ}
    {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (good : ∀ i, Good f E (D i) (φ i) A r τ (s i) (T i))
    (hd : ∀ i, d ≤ (s i)^2) (hS : MeasurableSet S) (hSE : S ⊆ E)
    (hstart : ∀ x ∈ S, ∃ k i, (f^[k]) x ∈ D i ∧ Safe f r A d x (k + T i))
    (hG : IsOpen G) (hnear : ∀ x ∈ E, ∀ y : ℂ, ‖y - x‖ < τ → y ∈ G) :
    ENNReal.ofReal 1.002 * planeArea S ≤ planeArea G := by
  classical
  let L := ℕ × Fin M
  let label := selectCompetitionEntry f D T
  have hlabels (x : S) : ∃ a : L, label x = some a := by
    cases h : label x with
    | none =>
      obtain ⟨k, i, hi, _⟩ := hstart x x.property
      exact (YeChenExp.selectCompetitionEntry_eq_none.mp h ⟨k, i, hi⟩).elim
    | some a => exact ⟨a, rfl⟩
  choose a ha using hlabels
  choose u hu using fun x : S =>
    choose_chart good hd (hSE x.property) (hstart x x.property) (ha x)
  choose ψ hpair using fun i => (good i).1
  let data : CLiftData N L :=
    { one_lt := by norm_num [N]
      A := S
      measurable_A := hS.nullMeasurableSet
      label := a
      measurable_fiber := fun b => by
        have hm := measurable_entry_fiber (T := T) (D := D)
          hS hf.continuous (fun i => (hpair i).1.1) b
        apply MeasurableSet.nullMeasurableSet
        convert hm using 1
        ext x
        change (∃ hx : x ∈ S, a ⟨x,hx⟩ = b) ↔ x ∈ S ∧ label x = some b
        constructor
        · rintro ⟨hx, hl⟩
          exact ⟨hx, (ha ⟨x,hx⟩).trans (congrArg some hl)⟩
        · rintro ⟨hx, hl⟩
          exact ⟨hx, Option.some.inj ((ha ⟨x,hx⟩).symm.trans hl)⟩
      U := fun b => (f^[b.1]) ⁻¹' D b.2
      G := fun b => φ b.2 ∘ (f^[b.1])
      holomorphic := fun b => ⟨(hpair b.2).1.1.preimage (hf.iterate b.1).continuous,
        fun x hx => ((hpair b.2).1.2 _ hx).comp x (hf.iterate b.1 x)⟩
      into_disk := fun b x hx => (hpair b.2).2.2.1 hx
      input_mem := fun x => (YeChenExp.selectCompetitionEntry_eq_some.mp (ha x)).1
      chart := u }
  have hrec (x : S) : label (endpoint data x) = some (a x) := (hu x).2.2
  refine area_of_gain data hG ?_ ?_ (fun x => (hu x).2.1)
  · rintro _ ⟨x, rfl⟩
    exact hnear x (hSE x.property) _ (hu x).1
  · intro x y he
    exact Option.some.inj ((hrec x).symm.trans ((congrArg label he).trans (hrec y)))

def Centers (c : ℂ) (U : FreeUltrafilter) (r : ℕ → ℝ) (A : ℝ)
    (E W : Set ℂ) (τ : ℝ) : Prop :=
  ∀ w ∈ W, ∃ (s : ℝ) (T : ℕ → ℕ), 0 < s ∧ T ∈ effectiveTimes c U r ∧
    ∀ᶠ n in freeFilter U, ∃ (D : Set ℂ) (φ : ℂ → ℂ),
      (∀ z ∈ Metric.ball w (s / 2), (r n : ℂ) * z ∈ D) ∧
      Good (Exp.f c) E D φ A (r n) τ s (T n)

theorem contradiction_of_centers
    {c : ℂ} {Γ E : Set ℂ} {μ : ℂ → ℂ} {U : FreeUltrafilter}
    {r : ℕ → ℝ} {A : ℝ} {ν : ProbabilityMeasure ℂ}
    (reg : MRegime.MRegime c μ) (hb : CPuzzleDef.PuzzleBoundary c Γ)
    (hr : IsScale U r) (src : FirstEntrySource c Γ μ E) (hcpt : IsCompact E)
    (hrad : IsEntryRadius c U r A) (hlaw : IsEntryDistributionLimit c U r A E ν)
    (rows : ∀ τ > (0 : ℝ), Centers c U r A E (entrySupport ν) τ) : False := by
  classical
  let : (freeFilter U).NeBot := U.1.neBot
  have hfin : planeArea E ≠ ∞ := hcpt.measure_lt_top.ne
  have hmass := ENNReal.toReal_pos src.2.2.1.ne' hfin
  have hm : planeArea E <
      ENNReal.ofReal 1.002 * (ENNReal.ofReal 0.999 * planeArea E) := by
    by_contra! hn
    have ht := ENNReal.toReal_mono hfin hn
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1.002),
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 0.999)] at ht
    linarith
  obtain ⟨G, hEG, hG, hGsmall⟩ := E.exists_isOpen_lt_of_lt _ hm
  obtain ⟨τ, hτ, hnear⟩ := hcpt.exists_thickening_subset_open hG hEG
  have hclose : ∀ x ∈ E, ∀ y : ℂ, ‖y - x‖ < τ → y ∈ G := by
    intro x hx y hy
    exact hnear (Metric.mem_thickening_iff.mpr ⟨x, hx, by
      simpa [dist_comm, dist_eq_norm, norm_sub_rev] using hy⟩)
  obtain ⟨hne, hW, hfull, _⟩ := entrySupportCircle reg.1.1 src hr hrad hlaw
  let W := entrySupport ν
  choose scale time hrow using fun w : W => rows τ hτ w.1 w.2
  let B (w : W) := Metric.ball w.1 (scale w / 2)
  obtain ⟨I, hI⟩ := hW.elim_finite_subcover B (fun _ => Metric.isOpen_ball) (by
    intro w hw
    exact mem_iUnion.mpr ⟨⟨w,hw⟩, Metric.mem_ball_self (half_pos (hrow ⟨w,hw⟩).1)⟩)
  have hIn : I.Nonempty := by
    obtain ⟨w, hw⟩ := hne
    obtain ⟨v, hv, _⟩ := mem_iUnion₂.mp (hI hw)
    exact ⟨v,hv⟩
  let center (i : Fin I.card) : W := (I.equivFin.symm i).1
  let s i := scale (center i)
  let T i := time (center i)
  have hcover : W ⊆ ⋃ i, B (center i) := by
    intro w hw
    obtain ⟨v, hv, hwv⟩ := mem_iUnion₂.mp (hI hw)
    refine mem_iUnion.mpr ⟨I.equivFin ⟨v,hv⟩, ?_⟩
    simpa only [center, Equiv.symm_apply_apply] using hwv
  have hneFin : (Finset.univ : Finset (Fin I.card)).Nonempty :=
    ⟨⟨0, Finset.card_pos.mpr hIn⟩, Finset.mem_univ _⟩
  let d := Finset.univ.inf' hneFin (fun i => s i ^ 2)
  have hd : 0 < d := (Finset.lt_inf'_iff hneFin).mpr fun i _ =>
    pow_pos (hrow (center i)).1 2
  have hdi (i : Fin I.card) : d ≤ s i ^ 2 :=
    Finset.inf'_le (fun j => s j ^ 2) (Finset.mem_univ i)
  choose δ hδ horbit using fun i => firstEntryExtraTime reg hb hr src hrad hlaw
    (T i) (hrow (center i)).2.1 d hd
  let O := ⋃ i, B (center i) ∩ {z | Metric.infDist z W < δ i}
  have hopen : IsOpen O := isOpen_iUnion fun i =>
    Metric.isOpen_ball.inter (isOpen_lt (Metric.continuous_infDist_pt W) continuous_const)
  have hsub : W ⊆ O := by
    intro z hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover hz)
    refine mem_iUnion.mpr ⟨i, hi, ?_⟩
    change Metric.infDist z W < δ i
    simpa only [Metric.infDist_zero_of_mem hz] using hδ i
  let S n := {x ∈ E | rescaledFirstEntry c r A n x ∈ O}
  have ho : 1 ≤ (ν : Measure ℂ) O := hfull.symm.le.trans (measure_mono hsub)
  have ht : ENNReal.ofReal 0.999 < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
  have harea := eventually_lt_of_lt_liminf
    (ht.trans_le (ho.trans (entryOpenProportion src.2.1 hlaw O hopen)))
  have hdisks := Filter.eventually_all.mpr fun i : Fin I.card =>
    (hrow (center i)).2.2
  obtain ⟨n, hn, hsafe, hnD⟩ := (harea.and
    ((Filter.eventually_all.mpr horbit).and hdisks)).exists
  choose D φ hdata using hnD
  have hS : MeasurableSet (S n) :=
    src.2.1.inter ((measurableFirstEntry c r A n).2 hopen.measurableSet)
  have hlarge : ENNReal.ofReal 0.999 * planeArea E ≤ planeArea (S n) :=
    (ENNReal.le_div_iff_mul_le (Or.inl src.2.2.1.ne') (Or.inl hfin)).mp hn.le
  have hstart (x : ℂ) (hx : x ∈ S n) :
      ∃ k i, ((Exp.f c)^[k]) x ∈ D i ∧ Safe (Exp.f c) (r n) A d x (k + T i n) := by
    obtain ⟨i, hi, hi'⟩ := mem_iUnion.mp hx.2
    refine ⟨orbitFirstEntryTime c r A n x, i, ?_, hsafe i x hx.1 hi'⟩
    have hhit := (hdata i).1 _ hi
    change (r n : ℂ) * (((Exp.f c)^[orbitFirstEntryTime c r A n x]) x / (r n : ℂ)) ∈ D i at hhit
    rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (hr.1 n).ne')] at hhit
    exact hhit
  have hf : Differentiable ℂ (Exp.f c) := by unfold Exp.f; fun_prop
  have hbound := finite_area (D := D) (φ := φ) (s := s) (T := fun i => T i n)
    hf (fun i => (hdata i).2) hdi hS (fun _ hx => hx.1) hstart hG hclose
  exact hGsmall.not_ge ((mul_le_mul_right hlarge _).trans hbound)

def CenterLemma : Prop :=
  ∀ {c : ℂ} {Γ E : Set ℂ} {μ : ℂ → ℂ} {U : FreeUltrafilter}
    {r : ℕ → ℝ} {A : ℝ} {ν : ProbabilityMeasure ℂ},
    MRegime.MRegime c μ → CPuzzleDef.PuzzleBoundary c Γ →
    IsScale U r → FirstEntrySource c Γ μ E → IsEntryRadius c U r A →
    IsEntryDistributionLimit c U r A E ν →
    ∀ τ > (0 : ℝ), Centers c U r A E (entrySupport ν) τ

theorem finish (sourceSet : LSourceSet.exists_compact_first_entry_source_type)
    (makeRows : CenterLemma) : LContradiction.no_standing_type := by
  intro c μ standing
  have regime : Specs.YeChenExp.MRegime.MRegime c μ :=
    ⟨standing, singular_recurrence c μ standing⟩
  obtain ⟨_, _, _, _, _, _, k, _, boundary, _, _⟩ :=
    two_bands standing.1 (∅ : Set ℂ) isCompact_empty
  obtain ⟨E, Ecompact, source⟩ := sourceSet c μ
    (Specs.YeChenExp.TwoBands.highBandBoundary c k) regime boundary
  obtain ⟨U⟩ := (freeUltrafilter_nonempty : Nonempty Specs.YeChenExp.Limits.FreeUltrafilter)
  let r : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have scale : Specs.YeChenExp.Scales.IsScale U r :=
    ⟨fun n => by dsimp [r]; positivity,
      tendsto_one_div_add_atTop_nhds_zero_nat.mono_left U.2⟩
  obtain ⟨_, α, radius⟩ := choose_entry_radius c μ U r regime scale
  obtain ⟨ν, law, _⟩ := entryDistributionLimitExists source scale radius
  exact contradiction_of_centers regime boundary scale source Ecompact radius law
    (makeRows regime boundary scale source radius law)

end YeChenExp.FixedFinish
end

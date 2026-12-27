import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LCover
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LChooseRow
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LExtraTime
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LEntrySupport
import Mathlib.Data.Fintype.EquivFin

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LChooseRow
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LExtraTime
open Filter Function MeasureTheory Set
open scoped ENNReal

namespace YeChenExp

open Specs.YeChenExp
open Specs.YeChenExp.LCompetition

open private row_times from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LChooseRow

open LEntries Limits in
private theorem family_from_rows {c : ℂ} {Γ E : Set ℂ} {U : FreeUltrafilter}
    {r : ℕ → ℝ} {α : ℝ} {ν : ProbabilityMeasure ℂ} {h m : ℕ}
    (hne : (entrySupport ν).Nonempty) (hcompact : IsCompact (entrySupport ν))
    (hballs : ∀ z ∈ entrySupport ν,
      ∃ (w : ℂ) (s : ℝ) (x : ℕ → ℂ) (ξ : ℂ) (β : ℝ) (p T : ℕ → ℕ)
        (ρ : ℕ → ℕ → ℝ) (g : ℕ → ℕ → ℂ → ℂ),
        LRowData.IsRecordRow c U r α E ν w h s ξ β p T Γ m x ρ g ∧ z ∈ Base.disk w (s / 2)) :
    Nonempty (CompetitionFamily c U r α E ν h Γ m) := by
  classical
  let P := {q : ℂ × ℝ // ∃ (x : ℕ → ℂ) (ξ : ℂ) (β : ℝ) (p T : ℕ → ℕ)
    (ρ : ℕ → ℕ → ℝ) (g : ℕ → ℕ → ℂ → ℂ),
    LRowData.IsRecordRow c U r α E ν q.1 h q.2 ξ β p T Γ m x ρ g}
  let B (i : P) := Base.disk i.1.1 (i.1.2 / 2)
  obtain ⟨I, hI⟩ := hcompact.elim_finite_subcover B (fun _ => Metric.isOpen_ball) (by
    intro z hz
    obtain ⟨w, s, x, ξ, β, p, T, ρ, g, hr, hmem⟩ := hballs z hz
    exact mem_iUnion.mpr ⟨⟨(w, s), x, ξ, β, p, T, ρ, g, hr⟩, hmem⟩)
  have hIne : I.Nonempty := by
    obtain ⟨w, hw⟩ := hne
    obtain ⟨v, hv, _⟩ := mem_iUnion₂.mp (hI hw)
    exact ⟨v, hv⟩
  let center (i : Fin I.card) : P := (I.equivFin.symm i).1
  choose x ξ β p T ρ g hrow using fun i : Fin I.card => (center i).2
  let F : CompetitionFamily c U r α E ν h Γ m :=
    { M := I.card
      positive := Finset.card_pos.mpr hIne
      w := fun i => (center i).1.1
      s := fun i => (center i).1.2
      ξ := ξ
      β := β
      p := p
      T := T
      x := x
      ρ := ρ
      g := g
      row := hrow
      covers := by
        intro w hw
        obtain ⟨v, hv, hwv⟩ := mem_iUnion₂.mp (hI hw)
        refine mem_iUnion.mpr ⟨I.equivFin ⟨v, hv⟩, ?_⟩
        change w ∈ B (center (I.equivFin ⟨v, hv⟩))
        simpa only [center, Equiv.symm_apply_apply] using hwv }
  exact ⟨F⟩

open private window_of_marked_minimum from
  MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LExtraTime

open LEntries Limits in
private theorem source_of_family
    (input : LExtraTime.firstEntryExtraTime_type ∨ L232.positiveWidthsZeroInfimum_type)
    {c : ℂ} {Γ E : Set ℂ} {μ : ℂ → ℂ} {U : FreeUltrafilter}
    {r : ℕ → ℝ} {α : ℝ} {ν : ProbabilityMeasure ℂ} {m h : ℕ}
    (hreg : MRegime.MRegime c μ) (hΓ : CPuzzleDef.PuzzleBoundary c Γ) (hr : Scales.IsScale U r)
    (hE : FirstEntrySource c Γ μ E) (hα : IsEntryRadius c U r α)
    (hν : IsEntryDistributionLimit c U r α E ν)
    (F : CompetitionFamily c U r α E ν h Γ m) :
    0 < competitionMinScale F ∧
    (∃ i, ∀ᶠ n in freeFilter U, competitionMaxTime F n = F.T i n) ∧
    ∃ δ : ℝ, 0 < δ ∧ (∀ n, MeasurableSet (competitionSource F δ n)) ∧
      ∀ᶠ n in freeFilter U,
        Base.planeArea E / 2 ≤ Base.planeArea (competitionSource F δ n) ∧
        ∀ x ∈ competitionSource F δ n,
          ∀ k ≤ orbitFirstEntryTime c r α n x + competitionMaxTime F n,
            α - competitionMinScale F / (h : ℝ) ≤ ‖(Exp.f c)^[k] x‖ / r n := by
  classical
  let : NeBot (freeFilter U) := U.1.neBot
  let W := LEntries.entrySupport ν
  have hfull := (entrySupportCircle hreg.1.1 hE hr hα hν).2.2.1
  have hh : 1 ≤ h := (F.row ⟨0, F.positive⟩).1
  have hdata (i : Fin F.M) : 0 < F.s i ∧ F.T i ∈ Scales.effectiveTimes c U r := by
    obtain ⟨_, _, _, _, _, hs, _, _, _, hT, _⟩ := F.row i
    exact ⟨hs, hT⟩
  have hneFin : (Finset.univ : Finset (Fin F.M)).Nonempty :=
    ⟨⟨0, F.positive⟩, Finset.mem_univ _⟩
  have hsmin : 0 < competitionMinScale F :=
    (Finset.lt_inf'_iff hneFin).mpr fun i _ => (hdata i).1
  have hwinner : ∃ i, ∀ᶠ n in freeFilter U, competitionMaxTime F n = F.T i n := by
    by_contra hbad
    have hn (i : Fin F.M) : ∀ᶠ n in freeFilter U, ¬ competitionMaxTime F n = F.T i n :=
      U.1.eventually_not.mpr (fun he => hbad ⟨i, he⟩)
    obtain ⟨n, hall⟩ := (Filter.eventually_all.mpr hn).exists
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ hneFin (fun i => F.T i n)
    exact hall i hi
  obtain ⟨i, hi⟩ := hwinner
  have hhpos : 0 < (h : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hh)
  obtain ⟨δ, hδ, horbit⟩ : ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ n in freeFilter U, ∀ x ∈ E,
        Metric.infDist (rescaledFirstEntry c r α n x) W < δ →
        ∀ k ≤ orbitFirstEntryTime c r α n x + F.T i n,
          α - competitionMinScale F / (h : ℝ) ≤ ‖(Exp.f c)^[k] x‖ / r n := by
    rcases input with extraTime | widths
    · exact extraTime hreg hΓ hr hE hα hν (F.T i) (hdata i).2 _ (div_pos hsmin hhpos)
    exact window_of_marked_minimum hreg.1.1 hr hE hα hν (F.T i) _ (div_pos hsmin hhpos)
      (fun {w x} hm => ((widths hreg hΓ hr hE hα hν 0 hm).2.2.2 (F.T i) (hdata i).2).2.2.1)
  let O : Set ℂ := (⋃ i, competitionBall F i) ∩ {z | Metric.infDist z W < δ}
  have hO : IsOpen O :=
    (isOpen_iUnion fun _ => Metric.isOpen_ball).inter
      (isOpen_lt (Metric.continuous_infDist_pt W) continuous_const)
  have hOsub : W ⊆ O := fun z hz =>
    ⟨F.covers hz, by
      change Metric.infDist z W < δ
      simpa only [Metric.infDist_zero_of_mem hz] using hδ⟩
  have hpreimage (n : ℕ) :
      {x ∈ E | LEntries.rescaledFirstEntry c r α n x ∈ O} = competitionSource F δ n := by
    ext x
    exact and_assoc.symm
  have hmeas (n : ℕ) : MeasurableSet (competitionSource F δ n) := by
    rw [← hpreimage n]
    exact hE.2.1.inter ((measurableFirstEntry c r α n).2 hO.measurableSet)
  have hlim := entryOpenProportion hE.2.1 hν O hO
  simp only [hpreimage] at hlim
  have hmass : 1 ≤ (ν : Measure ℂ) O := hfull.symm.le.trans (measure_mono hOsub)
  have hhalf : (1 / 2 : ℝ≥0∞) < 1 := by norm_num
  have harea := eventually_lt_of_lt_liminf (hhalf.trans_le (hmass.trans hlim))
  have hEfin : Base.planeArea E ≠ ∞ := (hE.1.measure_lt_top (μ := Base.planeArea)).ne
  refine ⟨hsmin, ⟨i, hi⟩, δ, hδ, hmeas, ?_⟩
  filter_upwards [harea, horbit, hi] with n hn hOrbit he
  refine ⟨?_, fun x hx => ?_⟩
  · have hmul := (ENNReal.le_div_iff_mul_le (Or.inl hE.2.2.1.ne')
      (Or.inl hEfin)).mp hn.le
    simpa only [div_eq_mul_inv, one_mul, mul_comm] using hmul
  · rw [he]
    exact hOrbit x hx.1.1 hx.2

theorem competitionCover_conditional
    (chooseRow : LChooseRow.chooseRecordRow_type)
    (extraTime : LExtraTime.firstEntryExtraTime_type) :
    LCover.competitionCover_type := by
  intro c Γ E μ U r α ν hreg hΓ hr hE hα hν m h hh
  obtain ⟨hne, hcompact, _, _⟩ := entrySupportCircle hreg.1.1 hE hr hα hν
  have hfamily : Nonempty (CompetitionFamily c U r α E ν h Γ m) := by
    apply family_from_rows hne hcompact
    intro w hw
    obtain ⟨x, s, ξ, β, p, T, ρ, g, row, _⟩ :=
      chooseRow hreg hΓ hr hE hα hν m h hh w hw
    exact ⟨w, s, x, ξ, β, p, T, ρ, g, row, Metric.mem_ball_self (half_pos row.2.2.2.2.2.1)⟩
  obtain ⟨F⟩ := hfamily
  have hdiv (j : Fin F.M) := row_times hreg.1.1 (F.row j)
  obtain ⟨hs, ⟨i, hi⟩, δ, hδ, hmeasure, hsize⟩ :=
    source_of_family (.inl extraTime) hreg hΓ hr hE hα hν F
  refine ⟨F, δ, fun j => ⟨(F.row j).2.2.1.1, hdiv j⟩, hs, ?_, hδ, hmeasure, ?_⟩
  · obtain ⟨_, _, _, _, _, _, _, _, _, ht, _⟩ := F.row i
    obtain ⟨d, hd, hbound⟩ := ht
    refine ⟨d, hd, ?_⟩
    filter_upwards [hi, hbound] with n he hb
    rwa [he]
  · exact hsize.mono fun _ hn => ⟨hn.1, fun x hx => ⟨hx.1.2, hn.2 x hx⟩⟩

end YeChenExp

theorem _root_.«YeChenExp».«competitionCover» : _root_.«Specs».«YeChenExp».«LCover».«competitionCover_type» :=
  @_root_.«YeChenExp».«competitionCover_conditional» (@_root_.«YeChenExp».«chooseRecordRow») (@_root_.«YeChenExp».«firstEntryExtraTime»)

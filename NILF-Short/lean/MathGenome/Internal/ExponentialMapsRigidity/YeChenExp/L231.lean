import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.L231
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.L181
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.L191
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.L202
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.L205
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.L221
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LEntrySupport
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MSingularSet
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.L181
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.L191
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.L202
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.L205
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.L221
open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace YeChenExp

open Specs.YeChenExp
open LReturns LRotationEntry

open private exists_orbit_tendsto_of_mem_singularSet from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MSingularSet

private theorem cutoff_subset_candidates {c : ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ}
    (hc : Recurs c) (hr : IsScale U r) {δ : ℝ} (hδ : 0 < δ) :
    cutoffSingularSet c U r δ ⊆ singularCandidateSet c U r := by
  intro z hz
  obtain ⟨j, hj, hlim⟩ := exists_orbit_tendsto_of_mem_singularSet hz
  have heff := (mem_effectiveTimes_iff_eventually_le_cutoffTime c U r j hc hr).mpr
    ⟨δ, hδ, hj.mono fun _ hn => hn.2⟩
  rw [singularCandidateSet_eq_effectiveLimits c U r hc hr]
  exact mem_insert_of_mem _ ⟨j, heff, hj.mono fun _ hn => hn.1, hlim⟩

private theorem source_liftLebesgueSet {c : ℂ} {Γ E : Set ℂ} {μ : ℂ → ℂ}
    (hE : FirstEntrySource c Γ μ E) : LLiftData.LiftLebesgueSet μ E := by
  obtain ⟨hbounded, _, _, _, hpoints, ⟨hbdd, hlim⟩, _⟩ := hE
  refine ⟨hbounded, fun x hx => ⟨(hpoints x hx).1, (hpoints x hx).2.1⟩, ?_⟩
  intro ε hε
  have hev := hbdd.and (hlim.eventually (gt_mem_nhds hε))
  obtain ⟨δ, hδ, hδsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
  refine ⟨δ, hδ, fun t ht x hx => ?_⟩
  have hn : 0 ≤ Field.meanNormError μ x t := by
    unfold Field.meanNormError
    exact div_nonneg (integral_nonneg fun _ => norm_nonneg _) (by positivity)
  rw [abs_of_nonneg hn]
  exact (le_csSup (hδsub ht).1 ⟨x, hx, rfl⟩).trans_lt (hδsub ht).2

open LEntries Limits Scales CPuzzleDef in
private theorem first_entry_estimates
    {c : ℂ} {Γ E : Set ℂ} {μ : ℂ → ℂ} {U : FreeUltrafilter}
    {r : ℕ → ℝ} {α : ℝ} {x : ℕ → ℂ}
    (hc : c ≠ 0) (hE : FirstEntrySource c Γ μ E) (hr : IsScale U r)
    (hα : IsEntryRadius c U r α) (m : ℕ) (hx : ∀ n, x n ∈ E) :
    let Q n := orbitFirstEntryTime c r α n (x n)
    (∀ n, Field.IsLebesguePoint μ (x n) ∧ ‖μ (x n)‖ = 1) ∧
    (∃ a b : ℝ, 0 < a ∧ (∀ n, a ≤ ‖x n‖ ∧ ‖x n‖ ≤ b) ∧
      ∀ ε > 0, ∃ δ > 0, ∀ n s, 0 < s → s < δ → |Field.meanNormError μ (x n) s| < ε) ∧
    ∀ᶠ n in freeFilter U, 1 ≤ Q n ∧ PuzzleAdmissible c Γ (x n) (Q n) m ∧
      ∀ j, 1 ≤ j → j ≤ Q n → α * r n ≤ ‖lagPoint c (x n) (Q n) j‖ := by
  intro Q
  obtain ⟨hbounded, hpoints, hmean⟩ := source_liftLebesgueSet hE
  obtain ⟨b, hb⟩ := hbounded.exists_norm_le
  obtain ⟨a, ha, hball⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl 0 hE.2.2.2.1
  refine ⟨fun n => ⟨(hpoints _ (hx n)).2, (hpoints _ (hx n)).1⟩,
    ⟨a, b, ha, fun n => ⟨?_, hb _ (hx n)⟩, ?_⟩, ?_⟩
  · exact le_of_not_gt fun h =>
      hball (show x n ∈ Metric.ball (0 : ℂ) a by simpa [Metric.mem_ball] using h)
        (subset_closure (hx n))
  · intro ε hε
    obtain ⟨δ, hδ, hest⟩ := hmean ε hε
    exact ⟨δ, hδ, fun n s hs hsδ => hest s ⟨hs, hsδ⟩ _ (hx n)⟩
  obtain ⟨d, hd, hrecord⟩ := firstEntryRecordBounds hc hE hα 1 zero_lt_one
  filter_upwards [hr.2.eventually_lt_const hd] with n hn
  have hq : 1 ≤ Q n := (firstEntryTime hE hr hα n (x n) (hx n)).1
  refine ⟨hq, ?_, ?_⟩
  · intro j _
    change (Exp.f c)^[m + j] ((Exp.f c)^[Q n - j] (x n)) ∉ Γ
    rw [← Function.iterate_add_apply]
    exact (hE.2.2.2.2.1 _ (hx n)).2.2.1 _
  · intro j hj _
    exact ((hrecord n (hr.1 n) hn (x n) (hx n)).1 (Q n - j) (show Q n - j < Q n by omega)).le

open private fixed_disk_vanishing_area_in_chart fixed_section_rotations_from_depth from
  MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.L221

private theorem marked_entry_excludes_component
    (hRotation : L202.exclusion_of_rotations_type)
    (hParabolic : L205.limiting_automorphisms_parabolic_type)
    (hArea : L221.fixed_disk_vanishing_area_type ∨
      (LFixedLift.fixed_disk_first_entry_lift_type ∧ LSameEntry.fixed_disk_same_entry_type))
    {c a w : ℂ} {Γ E : Set ℂ} {μ : ℂ → ℂ} {U : Limits.FreeUltrafilter}
    {r : ℕ → ℝ} {α : ℝ} {ν : ProbabilityMeasure ℂ} {d : ℕ → ℕ} {x : ℕ → ℂ}
    (hΓ : CPuzzleDef.PuzzleBoundary c Γ) (hE : LEntries.FirstEntrySource c Γ μ E)
    (hr : Scales.IsScale U r) (hα : LEntries.IsEntryRadius c U r α)
    (hν : LEntries.IsEntryDistributionLimit c U r α E ν)
    (hw : w ∈ LEntries.entrySupport ν) (hx : ∀ n, x n ∈ E)
    (hxlim : Tendsto (fun n => LEntries.rescaledFirstEntry c r α n (x n))
      (Limits.freeFilter U) (𝓝 w))
    (hdata : LComponentData.LComponentData c μ U r d a) :
    w ∉ returnComponent c U r d a := by
    intro hwA
    let : NeBot (freeFilter U) := U.1.neBot
    have hc := hΓ.1
    have hpositive := (entrySupportApproximation hE.2.1 hν w hw).1
    let A := returnComponent c U r d a
    let q (n : ℕ) := orbitFirstEntryTime c r α n (x n)
    obtain ⟨d, hd, hrec⟩ := firstEntryRecordBounds hc hE hα 1 zero_lt_one
    have hmin {n : ℕ} (hn : r n < d) {v : ℂ} (hv : v ∈ E)
        (j : ℕ) (hj : j ≤ orbitFirstEntryTime c r α n v) :
        ‖rescaledFirstEntry c r α n v‖ ≤ ‖(Exp.f c)^[j] v‖ / r n := by
      rcases hj.lt_or_eq with hj | rfl
      · have hv' := hrec n (hr.1 n) hn v hv
        exact hv'.2.2.trans ((lt_div_iff₀ (hr.1 n)).mpr (hv'.1 j hj)).le
      · change ‖(Exp.f c)^[orbitFirstEntryTime c r α n v] v / (r n : ℂ)‖ ≤ _
        exact le_of_eq (by rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hr.1 n)])
    have hsmall := hr.2.eventually_lt_const hd
    have hrecord (ε : ℝ) (hε : 0 < ε) :
        ∀ᶠ n in freeFilter U, ∀ j ≤ q n, ‖w‖ - ε ≤ ‖normalizedOrbit c r x n j‖ := by
      filter_upwards [hsmall, hxlim.norm.eventually_const_lt (sub_lt_self _ hε)] with n hn hv j hj
      rw [normalizedOrbit, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hr.1 n)]
      exact hv.le.trans (hmin hn (hx n) j hj)
    obtain ⟨hbounded, hpoints, hmean⟩ := source_liftLebesgueSet hE
    obtain ⟨b, hb⟩ := hbounded.exists_norm_le
    have hrotation := hRotation hdata
      ⟨E, hbounded, hx, fun v hv => ⟨(hpoints v hv).2, (hpoints v hv).1⟩,
        fun ε hε => by
          obtain ⟨δ, hδ, hest⟩ := hmean ε hε
          exact ⟨δ, hδ, fun v hv t ht htδ => (le_abs_self _).trans_lt (hest t ⟨ht, htδ⟩ v hv)⟩⟩
      hwA hxlim hrecord
    obtain ⟨T, _e, P, Q, β, hT, _, hPQ, hβ, hnd, hact, htrans, _⟩ :=
      hParabolic hdata (Or.inl hrotation)
    have hball : E ⊆ Base.disk 0 (b + 1) := fun v hv =>
      Metric.mem_ball.mpr ((dist_zero_right v).trans_lt ((hb v hv).trans_lt (lt_add_one b)))
    have hvan : ∃ (V : Set ℂ) (η : ℝ), IsOpen V ∧ w ∈ V ∧ 0 < η ∧
        Tendsto (fun n => Base.planeArea
          {v | ∃ k, LFixedLift.QualifyingVisit c E V (r n) w η v k})
          (freeFilter U) (𝓝 0) := by
      rcases hArea with hall | ⟨lift, same⟩
      · have hpar : ∀ g : returnGroup c U r A, g ≠ 1 → L221.IsParabolic (g : LAut.Aut A) := by
          intro g hg
          obtain ⟨t, ht, htranslation⟩ := htrans g hg
          refine ⟨P, Q, t, ht, hPQ, fun z hz => ?_⟩
          have hgz := YeChenExp.Aut.mapsTo (g : LAut.Aut A) (hPQ.2.2.1 hz)
          exact (hPQ.2.2.2.2.2 hgz).symm.trans (congrArg P (htranslation hz))
        obtain ⟨V, η, hV, hwV, _, _, hη, _, _, hlim⟩ :=
          hall hdata hΓ hpar hball hE.2.1.nullMeasurableSet ⟨hbounded, hpoints, hmean⟩ w hwA
        exact ⟨V, η, hV, hwV, hη, hlim⟩
      · obtain ⟨V, η, hV, hwV, _, _, hη, _, _, hlim⟩ :=
          fixed_disk_vanishing_area_in_chart lift same hdata hΓ hball hE.2.1.nullMeasurableSet
            ⟨hbounded, hpoints, hmean⟩ hT hPQ hβ hnd hact
            (fixed_section_rotations_from_depth YeChenExp.annulusDepthRotations U c r P) w hwA
        exact ⟨V, η, hV, hwV, hη, hlim⟩
    obtain ⟨V, η, hV, hwV, hη, hlim⟩ := hvan
    let O := V ∩ {z : ℂ | ‖w‖ - η < ‖z‖}
    have hO : IsOpen O := hV.inter (isOpen_lt continuous_const continuous_norm)
    obtain ⟨hpos, hprop⟩ := hpositive O hO ⟨hwV, sub_lt_self _ hη⟩
    let hits (n : ℕ) := {v ∈ E | rescaledFirstEntry c r α n v ∈ O}
    let visits (n : ℕ) := {v | ∃ k, LFixedLift.QualifyingVisit c E V (r n) w η v k}
    have hle : ∀ᶠ n in freeFilter U, Base.planeArea (hits n) / Base.planeArea E ≤
        Base.planeArea (visits n) / Base.planeArea E := by
      filter_upwards [hsmall] with n hn
      apply ENNReal.div_le_div_right
      apply measure_mono
      rintro v ⟨hv, hvV⟩
      have ht : ‖w‖ - η < ‖rescaledFirstEntry c r α n v‖ := hvV.2
      exact ⟨orbitFirstEntryTime c r α n v, hv, hvV.1,
        fun j hj => ht.le.trans (hmin hn hv j hj)⟩
    have hnormalized : Tendsto (fun n => Base.planeArea (visits n) / Base.planeArea E)
        (freeFilter U) (𝓝 0) := by
      simpa only [ENNReal.zero_div] using
        ENNReal.Tendsto.div_const hlim (Or.inr hE.2.2.1.ne')
    exact hpos.not_ge (hprop.trans ((liminf_le_liminf hle).trans_eq hnormalized.liminf_eq))

open private uniform_source effective_width_limit from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.L191
open private positive_return_of_width from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LWidthReturn

private theorem support_from_entry_returns
    (hComponent : Specs.YeChenExp.L181.returnDomain_component_type)
    (hInverse : L191.commonInverseRadius_type ∨ MMatchPair.source_matching_pair_type)
    (hRotation : Specs.YeChenExp.L202.exclusion_of_rotations_type)
    (hParabolic : Specs.YeChenExp.L205.limiting_automorphisms_parabolic_type)
    (hArea : Specs.YeChenExp.L221.fixed_disk_vanishing_area_type) :
    Specs.YeChenExp.L231.entrySupport_subset_closedSingularSet_type := by
  intro c Γ E μ U r α ν hreg hΓ hE hr hα hν
  let : NeBot (freeFilter U) := U.1.neBot
  have hc := hreg.1.1
  have hcircle := (entrySupportCircle hc hE hr hα hν).2.2.2
  have havoid : ∀ w ∈ entrySupport ν, w ∉ singularCandidateSet c U r := by
    intro w hw hsing
    exact hα.2 ⟨w, Or.inr hsing, hcircle hw⟩
  have hsubset : entrySupport ν ⊆ closedSingularSet c U r := by
    intro w hw
    by_contra hout
    have hαpos : 0 < α := zero_lt_one.trans hα.1.1
    have hw₀ : w ≠ 0 := norm_pos_iff.mp (hαpos.trans_eq (hcircle hw).symm)
    obtain ⟨_, x, hx, hxlim⟩ := entrySupportApproximation hE.2.1 hν w hw
    let q (n : ℕ) := orbitFirstEntryTime c r α n (x n)
    obtain ⟨hLeb, huniform, horbit⟩ := first_entry_estimates hc hE hr hα 0 hx
    have hq : ∀ᶠ n in freeFilter U, 1 ≤ q n := horbit.mono fun _ h => h.1
    have hlow : ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ n in freeFilter U, ∀ i, 1 ≤ i → i ≤ q n →
        κ * r n ≤ ‖CPuzzleDef.lagPoint c (x n) (q n) i‖ :=
      ⟨α, hαpos, horbit.mono fun _ h => h.2.2⟩
    have hret : ∃ D : ℕ → ℕ, PositiveTime U D ∧ w ∈ identityConvergenceSet c U r D ∧
        ∃ η : ℝ, 0 < η ∧ ∀ᶠ n in freeFilter U, ∀ j ≤ D n,
          η ≤ ‖Scales.rescaledIterate c r (fun _ => j) n w‖ := by
      rcases hInverse with hinv | pair
      · have hwidth := hinv c μ Γ U r x q 0 w hreg hΓ hr hLeb (Or.inr huniform)
          hq hw₀ hxlim hlow
        obtain ⟨D, s, hs, hD, _, hF, hsep, _⟩ := hwidth.2.2 (hwidth.1.mp hout)
        exact ⟨D, hD.mono (fun _ hn => hn.1),
          mem_sUnion_of_mem (Metric.mem_ball_self hs) ⟨w, s, hs, rfl, hF⟩, hsep⟩
      · obtain ⟨_, _, e, _, _, he, _, hb⟩ :=
          outsideWidth c μ Γ U r x q 0 w hreg hΓ hr hLeb (Or.inr huniform) hq hw₀ hxlim hlow hout
        have hsrc := uniform_source hLeb (Or.inr huniform)
          ⟨0, fun h => hE.2.2.2.1 (h ▸ subset_closure (hx 0))⟩
        apply positive_return_of_width pair c μ Γ U r x q 0 w hreg hΓ hr hsrc hq hw₀ hxlim hlow
        exact ⟨e, he, fun i hi hiq => effective_width_limit (U := U) (c := c) (Γ := Γ)
          (x := x) (q := q) (m := 0) (i := i) he (hb i hi hiq).2⟩
    obtain ⟨D, hD, hwD, hDlower⟩ := hret
    obtain ⟨d, _, _, hwd, _, _, _, _, _, _, _, _, _, hdata⟩ :=
      hComponent hreg hΓ hr hw₀ hD hwD hDlower
    exact marked_entry_excludes_component hRotation hParabolic (Or.inl hArea) hΓ hE hr hα hν
      hw hx hxlim hdata (mem_connectedComponentIn hwd)
  refine ⟨hsubset, fun w hw => ⟨hsubset hw, havoid w hw⟩, ?_⟩
  intro δ hδ
  exact disjoint_left.mpr fun _ hw hcut => havoid _ hw (cutoff_subset_candidates hreg.2 hr hδ hcut)

theorem entrySupport_subset_closedSingularSet_conditional
    (hComponent : Specs.YeChenExp.L181.returnDomain_component_type)
    (hInverse : Specs.YeChenExp.L191.commonInverseRadius_type)
    (hRotation : Specs.YeChenExp.L202.exclusion_of_rotations_type)
    (hParabolic : Specs.YeChenExp.L205.limiting_automorphisms_parabolic_type)
    (hArea : Specs.YeChenExp.L221.fixed_disk_vanishing_area_type) :
    Specs.YeChenExp.L231.entrySupport_subset_closedSingularSet_type :=
  support_from_entry_returns hComponent (Or.inl hInverse) hRotation hParabolic hArea


theorem _root_.«YeChenExp».«entrySupport_subset_closedSingularSet» : _root_.«Specs».«YeChenExp».«L231».«entrySupport_subset_closedSingularSet_type» :=
  support_from_entry_returns returnDomain_component (Or.inr source_matching_pair)
    exclusion_of_rotations limiting_automorphisms_parabolic fixed_disk_vanishing_area

end YeChenExp

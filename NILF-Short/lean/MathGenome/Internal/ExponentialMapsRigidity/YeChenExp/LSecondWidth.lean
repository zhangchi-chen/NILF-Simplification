import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LSecondWidth
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LBranchBounds
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LEntryBounds
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Asymptotics.Lemmas
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LLiftDerivative
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.L231
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.L232
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LLiftImage
noncomputable section

open Filter Function MeasureTheory Set
open scoped Asymptotics ENNReal Topology

namespace YeChenExp

open Specs.YeChenExp
open Base (disk UnivalentOn planeArea)
open CPuzzleDef CWidthDef LEntries Limits LMarkedBranches Scales LBranchBounds

open private source_liftLebesgueSet from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.L231
open private lift_uniform_disk_error from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LLiftNormalization

open private initialOrbit_separated from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LEntryBounds

private theorem secondWidth_time_diverges {ι : Type} {L : Filter ι}
    {c : ℂ} {E : Set ℂ} {x : ι → ℂ} {q : ι → ℕ} (hc : c ≠ 0)
    (hb : Bornology.IsBounded E) (hz : 0 ∉ closure E) (hx : ∀ p, x p ∈ E)
    (hterm : Tendsto (fun p => (Exp.f c)^[q p] (x p)) L (𝓝 0)) :
    Tendsto q L atTop := by
  refine tendsto_atTop.mpr fun N => ?_
  obtain ⟨d, hd, hsep⟩ := initialOrbit_separated hc hb hz N
  filter_upwards [hterm.norm.eventually (gt_mem_nhds (by simpa using hd))] with p hp
  exact (not_le.mp fun hq => (not_lt_of_ge (hsep (q p) hq (x p) (hx p))) hp).le

private def secondWidthAffine (a : ℂ) (t : ℝ) (z : ℂ) : ℂ := a + (t : ℂ) * (z - 1)

private theorem secondWidthAffine_differentiable (a : ℂ) (t : ℝ) :
    Differentiable ℂ (secondWidthAffine a t) := by
  exact (differentiable_const a).add
    ((differentiable_id.sub_const (1 : ℂ)).const_mul (t : ℂ))

private theorem secondWidthAffine_injective (a : ℂ) {t : ℝ} (ht : 0 < t) :
    Injective (secondWidthAffine a t) := by
  have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  intro z v he
  have hsub : z - 1 = v - 1 := mul_left_cancel₀ htC (add_left_cancel he)
  exact sub_left_injective hsub

private theorem secondWidth_affineLift {c : ℂ} {Γ : Set ℂ} {x : ℂ} {q m : ℕ}
    {r H c₀ C : ℝ} {ρ : ℕ → ℝ} {h : ℕ → ℂ → ℂ} (hr : 0 < r) (hq : 1 ≤ q)
    (hb : HasRescaledBranchBounds c Γ x q m r H c₀ C ρ h) :
    let a := rescaledLagPoint c x r q 0
    let t := c₀ * min 1 (relativeWidth c Γ x q m q)
    let V := disk 1 1
    0 < t ∧ ∃ J : ℂ → ℂ, J 1 = x ∧ UnivalentOn V J ∧
      EqOn (fun z => (Exp.f c)^[q] (J z) / (r : ℂ)) (secondWidthAffine a t) V := by
  let a := rescaledLagPoint c x r q 0
  let t := c₀ * min 1 (relativeWidth c Γ x q m q)
  let γ := rescaledHistoryBranch r a h q
  let A := secondWidthAffine a t
  obtain ⟨_, ht, _, hγ, hmark, hinv, _, _, _⟩ := hb.2.2 q hq le_rfl
  change 0 < t at ht
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hmap : MapsTo A (disk 1 1) (disk a t) := by
    intro z hz
    change dist z 1 < 1 at hz
    change dist (a + (t : ℂ) * (z - 1)) a < t
    rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos ht, mul_lt_iff_lt_one_right ht]
    rwa [dist_eq_norm] at hz
  refine ⟨ht, fun z => (r : ℂ) * γ (A z), ?_, ⟨⟨Metric.isOpen_ball, ?_⟩, ?_⟩, ?_⟩
  · have hA : A 1 = a := by simp [A, secondWidthAffine]
    change (r : ℂ) * γ (A 1) = x
    change γ a = rescaledLagPoint c x r q q at hmark
    rw [hA, hmark]
    change (r : ℂ) * ((Exp.f c)^[q - q] x / (r : ℂ)) = x
    rw [Nat.sub_self, iterate_zero_apply, mul_div_cancel₀ _ hrC]
  · intro z hz
    exact ((hγ.1.2 _ (hmap hz)).comp z (secondWidthAffine_differentiable a t z)).const_mul _
  · intro z hz v hv he
    exact secondWidthAffine_injective a ht (hγ.2 (hmap hz) (hmap hv) (mul_left_cancel₀ hrC he))
  · intro z hz
    exact hinv (hmap hz)

open private first_entry_estimates from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.L231
open private effective_width_limit from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.L191
open private EffectiveWidthRows width_rows_at_entry from
  MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LInfimum
open private width_rows_of_infimum from
  MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LSmallReturns

private theorem secondWidth_of_rows
    (hB : L231.entrySupport_subset_closedSingularSet_type ∨ LOutsideWidth.outsideWidth_type)
    (rows : EffectiveWidthRows)
    (hLift : LLiftImage.liftImage_regular_type) :
    Specs.YeChenExp.LSecondWidth.secondHistoryWidth_type := by
  intro c Γ E μ U V r α ν hreg hΓ hr hE hα hν m w x hx T
    l L Q e hT he q x' d hx' hd a hnear hlow
  let W p := relativeWidth c Γ (x' p) (q p) m (q p)
  obtain ⟨lower, upper⟩ := rows hreg hΓ hr hE hα hν m hx
  have hαpos : 0 < α := zero_lt_one.trans hα.1.1
  have hw0 : w ≠ 0 := norm_pos_iff.mp
    (hαpos.trans_eq ((entrySupportCircle hΓ.1 hE hr hα hν).2.2.2 hx.1).symm)
  have hwB : w ∈ MSingularSet.closedSingularSet c U r := by
    rcases hB with hs | outside
    · exact (hs hreg hΓ hE hr hα hν).1 hx.1
    by_contra hout
    let : NeBot (freeFilter U) := U.1.neBot
    obtain ⟨hLeb, hunif, horbit⟩ := first_entry_estimates hΓ.1 hE hr hα m hx.2.1
    obtain ⟨_, _, ε, _, _, hε, _, hb⟩ :=
      outside c μ Γ U r x Q m w hreg hΓ hr hLeb (Or.inr hunif)
        (horbit.mono fun _ h => h.1) hw0 hx.2.2
        ⟨α, hαpos, horbit.mono fun _ h => h.2.2⟩ hout
    obtain ⟨i, hi, hu⟩ := upper (ε / 2) (half_pos hε)
    obtain ⟨v, hv, ht⟩ := effective_width_limit (U := U) (c := c) (Γ := Γ)
      (x := x) (q := Q) (m := m) (i := i) hε
      (hb i hi (hu.mono fun _ h => ⟨h.1, h.2.1⟩)).2
    have hv' : v ≤ ((ε / 2 : ℝ) : EReal) := le_of_tendsto ht
      (hu.mono fun _ h => EReal.coe_le_coe_iff.mpr h.2.2.le)
    exact (half_lt_self hε).not_ge (EReal.coe_le_coe_iff.mp (hv.trans hv'))
  have ha : Tendsto a L (𝓝 w) := by
    have h := hnear.trans_tendsto he
    simpa only [zero_add, sub_add_cancel] using h.add
      (tendsto_const_nhds (x := w) (f := L))
  have hscale : Tendsto (fun p : ℕ × ℕ => r p.2) L (𝓝 0) :=
    hr.2.comp (tendsto_snd.mono_left curry_le_prod)
  have hterm : Tendsto (fun p => (Exp.f c)^[q p] (x' p)) L (𝓝 0) := by
    have hcscale := tendsto_ofReal_iff.mpr hscale
    convert hcscale.mul ha using 1
    · funext p
      have hn : (r p.2 : ℂ) ≠ 0 := by exact_mod_cast (hr.1 p.2).ne'
      change (Exp.f c)^[q p] (x' p) =
        (r p.2 : ℂ) * ((Exp.f c)^[q p - 0] (x' p) / (r p.2 : ℂ))
      rw [Nat.sub_zero, mul_div_cancel₀ _ hn]
    · simp
  have hq := secondWidth_time_diverges hreg.1.1 hE.1 hE.2.2.2.1 hx' hterm
  obtain ⟨H, c₀, C, _, hc₀, _, hbranches⟩ :=
    rescaledBranchBounds L c μ Γ m w d hreg hΓ hw0 hd
  have hb := hbranches (fun p : ℕ × ℕ => r p.2) x' q
    (Eventually.of_forall fun p => hr.1 p.2) hscale ha
    (hlow.mono fun p hp i _ hi => hp i hi)
  have hadm : ∀ᶠ p in L, PuzzleAdmissible c Γ (x' p) (q p) m :=
    hb.mono fun _ ⟨_, _, h⟩ => h.1.1
  refine ⟨hq, hadm, ?_⟩
  let t p := c₀ * min 1 (W p)
  have hlift : ∀ᶠ p in L, 1 ≤ q p ∧ 0 < t p ∧
      ∃ J : ℂ → ℂ, J 1 = x' p ∧ UnivalentOn (disk 1 1) J ∧
        EqOn (fun z => (Exp.f c)^[q p] (J z) / (r p.2 : ℂ))
          (secondWidthAffine (a p) (t p)) (disk 1 1) := by
    filter_upwards [tendsto_atTop.mp hq 1, hb] with p hqp ⟨ρ, g, hg⟩
    exact ⟨hqp, secondWidth_affineLift (hr.1 p.2) hqp hg⟩
  have hepos (h : ℕ) : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in l, δ ≤ e (h, n) := by
    obtain ⟨δ, hδ, hδW⟩ := lower (fun n => T (h, n)) (hT h)
    exact ⟨δ, hδ, hδW.mono fun _ hn => hn.le⟩
  have hab : ∀ᶠ p in L, a p ∈ Metric.closedBall w 1 :=
    ha.eventually (Metric.closedBall_mem_nhds _ zero_lt_one)
  have ht_small : t =o[L] e := by
    classical
    let D := disk (1 : ℂ) 1
    have h1 : (1 : ℂ) ∈ D := Metric.mem_ball_self zero_lt_one
    have hdom : D12Complex.IsDomain D :=
      ⟨⟨1, h1⟩, Metric.isOpen_ball, (convex_ball (1 : ℂ) 1).isPreconnected⟩
    let P (p : ℕ × ℕ) (J : ℂ → ℂ) : Prop := J 1 = x' p ∧ UnivalentOn D J ∧
      EqOn (fun z => (Exp.f c)^[q p] (J z) / (r p.2 : ℂ)) (secondWidthAffine (a p) (t p)) D
    let J (p : ℕ × ℕ) : ℂ → ℂ := if h : ∃ j, P p j then h.choose else fun _ => x' p
    let B p := fun z => (Exp.f c)^[q p] (J p z) / (r p.2 : ℂ)
    have hJE (p : ℕ × ℕ) : J p 1 ∈ E := by
      have he : J p 1 = x' p := by
        by_cases hj : ∃ j, P p j
        · simpa only [J, dite_eq_left hj] using hj.choose_spec.1
        · simp [J, hj]
      rw [he]
      exact hx' p
    have hdata : ∀ᶠ p in L, (1 ≤ q p ∧ UnivalentOn D (J p) ∧ UnivalentOn D (B p)) ∧
        B p 1 = a p ∧ ‖deriv (B p) 1‖ = t p := by
      filter_upwards [hlift] with p hp
      obtain ⟨hq', ht, hj⟩ := hp
      change ∃ j, P p j at hj
      have hpj : P p (J p) := by simpa only [J, dite_eq_left hj] using hj.choose_spec
      have he : EqOn (B p) (secondWidthAffine (a p) (t p)) D := hpj.2.2
      have hd (z : ℂ) (hz : z ∈ D) : HasDerivAt (B p) (t p : ℂ) z := by
        have hf : HasDerivAt (secondWidthAffine (a p) (t p)) (t p : ℂ) z := by
          simpa only [mul_one] using!
            (((hasDerivAt_id z).sub_const (1 : ℂ)).const_mul (t p : ℂ)).const_add (a p)
        exact hf.congr_of_eventuallyEq (he.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hz))
      refine ⟨⟨hq', hpj.2.1, ⟨Metric.isOpen_ball, fun z hz => (hd z hz).differentiableAt⟩,
        fun z hz v hv h => secondWidthAffine_injective (a p) ht
          ((he hz).symm.trans (h.trans (he hv)))⟩, ?_, ?_⟩
      · simp only [he h1, secondWidthAffine, sub_self, mul_zero, add_zero]
      · rw [(hd 1 h1).deriv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
    obtain ⟨R, hR⟩ := hE.1.exists_norm_le
    have hrows := liftDerivative_product_conditional hLift c μ Γ V U r
      (fun _ => D) (fun _ _ => D) (fun h n => J (h,n)) (fun h n => q (h,n))
      (fun _ _ => 1) (fun _ _ => w) 1 (fun h n => e (h,n)) zero_lt_one
    have hder : (fun p => ‖deriv (B p) 1‖) =o[L] e := by
      refine (hrows ?_).1 ?_
      · filter_upwards [eventually_curry_iff.mp hdata, eventually_curry_iff.mp hab] with h hd ha'
        refine ⟨⟨hreg, hΓ, hr, hdom, h1, ⟨R, Eventually.of_forall fun n => hR _ (hJE (h,n))⟩,
          fun n => (hE.2.2.2.2.1 _ (hJE (h,n))).1,
          lift_uniform_disk_error hreg.1.2.2.2.1 (source_liftLebesgueSet hE)
            (fun n => hJE (h,n)), fun _ _ hK => Eventually.of_forall fun _ => hK,
          hd.mono fun _ hn => hn.1⟩, ⟨⟨{1}, isCompact_singleton, singleton_subset_iff.mpr h1,
          Eventually.of_forall fun _ => mem_singleton _⟩, Eventually.of_forall fun _ => subset_rfl,
          ⟨1 + ‖w‖, ?_⟩, hepos h⟩, Eventually.of_forall fun _ => hwB⟩
        filter_upwards [hd, ha'] with n hn hn'
        change ‖B (h,n) 1‖ ≤ _
        rw [hn.2.1]
        calc
          ‖a (h,n)‖ = dist (a (h,n)) 0 := (dist_zero_right _).symm
          _ ≤ _ := dist_triangle (a (h,n)) w 0
          _ ≤ 1 + ‖w‖ := add_le_add (Metric.mem_closedBall.mp hn') (dist_zero_right w).le
      · refine Asymptotics.IsLittleO.of_bound fun ε hε => ?_
        filter_upwards [hdata, hnear.bound hε] with p hp h
        change ‖‖B p 1 - w‖‖ ≤ ε * ‖e p‖
        rwa [hp.2.1, Real.norm_of_nonneg (norm_nonneg _)]
    exact hder.congr' (hdata.mono fun _ hp => hp.2.2) EventuallyEq.rfl
  have ht0 := ht_small.trans_tendsto he
  have htW : ∀ᶠ p in L, t p = c₀ * W p := by
    filter_upwards [ht0.eventually (gt_mem_nhds hc₀)] with p hp
    have hmin : min 1 (W p) < 1 := by
      apply (lt_of_mul_lt_mul_left ?_ hc₀.le)
      simpa [t] using hp
    rw [min_lt_iff] at hmin
    rcases hmin with h | h
    · exact (lt_irrefl _ h).elim
    · simp [t, min_eq_right h.le]
  have hback : (fun p => c₀⁻¹ * t p) =ᶠ[L] W := htW.mono fun p hp => by
    change c₀⁻¹ * t p = W p
    rw [hp, ← mul_assoc, inv_mul_cancel₀ hc₀.ne', one_mul]
  exact (ht_small.const_mul_left c₀⁻¹).congr' hback EventuallyEq.rfl

theorem secondHistoryWidth_conditional
    (hSupport : L231.entrySupport_subset_closedSingularSet_type)
    (hWidths : L232.positiveWidthsZeroInfimum_type)
    (hLift : LLiftImage.liftImage_regular_type) :
    Specs.YeChenExp.LSecondWidth.secondHistoryWidth_type := by
  refine secondWidth_of_rows (.inl hSupport) (width_rows_of_infimum ?_) hLift
  intro c Γ E μ U r α ν reg boundary scale source radius law m w x mark
  obtain ⟨hz, hp, hi, hlast⟩ := hWidths reg boundary scale source radius law m mark
  exact ⟨hz, hp, hi, fun i he => (hlast i he).1⟩

theorem _root_.«YeChenExp».«secondHistoryWidth» : _root_.«Specs».«YeChenExp».«LSecondWidth».«secondHistoryWidth_type» :=
  secondWidth_of_rows (.inr outsideWidth)
    (width_rows_at_entry source_matching_pair) liftImage_regular

end YeChenExp

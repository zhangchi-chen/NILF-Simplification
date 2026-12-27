import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LThreshold
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LEntryBounds
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LMarkedBranches
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MRescale
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Algebra.Order.Field

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LInfimum
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LSeparated
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LSmallCrossing
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LSmallReturns
open Filter Function Set MeasureTheory
open scoped ENNReal Topology BigOperators

namespace YeChenExp

open Specs.YeChenExp
open Specs.YeChenExp.LThreshold Specs.YeChenExp.LSeparated
open Specs.YeChenExp.LInfimum Specs.YeChenExp.LSmallCrossing Specs.YeChenExp.LSmallReturns
open Specs.YeChenExp.CPuzzleDef Specs.YeChenExp.CWidthDef Specs.YeChenExp.CHeightDef
open Specs.YeChenExp.CInverse Specs.YeChenExp.LEntries Specs.YeChenExp.Limits
open Specs.YeChenExp.LMarkedBranches Specs.YeChenExp.Scales
open private first_entry_estimates from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.L231
open private no_effective_coincidence from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LSeparated
open private EffectiveWidthRows width_rows_at_entry from
  MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LInfimum
open private return_pair_lim return_diagonal width_rows_of_infimum smallReturns_of_rows from
  MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LSmallReturns
open private effectiveTime_of_eventually_le from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.M151
private theorem liftInner {U V : FreeUltrafilter} {P : ℕ → Prop}
    (h : ∀ᶠ n in freeFilter U, P n) :
    ∀ᶠ p in jointFilter (freeFilter V) (freeFilter U), P p.2 :=
  eventually_curry_iff.mpr (Eventually.of_forall fun _ => h)

private theorem real_zero_of_bounds {ι : Type*} {F : Filter ι} {g : ι → ℝ}
    (hn : ∀ᶠ p in F, 0 ≤ g p)
    (hb : ∀ ε > 0, ∀ᶠ p in F, g p < ε) :
    Tendsto g F (𝓝 0) :=
  tendsto_order.2 ⟨fun _ h => hn.mono fun _ hp => h.trans_le hp, hb⟩

open private relative_width_antitone from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.L191
open private relativeWidth_nonneg from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CLocalWidth
open private lagPoint_truncate relativeWidth_truncate from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LSmallCrossing

-- The two stages are kept separate so the scale-selection argument uses
-- only the marked-history estimates and the exact crossing interface.
private theorem threshold_before_crossing
    (rows : EffectiveWidthRows)
    (window : smallReturns_type ∨ smallCrossing_type)
    {c : ℂ} {Γ E : Set ℂ} {μ : ℂ → ℂ} {U : FreeUltrafilter}
    {r : ℕ → ℝ} {α : ℝ} {ν : ProbabilityMeasure ℂ}
    (reg : MRegime.MRegime c μ) (boundary : PuzzleBoundary c Γ) (scale : IsScale U r)
    (source : FirstEntrySource c Γ μ E) (radius : IsEntryRadius c U r α)
    (distribution : IsEntryDistributionLimit c U r α E ν)
    (m : ℕ) {w : ℂ} {x : ℕ → ℂ} (marked : IsMarkedEntrySequence c U r α E ν w x)
    (V : FreeUltrafilter) (l : ℕ × ℕ → ℕ) :
    let F := jointFilter (freeFilter V) (freeFilter U)
    let Q n := orbitFirstEntryTime c r α n (x n)
    let W n := relativeWidth c Γ (x n) (Q n) m
    let Δ n j := ‖rescaledLagPoint c (x n) (r n) (Q n) j - rescaledFirstEntry c r α n (x n)‖
    let e (p : ℕ × ℕ) := W p.2 (l p)
    let eStar h := limUnder (freeFilter U) (fun n => (e (h, n) : EReal))
    (∀ h, (fun n => l (h, n)) ∈ effectiveTimes c U r ∧
      ∀ᶠ n in freeFilter U, 1 ≤ l (h, n) ∧ l (h, n) ≤ Q n) →
    Tendsto (fun p => Δ p.2 (l p)) F (𝓝 0) →
    (∀ i ∈ effectiveTimes c U r, ∀ᶠ p in F, i p.2 < l p) ∧
    Tendsto (fun p => (Exp.b c (l p)).toReal / r p.2) F (𝓝 0) ∧
    Tendsto e F (𝓝 0) ∧
    (∀ h, 0 < eStar h ∧
      Tendsto (fun n => (e (h,n) : EReal)) (freeFilter U) (𝓝 (eStar h))) ∧
    (∀ᶠ h in freeFilter V, eStar h < ⊤) ∧
    Tendsto (fun p => W p.2 (Q p.2) / e p) F (𝓝 0) := by
  intro F Q W Δ e eStar hrow hΔ
  have : NeBot (freeFilter U) := U.1.neBot
  have : NeBot (freeFilter V) := V.1.neBot
  have hlag : ∀ᶠ p in F, 1 ≤ l p ∧ l p ≤ Q p.2 :=
    eventually_curry_iff.mpr (Eventually.of_forall fun h => (hrow h).2)
  have hpass (i : ℕ → ℕ) (hi : i ∈ effectiveTimes c U r) :
      ∀ᶠ p in F, i p.2 < l p := by
    -- A failed crossing yields one effective diagonal of positive lags.
    by_contra hfail
    have hle : ∀ᶠ p in F, l p ≤ i p.2 := by
      have hEq : (jointUltrafilter V.1 U.1).toFilter = F := jointUltrafilter_toFilter V.1 U.1
      rw [← hEq] at hfail ⊢
      exact (Ultrafilter.eventually_not.mpr hfail).mono fun _ h => le_of_not_gt h
    let b (p : ℕ × ℕ) := rescaledLagPoint c (x p.2) (r p.2) (Q p.2) (l p)
    let a (p : ℕ × ℕ) := rescaledFirstEntry c r α p.2 (x p.2)
    have ha : Tendsto a F (𝓝 w) := return_pair_lim (V := V) (U := U) marked.2.2
    have hd : Tendsto (fun p => b p - a p) F (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr hΔ
    have hb : Tendsto b F (𝓝 w) := by
      simpa only [sub_add_cancel, zero_add] using hd.add ha
    obtain ⟨k, hk, hbk⟩ := return_diagonal (V := V) (U := U)
      (hle.and hlag) hb
    let j n := l (k n, n)
    have hj : j ∈ effectiveTimes c U r :=
      effectiveTime_of_eventually_le hi (hk.mono fun _ h => h.1)
    have returns : smallReturns_type :=
      by
        rcases window with h | h
        · exact h
        · exact smallReturns_of_rows rows h
    exact no_effective_coincidence (.inr returns) reg boundary scale source radius distribution
      m marked j hj (hk.mono fun _ h => h.2.1) hbk
  have hb : Tendsto (fun p : ℕ × ℕ => (Exp.b c (l p)).toReal / r p.2) F (𝓝 0) := by
    refine real_zero_of_bounds (Eventually.of_forall fun p =>
      div_nonneg ENNReal.toReal_nonneg (scale.1 p.2).le) fun ε hε => ?_
    let i := cutoffTime c r ε
    have hi : i ∈ effectiveTimes c U r := ⟨ε, hε, Eventually.of_forall fun n =>
      (cutoffTime_isGreatest c r ε n reg.2 (scale.1 n) hε).1⟩
    filter_upwards [hpass i hi] with p hp
    apply (div_lt_iff₀ (scale.1 p.2)).2
    have hlt : Exp.b c (l p) < ENNReal.ofReal (ε * r p.2) :=
      lt_of_not_ge fun hn => hp.not_ge ((le_cutoffTime_iff c r ε p.2 (l p)
        reg.2 (scale.1 p.2) hε).2 hn)
    simpa [ENNReal.toReal_ofReal (mul_nonneg hε.le (scale.1 p.2).le)] using
      ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hlt
  obtain ⟨lower, upper⟩ := rows reg boundary scale source radius distribution m marked
  have hδ (h : ℕ) : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in freeFilter U, δ < e (h,n) :=
    lower (fun n => l (h,n)) (hrow h)
  have he : Tendsto e F (𝓝 0) := by
    refine real_zero_of_bounds (Eventually.of_forall fun p => relativeWidth_nonneg c Γ _ _ m _) fun ε hε => ?_
    obtain ⟨i, hi, hu⟩ := upper ε hε
    filter_upwards [hpass i hi, liftInner (V := V) hu] with p hp hw
    exact (relative_width_antitone c Γ _ _ m hp.le).trans_lt hw.2.2
  have hstar (h : ℕ) : 0 < eStar h ∧
      Tendsto (fun n => (e (h,n) : EReal)) (freeFilter U) (𝓝 (eStar h)) := by
    obtain ⟨δ, hd, hd'⟩ := hδ h
    let A := U.1.map (fun n => (e (h,n) : EReal))
    have ht : Tendsto (fun n => (e (h,n) : EReal)) (freeFilter U) (𝓝 (eStar h)) :=
      tendsto_nhds_limUnder ⟨A.lim, A.le_nhds_lim⟩
    exact ⟨(EReal.coe_pos.mpr hd).trans_le
      (ge_of_tendsto ht (hd'.mono fun _ h => EReal.coe_le_coe_iff.mpr h.le)), ht⟩
  have hfinite : ∀ᶠ h in freeFilter V, eStar h < ⊤ := by
    have hone := eventually_curry_iff.mp (he.eventually_lt_const zero_lt_one)
    filter_upwards [hone] with h hh
    apply lt_of_le_of_lt _ (EReal.coe_lt_top (1 : ℝ))
    apply le_of_tendsto (hstar h).2
    exact hh.mono fun n hn => EReal.coe_le_coe_iff.mpr hn.le
  have hratioW : Tendsto (fun p => W p.2 (Q p.2) / e p) F (𝓝 0) := by
    have hn : ∀ᶠ p in F, 0 ≤ W p.2 (Q p.2) / e p :=
      Eventually.of_forall fun p => div_nonneg (relativeWidth_nonneg c Γ _ _ m _) (relativeWidth_nonneg c Γ _ _ m _)
    refine real_zero_of_bounds hn fun ε hε => eventually_curry_iff.mpr ?_
    apply Eventually.of_forall
    intro h
    obtain ⟨δ, hp, hlower⟩ := hδ h
    obtain ⟨i, _, hupper⟩ := upper (ε * δ) (mul_pos hε hp)
    filter_upwards [hlower, hupper] with n hd hn
    have hsmall : W n (Q n) < ε * δ :=
      (relative_width_antitone c Γ _ _ m hn.2.1).trans_lt hn.2.2
    exact (div_lt_iff₀ (hp.trans hd)).mpr
      (hsmall.trans (mul_lt_mul_of_pos_left hd hε))
  exact ⟨hpass, hb, he, hstar, hfinite, hratioW⟩

private theorem threshold_of_width_rows
    (rows : EffectiveWidthRows) (crossing : smallCrossing_type)
    (window : smallReturns_type ∨ smallCrossing_type) :
    closestReturnThreshold_type := by
  intro c Γ E μ U r α ν reg boundary scale source radius distribution m w x marked V l u
    F Q W Δ e eStar hrow hΔ hu
  obtain ⟨hpass, hb, he, hstar, hfinite, hratioW⟩ :=
    threshold_before_crossing rows window reg boundary scale source radius
      distribution m marked V l (fun h => ⟨(hrow h).1,
        (hrow h).2.mono fun _ hp => ⟨hp.1, hp.2.1⟩⟩) hΔ
  have hlag : ∀ᶠ p in F, 1 ≤ l p ∧ l p ≤ Q p.2 :=
    eventually_curry_iff.mpr (Eventually.of_forall fun h =>
      (hrow h).2.mono fun _ hp => ⟨hp.1, hp.2.1⟩)
  have hepos : ∀ᶠ p in F, 0 < e p := eventually_curry_iff.mpr
    (Eventually.of_forall fun h => ((hstar h).2.eventually_const_lt (hstar h).1).mono
      fun n hn => by exact_mod_cast hn)
  let v (p : ℕ × ℕ) := e p + e p
  have hvz : Tendsto v F (𝓝 0) := by
    change Tendsto e F (𝓝 0) at he
    simpa only [zero_add] using he.add he
  have hα : 0 < α := zero_lt_one.trans radius.1.1
  have hentry := firstEntryTime (U := U) source scale radius
  have hpre := (first_entry_estimates boundary.1 source scale radius m marked.2.1).2.2
  let fpair : ℕ × ℕ → ℕ := Nat.pairEquiv
  let q (k : ℕ) := l (Nat.unpair k)
  let z (k : ℕ) := CPuzzleDef.lagPoint c (x (Nat.unpair k).2) (Q (Nat.unpair k).2) (q k)
  let v' (k : ℕ) := v (Nat.unpair k)
  let J := historyFilter U (some V)
  let R (k : ℕ) := r (Nat.unpair k).2
  have hmap : Tendsto fpair F J := le_rfl
  have hpair (p : ℕ × ℕ) : Nat.unpair (fpair p) = p :=
    Nat.pairEquiv.symm_apply_apply p
  have hunpack {P : ℕ → Prop} (h : ∀ᶠ k in J, P k) : ∀ᶠ p in F, P (fpair p) :=
    hmap.eventually h
  have hadm : ∀ᶠ k in J, 1 ≤ q k ∧ PuzzleAdmissible c Γ (z k) (q k) m ∧
      0 < v' k ∧ CWidthDef.relativeWidth c Γ (z k) (q k) m (q k) < v' k ∧
      ∀ j, 1 ≤ j → j ≤ q k → α * R k ≤ ‖CPuzzleDef.lagPoint c (z k) (q k) j‖ := by
    change ∀ᶠ k in map fpair F, _
    rw [eventually_map]
    filter_upwards [hlag, hepos, liftInner (V := V) hpre] with p hl hpe hprev
    simp only [q, z, v', R, hpair]
    refine ⟨hl.1, ?_, add_pos hpe hpe, ?_, ?_⟩
    · intro j hj
      change PuzzlePieceDefined c Γ (m + j) (CPuzzleDef.lagPoint c (CPuzzleDef.lagPoint c (x p.2) (Q p.2) (l p)) (l p) j)
      rw [lagPoint_truncate c _ hl.2 hj]
      exact hprev.2.1 j (hj.trans hl.2)
    · rw [relativeWidth_truncate (m := m) c Γ _ hl.2]
      exact lt_add_of_pos_right _ hpe
    · intro j hj hjl
      rw [lagPoint_truncate c _ hl.2 hjl]
      exact hprev.2.2 j hj (hjl.trans hl.2)
  have hz : Tendsto (fun k => lagPoint c (z k) (q k) 0 / (R k : ℂ)) J (𝓝 w) := by
    change Tendsto _ (map fpair F) _
    rw [tendsto_map'_iff]
    have hsnd : Tendsto (Prod.snd : ℕ × ℕ → ℕ) F (freeFilter U) := by
      intro A hA
      exact liftInner (V := V) (P := fun n => n ∈ A) hA
    refine (marked.2.2.comp hsnd).congr' ?_
    filter_upwards [hlag] with p hl
    simp only [z, q, R, Function.comp_apply, hpair, lagPoint_truncate c _ hl.2 (Nat.zero_le _)]
    exact (rescaledLagPoint_firstEntry c r α p.2 (x p.2)).symm
  have hv' : Tendsto v' J (𝓝 0) := by
    change Tendsto _ (map fpair F) _
    rw [tendsto_map'_iff]
    simpa only [Function.comp_def, v', hpair] using hvz
  obtain ⟨_, _, p0, a0, t0, K, d, _, hd, hband, _, _, _, _, _, _, h, I, D,
    hshift, _, hmaps⟩ :=
    crossing reg boundary scale source radius distribution w marked.1 (some V) m α z q v'
      hα hadm hz hv'
  let H (k : ℕ) := affineInverseBranch (relativeTerminalInv (lagPoint c (z k) (q k) 0)) (h k (D k))
  have hnorm := (((hmaps 1 zero_lt_one).1).tendsto_at
    (show (0 : ℂ) ∈ Metric.closedBall 0 (d / max 1 1) from
      Metric.mem_closedBall_self (by positivity))).norm
  have hH : Tendsto (fun k => ‖H k 0‖ / v' k) J (𝓝 0) := by
    have hpos := hadm.mono fun _ hk => hk.2.2.1
    have hc : (fun k => ‖H k 0 / ((v' k : ℝ) : ℂ)‖) =ᶠ[J] fun k => ‖H k 0‖ / v' k := by
      filter_upwards [hpos] with k hk
      simp [abs_of_pos hk]
    apply (Tendsto.congr' hc)
    simpa only [one_mul, mul_zero, id_eq, norm_zero] using hnorm
  let s (p : ℕ × ℕ) := ‖H (fpair p) 0‖ / v p
  have hs : Tendsto s F (𝓝 0) := by
    simpa only [Function.comp_def, v', hpair, s] using hH.comp hmap
  have hreturn : ∀ᶠ p in F, u p ≤ α * (v p * s p) := by
    filter_upwards [hunpack hband, hunpack hshift, hlag, hu, hepos] with p hbn hsh hl hup hp
    let k := fpair p
    rcases hsh with ⟨_, hinverse, _, _, hID, _, _, hDpos, _, _, _⟩
    have hIDle := (Finset.mem_Icc.mp hID).2
    have hDle : D k ≤ t0 k :=
      (Nat.le_add_left (D (fpair p)) (I (fpair p))).trans hIDle
    have hDlt : D k < l p := by
      have ht : t0 k < q k := hbn.2.2.2.1
      simpa only [q, k, hpair] using hDle.trans_lt ht
    have hmark := (hinverse (D k) hDle).2.1
    have hmark' : h k (D k) 0 = lagPoint c (x p.2) (Q p.2) (D k) := by
      simpa only [z, q, k, hpair, lagPoint_truncate c _ hl.2 (hDlt.le)] using hmark
    let y := lagPoint c (x p.2) (Q p.2) 0
    have hter : lagPoint c (z k) (q k) 0 = y := by
      simp only [z, q, k, hpair, lagPoint_truncate c _ hl.2 (Nat.zero_le _), y]
    have hQpos := (hentry p.2 (x p.2) (marked.2.1 p.2)).1
    have hy : y ≠ 0 := by
      change (Exp.f c)^[Q p.2 - 0] (x p.2) ≠ 0
      rw [Nat.sub_zero, show Q p.2 = (Q p.2 - 1) + 1 by omega, Function.iterate_succ_apply']
      exact f_ne_zero boundary.1 _
    have hra : (r p.2 : ℂ) ≠ 0 := by exact_mod_cast (scale.1 p.2).ne'
    have hnormEq : Δ p.2 (D k) = ‖y / (r p.2 : ℂ)‖ * ‖H k 0‖ := by
      change ‖rescaledLagPoint c (x p.2) (r p.2) (Q p.2) (D k) -
        rescaledFirstEntry c r α p.2 (x p.2)‖ =
          ‖y / (r p.2 : ℂ)‖ * ‖(h k (D k) 0 - lagPoint c (z k) (q k) 0) /
            lagPoint c (z k) (q k) 0‖
      rw [hmark', hter, ← norm_mul]
      congr 1
      rw [← rescaledLagPoint_firstEntry c r α p.2 (x p.2)]
      unfold rescaledLagPoint
      change _ / (r p.2 : ℂ) - y / (r p.2 : ℂ) =
        y / (r p.2 : ℂ) * ((_ - y) / y)
      field_simp
    have hna : ‖y / (r p.2 : ℂ)‖ ≤ α := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (scale.1 p.2)]
      exact (div_le_iff₀ (scale.1 p.2)).mpr
        (by change ‖(Exp.f c)^[Q p.2 - 0] (x p.2)‖ ≤ α * r p.2
            rw [Nat.sub_zero]
            exact (hentry p.2 (x p.2) (marked.2.1 p.2)).2.1)
    have hvp : 0 < v p := add_pos hp hp
    calc
      u p ≤ Δ p.2 (D k) := hup.2.2 _ hDpos hDlt
      _ = ‖y / (r p.2 : ℂ)‖ * ‖H k 0‖ := hnormEq
      _ ≤ α * ‖H k 0‖ := mul_le_mul_of_nonneg_right hna (norm_nonneg _)
      _ = α * (v p * s p) := by dsimp [s, k]; rw [mul_div_cancel₀ _ hvp.ne']
  have huz : Tendsto u F (𝓝 0) :=
    squeeze_zero' (hu.mono fun _ hp => hp.1.le) hreturn
      (by simpa only [mul_zero] using (hvz.mul hs).const_mul α)
  refine ⟨hpass, hb, he, hstar, hfinite, hratioW, huz, ?_⟩
  have hlim : Tendsto (fun p => 2 * (α * s p)) F (𝓝 0) := by
    simpa only [mul_zero] using (hs.const_mul α).const_mul (2 : ℝ)
  refine squeeze_zero' ((hu.and hepos).mono fun _ h => div_nonneg h.1.1.le h.2.le) ?_ hlim
  filter_upwards [hreturn, hepos] with p hp hep
  apply (div_le_iff₀ hep).mpr
  exact hp.trans_eq (by dsimp [v]; ring)

theorem closestReturnThreshold_conditional
    (infimum : markedWidthInfimum_type)
    (_separated : effectiveReturnDistancesSeparated_type)
    (crossing : smallCrossing_type)
    (returns : smallReturns_type) :
    closestReturnThreshold_type :=
  threshold_of_width_rows (width_rows_of_infimum infimum) crossing (.inl returns)

theorem closestReturnThreshold : closestReturnThreshold_type :=
  threshold_of_width_rows (width_rows_at_entry source_matching_pair) smallCrossing
    (.inr smallCrossing)

end YeChenExp

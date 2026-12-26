import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CPropagate
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.L233
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LRecordZeros
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch09.Rouche
import Mathlib.Analysis.Complex.LocallyUniformLimit

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LRecordZeros
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LThreshold
noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology

namespace YeChenExp

open Specs.YeChenExp
open Base CPuzzleDef CWidthDef LEntries LMarkedBranches Limits Scales LRecordCommute
open LRecordZeros

private theorem record_mark {c x : ℂ} {Γ : Set ℂ} {q m j : ℕ} {r e : ℝ}
    {ρ : ℕ → ℝ} {h : ℕ → ℂ → ℂ}
    (hh : IsRelativeBranchHistory c Γ x q m ρ h) (hr : r ≠ 0) (he : 0 < e)
    (hj : 1 ≤ j) (hjq : j ≤ q) :
    let a := rescaledLagPoint c x r q 0
    let G := recordInverse r e a h j
    ‖G 0‖ = ‖rescaledLagPoint c x r q j - a‖ / e ∧
      recordForward c r e a j (G 0) = 0 := by
  let a := rescaledLagPoint c x r q 0
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have heC : (e : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr he.ne'
  have ha : a ≠ 0 := div_ne_zero hh.2.1 hrC
  have hmark := (hh.2.2.2 j hj hjq).2.1
  have hG : recordInverse r e a h j 0 = (rescaledLagPoint c x r q j - a) / (e : ℂ) := by
    simp [recordInverse, LMarkedBranches.rescaledHistoryBranch, Nat.ne_of_gt hj, ha, hmark,
      LMarkedBranches.rescaledLagPoint]
  dsimp only
  rw [hG]
  refine ⟨by rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos he], ?_⟩
  have hcoord : a + (e : ℂ) * ((rescaledLagPoint c x r q j - a) / (e : ℂ)) =
      rescaledLagPoint c x r q j := by
    rw [mul_div_cancel₀ _ heC]
    abel
  rw [recordForward, hcoord]
  change ((Exp.f c)^[j] ((r : ℂ) * (lagPoint c x q j / (r : ℂ))) / (r : ℂ) - a) /
    (e : ℂ) = 0
  rw [mul_div_cancel₀ _ hrC]
  have hlag : (Exp.f c)^[j] (lagPoint c x q j) = lagPoint c x q 0 := by
    simp only [CPuzzleDef.lagPoint, Nat.sub_zero]
    rw [← Function.iterate_add_apply, Nat.add_sub_of_le hjq]
  rw [hlag]
  exact div_eq_zero_iff.mpr (Or.inl (sub_self _))

open private near_identity_disk_coverage from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CPropagate

private theorem forward_limit_of_inverse {F : Filter (ℕ × ℕ)} {R : ℝ}
    {G A : (ℕ × ℕ) → ℂ → ℂ} (hR : 0 < R)
    (hG : CompactConvergesOn F (fun _ => disk 0 R) (disk 0 R) G id)
    (hinv : ∀ᶠ p in F, D12Complex.HolomorphicOn (disk 0 R) (G p) ∧
      EqOn (A p ∘ G p) id (disk 0 R)) :
    CompactConvergesOn F (fun _ => disk 0 (R / 4)) (disk 0 (R / 4)) A id := by
  classical
  intro K hK hKs
  refine ⟨Eventually.of_forall fun _ => hKs, Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  intro ε hε
  have hsub : closedBall (0 : ℂ) (R / 2) ⊆ disk 0 R :=
    closedBall_subset_ball (half_lt_self hR)
  have hb := Metric.tendstoUniformlyOn_iff.mp
    (hG (isCompact_closedBall 0 (R / 2)) hsub).2 (min ε (R / 2 / 100))
      (lt_min hε (by positivity))
  filter_upwards [hinv, hb] with p hp he w hw
  have hs : ball (0 : ℂ) (R / 2) ⊆ disk 0 R := ball_subset_closedBall.trans hsub
  have hd : DifferentiableOn ℂ (G p) (ball 0 (R / 2)) :=
    fun z hz => (hp.1.2 z (hs hz)).differentiableWithinAt
  have hi : LeftInvOn (A p) (G p) (ball 0 (R / 2)) := fun _ hz => hp.2 (hs hz)
  have hc := near_identity_disk_coverage (half_pos hR) (hd.analyticOnNhd isOpen_ball)
    hi.injOn (fun z hz => by
      rw [← dist_eq_norm, dist_comm]
      exact (he z (ball_subset_closedBall hz)).le.trans (min_le_right _ _))
  obtain ⟨z, hz, rfl⟩ := hc (ball_subset_ball (show R / 4 ≤ 7 * (R / 2) / 8 by linarith)
    (hKs hw))
  rw [id_eq, hi hz, dist_comm]
  exact (he z (ball_subset_closedBall hz)).trans_le (min_le_left _ _)

theorem closestReturnWidth_conditional
    (zeroControl : closestReturnZeroControl_type)
    (threshold : LThreshold.closestReturnThreshold_type) :
    L233.closestReturnWidth_type := by
  intro c Γ E μ U r α ν hreg hΓ hr hsource hα hν m w x hx V l u
  dsimp only
  intro hrecords hΔ hu
  let F := jointFilter (freeFilter V) (freeFilter U)
  let Q n := orbitFirstEntryTime c r α n (x n)
  let a n := rescaledFirstEntry c r α n (x n)
  let Δ n j := ‖rescaledLagPoint c (x n) (r n) (Q n) j - a n‖
  let e (p : ℕ × ℕ) := relativeWidth c Γ (x p.2) (Q p.2) m (l p)
  obtain ⟨_, hb, he, _, _, _, _, hue⟩ :=
    threshold hreg hΓ hr hsource hα hν m hx V l u hrecords hΔ hu
  refine ⟨hb, he, hue, ?_⟩
  obtain ⟨ρ, h, d, R, s, M, g, hs, hsR, hM, hh, hdomains, _, _,
      hG, hGd, _, _, hzeros⟩ :=
    zeroControl hreg hΓ hr hsource hα hν m hx V l u hrecords hΔ hu
  let G (p : ℕ × ℕ) := recordInverse (r p.2) (e p) (a p.2) (h p.2)
  let A (p : ℕ × ℕ) := recordForward c (r p.2) (e p) (a p.2)
  have hR : 0 < R := hs.trans_le hsR
  have hg : EqOn g id (disk 0 R) := by
    by_contra hne
    obtain ⟨t, N, Z, H, ht, _, _, _, _, hfactor, _, hH⟩ := hzeros hne
    obtain ⟨_, K, _, hK, hk⟩ := koebe_twoPoint (1 / 2) (by norm_num) (by norm_num)
    let C := K * M + 2
    have hC : 0 < C := by dsimp only [C]; positivity
    have hbound := Metric.tendstoUniformlyOn_iff.mp hH (1 / C) (by positivity)
    have hmark :
        ∀ᶠ p in F, ‖G p (l p) 0‖ < ‖G p (d p) 0‖ ∧ A p (d p) (G p (d p) 0) = 0 := by
      have hhF : ∀ᶠ p in F, IsRelativeBranchHistory c Γ (x p.2) (Q p.2) m (ρ p.2) (h p.2) :=
        eventually_curry_iff.mpr (Eventually.of_forall fun _ => hh)
      have hlF : ∀ᶠ p in F, 1 ≤ l p ∧ l p ≤ Q p.2 ∧
          ∀ j, 1 ≤ j → j < l p → Δ p.2 (l p) < Δ p.2 j :=
        eventually_curry_iff.mpr (Eventually.of_forall fun h => (hrecords h).2)
      filter_upwards [hhF, hlF, hdomains] with p hp hl hd
      have ha : a p.2 = rescaledLagPoint c (x p.2) (r p.2) (Q p.2) 0 := by
        simp only [a, Q, LMarkedBranches.rescaledLagPoint, CPuzzleDef.lagPoint,
          LEntries.rescaledFirstEntry, Nat.sub_zero]
      have hml := record_mark (e := e p) hp (hr.1 p.2).ne' hd.1 hl.1 hl.2.1
      have hmd := record_mark (e := e p) hp (hr.1 p.2).ne' hd.1 hd.2.1
        (hd.2.2.1.le.trans hl.2.1)
      have hml' : ‖G p (l p) 0‖ = Δ p.2 (l p) / e p := by
        simpa only [G, Δ, ha] using hml.1
      have hmd' : ‖G p (d p) 0‖ = Δ p.2 (d p) / e p := by
        simpa only [G, Δ, ha] using hmd.1
      exact ⟨by rw [hml', hmd']; exact div_lt_div_of_pos_right (hl.2.2 _ hd.2.1 hd.2.2.1) hd.1,
        by simpa only [A, G, ha] using hmd.2⟩
    have h0s : (0 : ℂ) ∈ disk 0 s := mem_ball_self hs
    have hv : Tendsto (fun p => G p (d p) 0) F (𝓝 0) := by
      have hc := (hGd isCompact_singleton (singleton_subset_iff.mpr h0s)).2.tendsto_at
        (mem_singleton (0 : ℂ))
      exact hc
    have hf : ∀ᶠ p in F, False := by
      filter_upwards [hmark, hdomains, hbound, hfactor,
        hv.eventually (closedBall_mem_nhds _ (lt_min ht (half_pos hR)))] with p hp hd hb hfac hvp
      let v := G p (d p) 0
      have hm : ‖G p (l p) 0‖ < ‖v‖ := hp.1
      have hn : 0 < ‖v‖ := (norm_nonneg _).trans_lt hm
      have hvt : v ∈ closedBall (0 : ℂ) t := closedBall_subset_closedBall (min_le_left _ _) hvp
      have hvR : v ∈ closedBall (0 : ℂ) ((1 / 2) * R) := by
        rw [show (1 / 2 : ℝ) * R = R / 2 by ring]
        exact closedBall_subset_closedBall (min_le_right _ _) hvp
      have hq := (hk (G p (l p)) 0 R hR hd.2.2.2.1 0
        (mem_closedBall_self (by positivity)) v hvR).2 (Ne.symm (norm_pos_iff.mp hn))
      rw [sub_zero, norm_div] at hq
      have hl : ‖G p (l p) v - G p (l p) 0‖ ≤ K * M * ‖v‖ :=
        ((div_le_iff₀ hn).mp hq.2).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hd.2.2.2.2.1 hK.le) hn.le)
      have he : ‖G p (l p) v - v‖ ≤ C * ‖v‖ := by
        dsimp only [C]
        linarith only [hl, hm, norm_sub_le_norm_sub_add_norm_sub
          (G p (l p) v) (G p (l p) 0) v, norm_sub_le (G p (l p) 0) v]
      have heq := hfac.2.2.2.2.2 v hvt
      change H p v * (G p (l p) v - v) = A p (d p) v - v at heq
      have hav : A p (d p) v = 0 := hp.2
      rw [hav, zero_sub] at heq
      have hs' : ‖H p v‖ < 1 / C := by simpa only [dist_zero_left] using hb v hvt
      have bad := (mul_le_mul_of_nonneg_left he (norm_nonneg (H p v))).trans_lt
        (mul_lt_mul_of_pos_right hs' (mul_pos hC hn))
      rw [← norm_mul, heq, norm_neg, ← mul_assoc, one_div, inv_mul_cancel₀ hC.ne', one_mul] at bad
      exact lt_irrefl _ bad
    have : (freeFilter U).NeBot := U.1.neBot
    have : (freeFilter V).NeBot := V.1.neBot
    obtain ⟨_, hn⟩ := (eventually_curry_iff.mp hf).exists
    exact hn.exists.elim fun _ h => h
  have hGid : CompactConvergesOn F (fun _ => disk 0 R) (disk 0 R) (fun p => G p (l p)) id := by
    intro K hK hsub
    exact ⟨Eventually.of_forall fun _ => hsub, (hG hK hsub).2.congr_right fun z hz => hg (hsub hz)⟩
  have hAl := forward_limit_of_inverse hR hGid
    (hdomains.mono fun _ hp => ⟨hp.2.2.2.1.1, hp.2.2.2.2.2⟩)
  have hsub : disk (0 : ℂ) (R / 4) ⊆ disk 0 R := ball_subset_ball (by linarith)
  refine ⟨ρ, h, R / 4, by positivity, hh, ?_, ?_, hAl⟩
  · filter_upwards [hdomains] with p hp
    exact ⟨hp.1, ⟨⟨isOpen_ball, fun z hz => hp.2.2.2.1.1.2 z (hsub hz)⟩,
      hp.2.2.2.1.2.mono hsub⟩, hp.2.2.2.2.2.mono hsub⟩
  · intro K hK hKs
    exact ⟨Eventually.of_forall fun _ => hKs, (hGid hK (hKs.trans hsub)).2⟩

end YeChenExp

theorem _root_.«YeChenExp».«closestReturnWidth» : _root_.«Specs».«YeChenExp».«L233».«closestReturnWidth_type» :=
  @_root_.«YeChenExp».«closestReturnWidth_conditional» (@_root_.«YeChenExp».«closestReturnZeroControl») (@_root_.«YeChenExp».«closestReturnThreshold»)

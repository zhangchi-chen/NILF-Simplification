import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LRecordZeros
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Dynamics.PeriodicPts.Lemmas
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch09.Rouche

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LRecordCommute
noncomputable section

open Filter Function Metric Set
open scoped Topology BigOperators

namespace YeChenExp

open Specs.YeChenExp
open LRecordCommute LRecordZeros Limits

private theorem smallDisplacement_fixes_finset {A : ℂ → ℂ} {Z : Finset ℂ} {N : ℕ}
    (hcard : Z.card = N) (hn : 0 < N)
    (hmaps : ∀ z ∈ Z, A z ∈ Z)
    (hclose : ∀ x ∈ Z, ∀ y ∈ Z,
      ‖(A y - y) - (A x - x)‖ ≤ (1 / (N : ℝ)) * ‖y - x‖) :
    ∀ z ∈ Z, A z = z := by
  classical
  obtain ⟨x, hx, hmax⟩ := Z.exists_max_image (fun z => ‖A z - z‖)
    (Finset.card_pos.mp (hcard ▸ hn))
  let M := ‖A x - x‖
  let p (i : ℕ) := A^[i] x
  have hp0 : p 0 = x := rfl
  have hpS (i : ℕ) : p (i + 1) = A (p i) := iterate_succ_apply' _ _ _
  have hpZ (i : ℕ) : p i ∈ Z := by
    induction i with
    | zero => exact hx
    | succ i ih =>
      rw [hpS]
      exact hmaps _ ih
  have hlen (i : ℕ) : ‖p i - x‖ ≤ (i : ℝ) * M := by
    induction i with
    | zero => simp [hp0]
    | succ i ih =>
      calc
        ‖p (i + 1) - x‖ ≤ ‖p (i + 1) - p i‖ + ‖p i - x‖ := norm_sub_le_norm_sub_add_norm_sub ..
        _ ≤ M + (i : ℝ) * M := add_le_add (by rw [hpS]; exact hmax _ (hpZ i)) ih
        _ = (↑(i + 1) : ℝ) * M := by push_cast; ring
  intro z hz
  by_contra hne
  let d := A x - x
  have hd : 0 < ‖d‖ := (norm_pos_iff.mpr (sub_ne_zero.mpr hne)).trans_le (hmax z hz)
  have hs : StrictMono (fun i : Fin (N + 1) => (p i.val / d).re) := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    have he : ‖((p (i.val + 1) - p i.val) - d) / d‖ < 1 := by
      rw [norm_div, div_lt_one hd, hpS]
      refine (hclose x hx _ (hpZ i.val)).trans_lt ?_
      rw [one_div, inv_mul_lt_iff₀ (by positivity)]
      exact (hlen i.val).trans_lt (mul_lt_mul_of_pos_right (by exact_mod_cast i.isLt) hd)
    have hr := (abs_lt.mp ((Complex.abs_re_le_norm _).trans_lt he)).1
    rw [sub_div, sub_div, div_self (norm_pos_iff.mp hd), Complex.sub_re,
      Complex.sub_re, Complex.one_re] at hr
    change (p i.val / d).re < (p (i.val + 1) / d).re
    linarith
  have hc := Fintype.card_le_of_injective
    (fun i : Fin (N + 1) => (⟨p i.val, hpZ _⟩ : Z))
    (fun i j e => hs.injective (congrArg (fun y : Z => ((y : ℂ) / d).re) e))
  simp [Fintype.card_coe, hcard] at hc

private theorem differentiableAt_recordForward (c : ℂ) (r e : ℝ) (a : ℂ) (j : ℕ) (z : ℂ) :
    DifferentiableAt ℂ (recordForward c r e a j) z := by
  have hf : Differentiable ℂ (Exp.f c) := by unfold Exp.f; fun_prop
  unfold recordForward Scales.rescaledIterate
  exact (((hf.iterate j).differentiableAt.comp _ (by fun_prop)).div_const _ |>.sub_const _).div_const _

private theorem deriv_recordForward (c : ℂ) (r e : ℝ) (a : ℂ) (j : ℕ) (z : ℂ)
    (hr : r ≠ 0) (he : e ≠ 0) :
    deriv (recordForward c r e a j) z =
      Exp.multiplier c j ((r : ℂ) * (a + (e : ℂ) * z)) := by
  have hf : Differentiable ℂ (Exp.f c) := by unfold Exp.f; fun_prop
  have hlin : HasDerivAt (fun w : ℂ => (r : ℂ) * (a + (e : ℂ) * w))
      ((r : ℂ) * (e : ℂ)) z := by
    simpa using (((hasDerivAt_id z).const_mul (e : ℂ)).const_add a).const_mul (r : ℂ)
  have H := (((((hf.iterate j).differentiableAt.hasDerivAt.comp z hlin).div_const
    (r : ℂ)).sub_const a).div_const (e : ℂ)).deriv
  unfold recordForward Scales.rescaledIterate Exp.multiplier
  simp only [Function.comp_apply] at H
  rw [H]
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  have heC : (e : ℂ) ≠ 0 := by exact_mod_cast he
  field_simp

private theorem recordFixed_simple {c : ℂ} {r e : ℝ} {a z : ℂ} {j : ℕ}
    {G : ℂ → ℂ} {R : ℝ} (hr : r ≠ 0) (he : e ≠ 0) (hj : 0 < j)
    (hrep : ∀ (p : ℕ) (z : ℂ), Exp.PeriodicPoint c p z → Exp.Repelling c p z)
    (hz : z ∈ ball 0 R) (hd : DifferentiableAt ℂ G z)
    (hinv : EqOn (recordForward c r e a j ∘ G) id (ball 0 R))
    (hfix : G z = z) : deriv G z ≠ 1 := by
  have hfwd : recordForward c r e a j z = z := by
    simpa only [Function.comp_apply, hfix, id_eq] using hinv hz
  have hperiod : Exp.PeriodicPoint c j ((r : ℂ) * (a + (e : ℂ) * z)) := by
    refine ⟨hj, ?_⟩
    have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr
    have heC : (e : ℂ) ≠ 0 := by exact_mod_cast he
    unfold recordForward Scales.rescaledIterate at hfwd
    rw [div_eq_iff heC, sub_eq_iff_eq_add, div_eq_iff hrC] at hfwd
    convert hfwd using 1
    ring
  have hder := ((differentiableAt_recordForward c r e a j (G z)).hasDerivAt.comp z
    hd.hasDerivAt).deriv
  have hiden : deriv (recordForward c r e a j ∘ G) z = 1 := by
    have heq : recordForward c r e a j ∘ G =ᶠ[𝓝 z] id :=
      (isOpen_ball.eventually_mem hz).mono (fun w hw => hinv hw)
    rw [heq.deriv_eq, deriv_id']
  intro h
  rw [hder, hfix, h, mul_one, deriv_recordForward c r e a j z hr he] at hiden
  simpa [hiden] using (hrep _ _ hperiod).2


private theorem uniform_norm_sub {F : Filter (ℕ × ℕ)} {G : (ℕ × ℕ) → ℂ → ℂ}
    {g : ℂ → ℂ} {K : Set ℂ} (h : TendstoUniformlyOn G g F K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p in F, ∀ z ∈ K, ‖G p z - g z‖ < ε :=
  (Metric.tendstoUniformlyOn_iff.mp h ε hε).mono fun _ hp z hz => by
    simpa only [dist_comm (g z), dist_eq_norm] using hp z hz

private theorem compact_norm_lower {K : Set ℂ} {f : ℂ → ℂ} (hK : IsCompact K)
    (hf : ContinuousOn f K) (hne : ∀ z ∈ K, f z ≠ 0) :
    ∃ b : ℝ, 0 < b ∧ ∀ z ∈ K, b ≤ ‖f z‖ := by
  rcases K.eq_empty_or_nonempty with h | h
  · exact ⟨1, one_pos, by simp [h]⟩
  obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn h hf.norm
  exact ⟨‖f x‖, norm_pos_iff.mpr (hne x hx), fun z hz => hmin hz⟩

private theorem identity_on_disk {F : Filter (ℕ × ℕ)} [F.NeBot]
    {s R : ℝ} {G A : (ℕ × ℕ) → ℂ → ℂ} {g : ℂ → ℂ}
    {v : ℕ × ℕ → ℂ}
    (hs : 0 < s) (hsR : s ≤ R)
    (hg : D12Complex.HolomorphicOn (ball 0 R) g) (hg0 : g 0 = 0)
    (hG : CompactConvergesOn F (fun _ => ball 0 R) (ball 0 R) G g)
    (hA : CompactConvergesOn F (fun _ => ball 0 s) (ball 0 s) A id)
    (hAh : ∀ p, Differentiable ℂ (A p))
    (hGh : ∀ᶠ p in F, D12Complex.HolomorphicOn (ball 0 R) (G p))
    (hcomm : ∀ᶠ p in F, EqOn (A p ∘ G p) (G p ∘ A p) (ball 0 s))
    (hsimple : ∀ᶠ p in F, ∀ z ∈ ball 0 R, G p z = z → deriv (G p) z ≠ 1)
    (hv : Tendsto v F (𝓝 0))
    (hmark : ∀ᶠ p in F, ‖G p 0‖ < ‖v p‖ ∧ A p (v p) = 0) :
    EqOn g id (ball 0 R) := by
  classical
  by_contra hne
  let f : ℂ → ℂ := fun z => g z - z
  let fG (p : ℕ × ℕ) (z : ℂ) := G p z - z
  let B (p : ℕ × ℕ) (z : ℂ) := A p z - z
  have hR : 0 < R := hs.trans_le hsR
  have h0R : (0 : ℂ) ∈ ball 0 R := mem_ball_self hR
  have hfa : AnalyticOnNhd ℂ f (ball 0 R) :=
    (show DifferentiableOn ℂ f (ball 0 R) from fun z hz =>
      ((hg.2 z hz).sub differentiableAt_id).differentiableWithinAt).analyticOnNhd isOpen_ball
  have hnear : ∀ᶠ z : ℂ in 𝓝[≠] 0, g z ≠ z := by
    rcases (hfa 0 h0R).eventually_eq_or_eventually_ne (analyticAt_const (v := (0 : ℂ))) with H | H
    · have hEq := hfa.eqOn_of_preconnected_of_eventuallyEq
        (analyticOnNhd_const (v := (0 : ℂ))) isPreconnected_ball h0R H
      exact (hne (fun z hz => sub_eq_zero.mp (hEq hz))).elim
    · exact H.mono fun z hz => sub_ne_zero.mp hz
  obtain ⟨δ, hδ, hisol⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp hnear)
  let t := min δ s / 2
  have ht : 0 < t := half_pos (lt_min hδ hs)
  have htδ : t < δ := (half_lt_self (lt_min hδ hs)).trans_le (min_le_left ..)
  have hts : t < s := (half_lt_self (lt_min hδ hs)).trans_le (min_le_right ..)
  have htR : t < R := hts.trans_le hsR
  have hctR : closedBall (0 : ℂ) t ⊆ ball 0 R := closedBall_subset_ball htR
  have hctS : closedBall (0 : ℂ) t ⊆ ball 0 s := closedBall_subset_ball hts
  have hist (z : ℂ) (hz : z ∈ closedBall 0 t) : g z = z ↔ z = 0 := by
    refine ⟨fun H => ?_, fun H => H.symm ▸ hg0⟩
    by_contra hn
    exact (hisol (closedBall_subset_ball htδ hz) (by simpa using hn)) H
  have hfc : ContinuousOn f (closedBall 0 t) :=
    fun z hz => ((hg.2 z (hctR hz)).sub differentiableAt_id).continuousAt.continuousWithinAt
  let K := closedBall (0 : ℂ) t \ ball 0 (t / 2)
  have hK : IsCompact K := (isCompact_closedBall _ _).diff isOpen_ball
  obtain ⟨b, hb, hbnd⟩ := compact_norm_lower hK (hfc.mono sdiff_subset)
    (fun z hz he => hz.2 (by
      have hez := (hist z hz.1).mp (sub_eq_zero.mp he)
      subst z
      exact mem_ball_self (half_pos ht)))
  have hsph : sphere (0 : ℂ) t ⊆ K := by
    intro z hz
    refine ⟨sphere_subset_closedBall hz, fun h => ?_⟩
    linarith only [mem_sphere.mp hz, mem_ball.mp h, ht]
  let N := analyticOrderNatAt f 0
  have count (P : ℂ → ℂ) (hP : D12Complex.HolomorphicOn (ball 0 R) P)
      (hbd : ∀ z ∈ sphere 0 t, ‖P z - f z‖ < b) :
      0 < N ∧ ∃ Z : Finset ℂ, (∀ z, z ∈ Z ↔ z ∈ ball 0 t ∧ P z = 0) ∧
        (∀ z ∈ Z, 0 < analyticOrderNatAt P z) ∧
        (∑ z ∈ Z, analyticOrderNatAt P z) = N := by
    have hfh : D12Complex.HolomorphicOn (ball 0 R) f :=
      ⟨isOpen_ball, fun z hz => (hg.2 z hz).sub differentiableAt_id⟩
    obtain ⟨hord, S, Z, hS, hZ, hsum⟩ :=
      D12Complex.Rouche.circle (ball 0 R) 0 t f P ht hfh hP hctR
        (fun z hz => (hbd z hz).trans_le (hbnd z (hsph hz)))
    have hS' : S = {0} := by
      ext z
      rw [hS, Finset.mem_singleton]
      exact ⟨fun ⟨hz, he⟩ => (hist z (ball_subset_closedBall hz)).mp (sub_eq_zero.mp he),
        fun hz => hz.symm ▸ ⟨mem_ball_self ht, sub_eq_zero.mpr hg0⟩⟩
    rw [hS', Finset.sum_singleton] at hsum
    refine ⟨?_, Z, hZ, ?_, hsum.symm⟩
    · exact (D12Complex.LocalZeroFactorization.finiteOrder_zero_iff
        f 0 N (hord 0 (mem_ball_self ht)).1).mp (sub_eq_zero.mpr hg0)
    · intro z hz
      obtain ⟨hin, he⟩ := (hZ z).mp hz
      exact (D12Complex.LocalZeroFactorization.finiteOrder_zero_iff
        P z (analyticOrderNatAt P z) (hord z hin).2).mp he
  have hUG := (hG (isCompact_closedBall (0 : ℂ) t) hctR).2
  have hUA := (hA (isCompact_closedBall (0 : ℂ) t) hctS).2
  have hAloc : TendstoLocallyUniformlyOn A id F (ball (0 : ℂ) s) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).2
      (fun K hKs hK => (hA hK hKs).2)
  have hAd := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).1
    (hAloc.deriv (Eventually.of_forall fun p => (hAh p).differentiableOn) isOpen_ball)
    (closedBall 0 t) hctS (isCompact_closedBall 0 t)
  let ε : ℝ := 1 / ((N : ℝ) + 2)
  have hε : 0 < ε := by unfold ε; positivity
  have hεa : ε ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (le_add_of_nonneg_left (Nat.cast_nonneg N))
  suffices bad : ∀ᶠ _p in F, False from bad.exists.choose_spec
  filter_upwards [hGh, hsimple, hcomm, hmark, hv.eventually (closedBall_mem_nhds _ ht),
    uniform_norm_sub hUG (half_pos hb),
    uniform_norm_sub hUA (show 0 < min (t / 2) (b / 4) by positivity),
    uniform_norm_sub hAd hε] with p hpG hps hpc hm hpv huG huA hpd
  have hph : D12Complex.HolomorphicOn (ball 0 R) (fG p) :=
    ⟨isOpen_ball, fun z hz => (hpG.2 z hz).sub differentiableAt_id⟩
  have herr (z : ℂ) (hz : z ∈ closedBall 0 t) : ‖fG p z - f z‖ < b / 2 := by
    simpa only [fG, f, sub_sub_sub_cancel_right] using huG z hz
  obtain ⟨hN, T, hT, _, hsum⟩ := count (fG p) hph
    (fun z hz => (herr z (sphere_subset_closedBall hz)).trans (half_lt_self hb))
  have hT' (z : ℂ) : z ∈ T ↔ z ∈ ball 0 t ∧ G p z = z := by
    simp only [hT, fG, sub_eq_zero]
  have horder (z : ℂ) (hz : z ∈ T) : analyticOrderNatAt (fG p) z = 1 := by
    obtain ⟨hz', he⟩ := (hT' z).mp hz
    have hzR := hctR (ball_subset_closedBall hz')
    have hd : AnalyticAt ℂ (fG p) z := (show DifferentiableOn ℂ (fG p) (ball 0 R) from
      fun w hw => (hph.2 w hw).differentiableWithinAt).analyticOnNhd isOpen_ball z hzR
    have hGdiff := hpG.2 z hzR
    have hder : deriv (fG p) z ≠ 0 := by
      rw [show deriv (fG p) z = deriv (G p) z - 1 from
        (hGdiff.hasDerivAt.sub (hasDerivAt_id z)).deriv]
      exact sub_ne_zero.mpr (hps z hzR he)
    have ho := hd.analyticOrderAt_eq_one_of_zero_deriv_ne_zero
      (sub_eq_zero.mpr he) hder
    simp [analyticOrderNatAt, ho]
  rw [Finset.sum_congr rfl horder, Finset.sum_const, smul_eq_mul, mul_one] at hsum
  have hcard : T.card = N := hsum
  have hinc (x : ℂ) (hx : x ∈ closedBall 0 t) (y : ℂ) (hy : y ∈ closedBall 0 t) :
      ‖(A p y - y) - (A p x - x)‖ ≤ ε * ‖y - x‖ := by
    exact (convex_closedBall (0 : ℂ) t).norm_image_sub_le_of_norm_deriv_le
      (f := B p) (fun w _ => (hAh p w).sub differentiableAt_id)
      (fun w hw => by
        have H := hpd w hw
        rw [show deriv (B p) w = deriv (A p) w - 1 from
          ((hAh p w).hasDerivAt.sub (hasDerivAt_id w)).deriv]
        simpa only [Function.comp_apply, deriv_id'] using H.le) hx hy
  have hfix : ∀ z ∈ T, A p z = z := by
    apply smallDisplacement_fixes_finset hcard hN
    · intro z hz
      obtain ⟨hin, he⟩ := (hT' z).mp hz
      have hz' := ball_subset_closedBall hin
      have hsmall : z ∈ ball 0 (t / 2) := by
        by_contra hn
        have hu := herr z hz'
        rw [((hT z).mp hz).2, zero_sub, norm_neg] at hu
        exact (not_lt_of_ge (hbnd z ⟨hz', hn⟩)) (hu.trans (half_lt_self hb))
      apply (hT' (A p z)).mpr
      refine ⟨?_, ?_⟩
      · have hdisp : ‖A p z - z‖ < t / 2 := (huA z hz').trans_le (min_le_left _ _)
        rw [mem_ball_zero_iff]
        simpa only [sub_add_cancel, add_halves] using
          (norm_add_le (A p z - z) z).trans_lt (add_lt_add hdisp (mem_ball_zero_iff.mp hsmall))
      · simpa only [Function.comp_apply, he] using (hpc (hctS hz')).symm
    · intro x hx y hy
      have hεb : ε ≤ 1 / (N : ℝ) :=
        one_div_le_one_div_of_le (Nat.cast_pos.mpr hN) (le_add_of_nonneg_right (by norm_num))
      exact (hinc x (ball_subset_closedBall ((hT x).mp hx).1) y
        (ball_subset_closedBall ((hT y).mp hy).1)).trans
          (mul_le_mul_of_nonneg_right hεb (norm_nonneg _))
  have hbase := hinc 0 (mem_closedBall_self ht.le) _ hpv
  rw [hm.2, zero_sub, sub_zero, sub_zero] at hbase
  have htri := norm_le_insert' (-(v p)) (A p 0)
  rw [norm_neg] at htri
  have hratio : ‖G p 0‖ < 2 * ‖A p 0‖ := by
    linarith only [hm.1, hbase, htri, mul_le_mul_of_nonneg_right hεa (norm_nonneg (v p))]
  have hpos : 0 < ‖A p 0‖ := by linarith only [hratio, norm_nonneg (G p 0)]
  let c := G p 0 / A p 0
  have hc : ‖c‖ < 2 := by
    change ‖G p 0 / A p 0‖ < 2
    rw [norm_div]
    exact (div_lt_iff₀ hpos).mpr hratio
  let P := fun z => fG p z - c * B p z
  have hP : D12Complex.HolomorphicOn (ball 0 R) P :=
    ⟨isOpen_ball, fun z hz => (hph.2 z hz).sub (((hAh p z).sub differentiableAt_id).const_mul c)⟩
  have hpert (z : ℂ) (hz : z ∈ sphere 0 t) : ‖P z - f z‖ < b := by
    have hzc := sphere_subset_closedBall hz
    have hsmall : ‖B p z‖ < b / 4 := (huA z hzc).trans_le (min_le_right _ _)
    dsimp only [P]
    rw [sub_right_comm (fG p z) (c * B p z) (f z)]
    apply (norm_sub_le _ _).trans_lt
    rw [norm_mul]
    linarith only [herr z hzc, hsmall, mul_le_mul_of_nonneg_right hc.le (norm_nonneg (B p z))]
  obtain ⟨_, W, hW, hord, hcount⟩ := count P hP hpert
  have hsub : T ⊆ W := by
    intro z hz
    obtain ⟨hin, he⟩ := (hT z).mp hz
    exact (hW z).mpr ⟨hin, by simp only [P, he, B, hfix z hz, sub_self, mul_zero]⟩
  have h0 : (0 : ℂ) ∈ W := by
    apply (hW 0).mpr
    refine ⟨mem_ball_self ht, ?_⟩
    simp only [P, fG, B, sub_zero, c, div_mul_cancel₀ _ (norm_pos_iff.mp hpos), sub_self]
  have hlt : T.card < W.card := Finset.card_lt_card
    ⟨hsub, fun h => (norm_pos_iff.mp hpos) (hfix 0 (h h0))⟩
  have hle : W.card ≤ ∑ z ∈ W, analyticOrderNatAt P z := by
    calc
      _ = ∑ _z ∈ W, (1 : ℕ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun z hz => hord z hz
  exact hlt.not_ge (hle.trans_eq (hcount.trans hcard.symm))

open Base LMarkedBranches Scales

private theorem identity_of_marked_exchange
    {c : ℂ} {μ : ℂ → ℂ} {Γ : Set ℂ} {U V : FreeUltrafilter}
    {r : ℕ → ℝ} {x a : ℕ → ℂ} {Q : ℕ → ℕ} {m : ℕ}
    {ρ : ℕ → ℕ → ℝ} {h : ℕ → ℕ → ℂ → ℂ}
    {l d : ℕ × ℕ → ℕ} {e : ℕ × ℕ → ℝ} {R s M : ℝ} {g : ℂ → ℂ}
    (hreg : Specs.YeChenExp.MRegime.MRegime c μ) (hr : IsScale U r)
    (h0 : ∀ n, rescaledLagPoint c (x n) (r n) (Q n) 0 = a n)
    (hs : 0 < s) (hsR : s ≤ R)
    (hh : ∀ᶠ n in freeFilter U, IsRelativeBranchHistory c Γ (x n) (Q n) m (ρ n) (h n)) :
    let F := jointFilter (freeFilter V) (freeFilter U)
    let Y n := rescaledLagPoint c (x n) (r n) (Q n)
    let G (p : ℕ × ℕ) := recordInverse (r p.2) (e p) (a p.2) (h p.2)
    let A (p : ℕ × ℕ) := recordForward c (r p.2) (e p) (a p.2)
    (∀ j, (fun n => l (j,n)) ∈ effectiveTimes c U r ∧
      ∀ᶠ n in freeFilter U, 1 ≤ l (j,n) ∧ l (j,n) ≤ Q n ∧
        ∀ i, 1 ≤ i → i < l (j,n) →
          ‖Y n (l (j,n))-a n‖ < ‖Y n i-a n‖) →
    (∀ᶠ p in F, 0 < e p ∧ 1 ≤ d p ∧ d p < l p ∧
      UnivalentOn (disk 0 R) (G p (l p)) ∧ ‖deriv (G p (l p)) 0‖ ≤ M ∧
      EqOn (A p (l p) ∘ G p (l p)) id (disk 0 R)) →
    Tendsto (fun p => G p (l p) 0) F (𝓝 0) →
    D12Complex.HolomorphicOn (disk 0 R) g →
    CompactConvergesOn F (fun _ => disk 0 R) (disk 0 R) (fun p => G p (l p)) g →
    CompactConvergesOn F (fun _ => disk 0 s) (disk 0 s) (fun p => G p (d p)) id →
    CompactConvergesOn F (fun _ => disk 0 s) (disk 0 s) (fun p => A p (d p)) id →
    (∀ᶠ p in F, EqOn (A p (d p) ∘ G p (l p)) (G p (l p) ∘ A p (d p)) (disk 0 s)) →
    EqOn g id (disk 0 R) := by
  intro F Y G A hl hgood hzero hg hG hD hA hcomm
  have : NeBot F := (jointUltrafilter V.1 U.1).neBot
  have hg0 : g 0 = 0 := tendsto_nhds_unique
    ((hG isCompact_singleton (singleton_subset_iff.mpr (mem_ball_self (hs.trans_le hsR)))).2.tendsto_at
      (mem_singleton 0)) hzero
  have hv : Tendsto (fun p => G p (d p) 0) F (𝓝 0) :=
    (hD isCompact_singleton (singleton_subset_iff.mpr (mem_ball_self hs))).2.tendsto_at
      (mem_singleton 0)
  have hdiff (p : ℕ × ℕ) : Differentiable ℂ (A p (d p)) :=
    fun z => differentiableAt_recordForward c (r p.2) (e p) (a p.2) (d p) z
  refine identity_on_disk (v := fun p => G p (d p) 0) hs hsR hg hg0 hG hA hdiff
    (hgood.mono fun _ hp => hp.2.2.2.1.1) hcomm ?_ hv ?_
  · filter_upwards [hgood] with p hp z hz hzfix
    exact recordFixed_simple (hr.1 p.2).ne' hp.1.ne'
      (Nat.zero_lt_of_lt hp.2.2.1) hreg.1.2.2.1 hz
      (hp.2.2.2.1.1.2 z hz) hp.2.2.2.2.2 hzfix
  have hhist : ∀ᶠ p in F, IsRelativeBranchHistory c Γ (x p.2) (Q p.2) m (ρ p.2) (h p.2) :=
    eventually_curry_iff.mpr (Eventually.of_forall fun _ => hh)
  have hrow : ∀ᶠ p in F, 1 ≤ l p ∧ l p ≤ Q p.2 ∧
      ∀ i, 1 ≤ i → i < l p → ‖Y p.2 (l p)-a p.2‖ < ‖Y p.2 i-a p.2‖ :=
    eventually_curry_iff.mpr (Eventually.of_forall fun j => (hl j).2)
  filter_upwards [hhist, hrow, hgood] with p hp hlp hd
  have hm (j : ℕ) (hj : j ≤ Q p.2) :
      G p j 0 = (Y p.2 j-a p.2)/(e p : ℂ) := by
    have hf := rescaledHistoryBranch_mark c Γ (x p.2) (Q p.2) m (ρ p.2) (h p.2)
      (r p.2) j (hr.1 p.2).ne' hp hj
    rw [h0 p.2] at hf
    dsimp only [G, recordInverse]
    rw [mul_zero, add_zero]
    exact congrArg (fun z => (z - a p.2) / (e p : ℂ)) hf
  have hdq := hd.2.2.1.le.trans hlp.2.1
  have hslt : ‖G p (l p) 0‖ < ‖G p (d p) 0‖ := by
    rw [hm _ hlp.2.1, hm _ hdq, norm_div, norm_div, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hd.1]
    exact div_lt_div_of_pos_right (hlp.2.2 _ hd.2.1 hd.2.2.1) hd.1
  have hret : A p (d p) (G p (d p) 0) = 0 := by
    have hfc : Scales.rescaledIterate c (fun _ => r p.2) (fun _ => d p) 0 (Y p.2 (d p)) = a p.2 := by
      rw [← h0 p.2]
      change (Exp.f c)^[d p] ((r p.2 : ℂ) *
        ((Exp.f c)^[Q p.2 - d p] (x p.2) / (r p.2 : ℂ))) / (r p.2 : ℂ) =
          (Exp.f c)^[Q p.2 - 0] (x p.2) / (r p.2 : ℂ)
      rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (hr.1 p.2).ne'),
        ← Function.iterate_add_apply, Nat.add_sub_of_le hdq, Nat.sub_zero]
    rw [hm _ hdq]
    dsimp only [A, recordForward]
    rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hd.1.ne'),
      show a p.2 + (Y p.2 (d p)-a p.2) = Y p.2 (d p) by abel, hfc, sub_self, zero_div]
  exact ⟨hslt, hret⟩

/-- The two zero counts, conditional on exact closest-return commutation. -/
theorem closestReturnZeroControl_conditional
    (commutes : closestReturnCommutes_type) : closestReturnZeroControl_type := by
  intro c Γ E μ U r α ν hreg hΓ hr hE hα hν m w x hx V l u F Q a Δ e hl hdisp hu
  obtain ⟨ρ, h, d, R, s, M, g, hs, hsR, hM, hh, hgood, hzero, hg, hG, hD, hA, hcomm⟩ :=
    commutes hreg hΓ hr hE hα hν m hx V l u hl hdisp hu
  refine ⟨ρ, h, d, R, s, M, g, hs, hsR, hM, hh, hgood, hzero, hg, hG, hD, hA, hcomm, ?_⟩
  intro hne
  exact (hne (identity_of_marked_exchange (V := V) (a := a) (Q := Q) (e := e)
    (l := l) (d := d) (M := M) (x := x) (g := g) hreg hr
    (fun n => rescaledLagPoint_firstEntry c r α n (x n))
    hs hsR hh hl hgood hzero hg hG hD hA
    (hcomm.mono fun _ hp z hz => (hp.2.1 hz).trans (hp.2.2 hz).symm))).elim

end YeChenExp

theorem _root_.«YeChenExp».«closestReturnZeroControl» : _root_.«Specs».«YeChenExp».«LRecordZeros».«closestReturnZeroControl_type» :=
  @_root_.«YeChenExp».«closestReturnZeroControl_conditional» (@_root_.«YeChenExp».«closestReturnCommutes»)

import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MSmallRadius
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MDoubling
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MRadiusCompare
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CLocalWidth
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MarkedLog
import Mathlib.Analysis.Convex.Contractible
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MSmallCharts
noncomputable section

open Filter Function Set D12Complex
open scoped ENNReal Topology

namespace YeChenExp

open Specs.YeChenExp
open private lagComponent relativeWidth_nonneg from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CLocalWidth
open private iterate_lagPoint from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CHeightDef
open private f_differentiable from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CStep
open private zero_mem_unitDisk from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Disk

open private disk_simplyConnected from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MetricLaws
open private deriv_eq_of_eqOn_open from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Disk
open private b_le_orbit_norm from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Orbit

/-- An inverse on the logarithmic disk stays in the marked component if its
projection to the terminal plane stays in the central piece. -/
private theorem logarithmic_disk_le_deriv
    {c x : ℂ} {Γ : Set ℂ} {q m i : ℕ}
    (hb : PuzzleBoundary c Γ) (hadm : PuzzleAdmissible c Γ x q m)
    (hi : 1 ≤ i) (hiq : i ≤ q) {A : ℝ} (hA : 0 < A)
    (hproject : ∀ w ∈ disk (lagPoint c x q 1) A,
      f c w ∈ centralPiece c Γ m ∧ ‖f c w‖ < (b c i).toReal)
    {χ ψ : ℂ → ℂ} (hchart : IsLagRiemannPair c Γ x q m i χ ψ) :
    A ≤ ‖deriv (relativeLagMap c x q i χ) 0‖ := by
  let w := lagPoint c x q 1
  let y := lagPoint c x q i
  let D := disk w A
  let V := lagPiece c Γ x q m i
  let P := (f c)^[i - 1]
  have hw : w ∈ D := Metric.mem_ball_self hA
  have hdomain : IsDomain D := ⟨⟨w, hw⟩, Metric.isOpen_ball, (convex_ball w A).isPreconnected⟩
  have : ContractibleSpace D := (convex_ball w A).contractibleSpace ⟨w, hw⟩
  have hmiss : ∀ j < i - 1, a c j ∉ D := by
    intro j hj hz
    have hlow : (b c i).toReal ≤ ‖a c (j + 1)‖ := by
      simpa using ENNReal.toReal_mono ENNReal.ofReal_ne_top
        (b_le_orbit_norm c (j := j + 1) (n := i) (by omega) (by omega))
    have hstep : f c (a c j) = a c (j + 1) := by
      change f c ((f c)^[j] 0) = (f c)^[j + 1] 0
      rw [iterate_succ_apply']
    exact (not_lt_of_ge hlow) (hstep ▸ (hproject _ hz).2)
  have hmark : P y = w := iterate_lagPoint c x hi hiq
  obtain ⟨g, hg, -⟩ := MarkedLog.exists_markedInverseBranch hb.1 hdomain
    (inferInstance : SimplyConnectedSpace D) hmiss hw hmark
  have hmaps : MapsTo g D V := by
    have hsub : g '' D ⊆ (puzzleBoundaryAt c Γ (m + i))ᶜ := by
      rintro z ⟨v, hv, rfl⟩
      have hv' : f c v ∉ puzzleBoundaryAt c Γ m :=
        connectedComponentIn_subset _ _ (hproject v hv).1
      change (f c)^[m + i] (g v) ∉ Γ
      change (f c)^[m] (f c v) ∉ Γ at hv'
      have hright : (f c)^[i - 1] (g v) = v := hg.2.2.2 hv
      rw [show m + i = (m + 1) + (i - 1) by omega,
        iterate_add_apply, hright, iterate_succ_apply]
      exact hv'
    have hy : y ∈ g '' D := ⟨w, hw, hg.2.1⟩
    have hconn : IsPreconnected (g '' D) :=
      hdomain.2.2.image g (fun z hz => (hg.2.2.1.1.2 z hz).continuousAt.continuousWithinAt)
    exact fun _ hz => hconn.subset_connectedComponentIn hy hsub (mem_image_of_mem _ hz)
  have hyV : y ∈ V := mem_connectedComponentIn (hadm i hiq)
  obtain ⟨hV, hcompV⟩ := lagComponent hb hadm hiq hyV
  let τ : ℂ → ℂ := fun z => w + (A : ℂ) * z
  have hτ (z : ℂ) : HasDerivAt τ (A : ℂ) z := by
    simpa [τ] using ((hasDerivAt_id z).const_mul (A : ℂ)).const_add w
  have hτ₀ : τ 0 = w := by simp [τ]
  have hτmap : MapsTo τ unitDisk D := by
    intro z hz
    change dist z 0 < 1 at hz
    change dist (τ z) w < A
    rw [dist_zero_right] at hz
    rw [dist_eq_norm, show τ z - w = (A : ℂ) * z by simp [τ], norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hA]
    simpa using mul_lt_mul_of_pos_left hz hA
  have hτg : (g ∘ τ) 0 = y := by simpa [hτ₀] using hg.2.1
  have hU : IsRiemannComponent unitDisk 0 := isRiemannComponent_of_domain Metric.isOpen_ball disk_simplyConnected
    (show unitDisk ≠ (univ : Set ℂ) by
      intro he
      have h : (1 : ℂ) ∈ unitDisk := he ▸ (by simp : (1 : ℂ) ∈ (univ : Set ℂ))
      simp [unitDisk, Specs.YeChenExp.Base.unitDisk, Specs.YeChenExp.Base.disk] at h)
    zero_mem_unitDisk
  have hcompU := disk_simplyConnected.isPathConnected.isConnected.isPreconnected.connectedComponentIn
    zero_mem_unitDisk
  have hm : MapsTo (g ∘ τ) unitDisk V := hmaps.comp hτmap
  have hhol : HolomorphicOn unitDisk (g ∘ τ) :=
    ⟨Metric.isOpen_ball, fun z hz => (hg.2.2.1.1.2 _ (hτmap hz)).comp z (hτ z).differentiableAt⟩
  have hgBound := conformalRadius_comp_le (f := g ∘ τ) hU
    (hτg.symm ▸ hV)
    (hcompU.symm ▸ hhol)
    (by rw [hcompU, hτg, hcompV]; exact hm)
  rw [hτg, conformalRadius_unitDisk zero_mem_unitDisk, norm_zero, zero_pow (by decide : 2 ≠ 0),
    sub_zero, mul_one] at hgBound
  have hgd := hg.2.2.1.1.2 w hw
  have hgτDeriv : deriv (g ∘ τ) 0 = deriv g w * (A : ℂ) := by
    apply HasDerivAt.deriv
    have hgAt : HasDerivAt g (deriv g w) (τ 0) := by
      rw [hτ₀]
      exact hgd.hasDerivAt
    exact hgAt.comp 0 (hτ 0)
  have hPd : Differentiable ℂ P := (f_differentiable c).iterate _
  have hpg : deriv P y * deriv g w = 1 := by
    have hh := deriv_eq_of_eqOn_open Metric.isOpen_ball hw hg.2.2.2
    change deriv (P ∘ g) w = deriv id w at hh
    rwa [deriv_comp w (hPd _) hgd, hg.2.1, deriv_id] at hh
  have hprod : ‖deriv P y‖ * ‖deriv g w‖ = 1 := by
    rw [← norm_mul, hpg, norm_one]
  have hχd := hchart.1.1.2 0 zero_mem_unitDisk
  have hχ₀ : χ 0 = y := hchart.2
  have hRad : conformalRadius V y = ‖deriv χ 0‖ :=
    conformalRadius_eq_norm_deriv hV (hcompV.symm ▸ hchart.1) hχ₀
  have hL : ‖deriv (relativeLagMap c x q i χ) 0‖ = ‖deriv P y‖ * ‖deriv χ 0‖ := by
    change ‖deriv (fun z => (P ∘ χ) z - w) 0‖ = _
    rw [deriv_sub_const, deriv_comp 0 (hPd _) hχd, hχ₀, norm_mul]
  change ‖deriv (g ∘ τ) 0‖ ≤ conformalRadius V y at hgBound
  rw [hgτDeriv, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hA, hRad] at hgBound
  rw [hL]
  calc
    A = ‖deriv P y‖ * (‖deriv g w‖ * A) := by rw [← mul_assoc, hprod, one_mul]
    _ ≤ ‖deriv P y‖ * ‖deriv χ 0‖ := mul_le_mul_of_nonneg_left hgBound (norm_nonneg _)

open private terminalHeight_tendsto terminalPiece_eq from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MSmallCharts

/-- At every positive lag of width at most one, including the source lag,
the closest singular return is at most a fixed multiple of the scale. -/
private theorem small_width_controls_return
    {c : ℂ} {Γ : Set ℂ} {U : Limits.FreeUltrafilter}
    {r : ℕ → ℝ} {m : ℕ} {x : ℕ → ℂ} {q : ℕ → ℕ} {ζ : ℂ} {Z : ℝ}
    (hrec : Recurs c) (hb : PuzzleBoundary c Γ) (hr : Scales.IsScale U r)
    (hqpos : ∀ᶠ n in Limits.freeFilter U, 1 ≤ q n)
    (hy₀ : Tendsto (fun n => lagPoint c (x n) (q n) 0 / (r n : ℂ))
      (Limits.freeFilter U) (𝓝 ζ))
    (hZ : ‖ζ‖ ≤ Z)
    (hadm : ∀ᶠ n in Limits.freeFilter U,
      lagPoint c (x n) (q n) 0 ∈ centralPiece c Γ m ∧
      PuzzleAdmissible c Γ (x n) (q n) m) :
    ∀ᶠ n in Limits.freeFilter U, ∀ i : ℕ, 1 ≤ i → i ≤ q n →
      relativeWidth c Γ (x n) (q n) m i ≤ 1 →
      (b c i).toReal ≤ ((max 0 Z + 1) * Real.exp 5) * r n := by
  have hrC : Tendsto (fun n => (r n : ℂ)) (Limits.freeFilter U) (𝓝 0) := by
    simpa only [Function.comp_def, Complex.ofReal_zero] using
      (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.comp hr.2
  have hy : Tendsto (fun n => lagPoint c (x n) (q n) 0)
      (Limits.freeFilter U) (𝓝 0) := by
    have hh := hy₀.mul hrC
    rw [mul_zero] at hh
    exact hh.congr fun n => div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (hr.1 n).ne')
  have havoid := centralOrbitAvoids_of_recurs c Γ hb hrec
  have htall : Tendsto (fun n => (lagHeight c Γ (x n) (q n) m 0).toReal)
      (Limits.freeFilter U) atTop :=
    terminalHeight_tendsto hb havoid hy (hadm.mono fun _ hn => hn.1) hqpos
  obtain ⟨E, hE, herr⟩ := relativeLagMap_deriv_error
  have hdecay : Tendsto (fun n => Real.exp (-(lagHeight c Γ (x n) (q n) m 0).toReal))
      (Limits.freeFilter U) (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp htall)
  have he := hdecay.eventually_lt_const (div_pos (by norm_num : (0 : ℝ) < 2) hE)
  obtain ⟨hrpos, hrzero⟩ := hr
  let A : ℝ := 5
  let K : ℝ := (max 0 Z + 1) * Real.exp A
  let y₀ := fun n => lagPoint c (x n) (q n) 0
  have hgap : ‖ζ‖ < max 0 Z + 1 :=
    (hZ.trans (le_max_right _ _)).trans_lt (lt_add_one _)
  have hnorm : ∀ᶠ n in Limits.freeFilter U, ‖y₀ n‖ ≤ (max 0 Z + 1) * r n := by
    filter_upwards [hy₀.norm.eventually (gt_mem_nhds hgap)]
      with n hn
    change ‖y₀ n / (r n : ℂ)‖ < max 0 Z + 1 at hn
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hrpos n)] at hn
    exact ((div_lt_iff₀ (hrpos n)).1 hn).le
  have hdefined : PuzzlePieceDefined c Γ m 0 := havoid m
  have hopen := (puzzlePiece_domain hb hdefined).1.2.1
  have hmzero : (0 : ℂ) ∈ centralPiece c Γ m := mem_connectedComponentIn hdefined
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds hmzero)
  have hsmall : ∀ᶠ n in Limits.freeFilter U, K * r n < ρ := by
    have ht : Tendsto (fun n => K * r n) (Limits.freeFilter U) (𝓝 (K * 0)) :=
      tendsto_const_nhds.mul hrzero
    exact ht.eventually (gt_mem_nhds (by simpa using hρ))
  filter_upwards [hqpos, hadm, (tendsto_atTop.1 htall) 1, he, hnorm, hsmall]
    with n hqn hcn ht hd hyn hsn
  have hbsmall (i : ℕ) (hi : 1 ≤ i) (hiq : i ≤ q n)
      (hWi : relativeWidth c Γ (x n) (q n) m i ≤ 1) : (b c i).toReal ≤ K * r n := by
    by_contra! hbi
    let V := lagPiece c Γ (x n) (q n) m i
    let y := lagPoint c (x n) (q n) i
    have hVmem : y ∈ V := mem_connectedComponentIn (hcn.2 i hiq)
    obtain ⟨hV, heqV⟩ := lagComponent hb hcn.2 hiq hVmem
    let χ := (normalizedRiemannPair V y).1
    let ψ := (normalizedRiemannPair V y).2
    have hχ : IsLagRiemannPair c Γ (x n) (q n) m i χ ψ := by
      obtain ⟨_, hp, hp₀, _⟩ := normalized_riemann_pair hV
      exact ⟨heqV ▸ hp, hp₀⟩
    have hwidth := herr hb hcn.2 hi hiq hχ (terminalPiece_eq hcn.1) ht
    have hcoeff : E * Real.exp (-(lagHeight c Γ (x n) (q n) m 0).toReal) ≤ 2 := by
      simpa [mul_comm] using ((lt_div_iff₀ hE).mp hd).le
    have hupper := (abs_le.mp hwidth).2.trans
      (mul_le_mul_of_nonneg_right hcoeff (relativeWidth_nonneg c Γ (x n) (q n) m i))
    have hderiv : ‖deriv (relativeLagMap c (x n) (q n) i χ) 0‖ ≤ 4 := by
      change ‖deriv (relativeLagMap c (x n) (q n) i χ) 0‖ -
        2 * relativeWidth c Γ (x n) (q n) m i ≤
        2 * relativeWidth c Γ (x n) (q n) m i at hupper
      linarith only [hupper, hWi]
    have hform (w : ℂ) : f c w =
        y₀ n * Complex.exp (w - lagPoint c (x n) (q n) 1) := by
      have he : f c (lagPoint c (x n) (q n) 1) = y₀ n := by
        change f c ((f c)^[q n - 1] (x n)) = (f c)^[q n - 0] (x n)
        conv_rhs => rw [show q n - 0 = q n - 1 + 1 by omega, iterate_succ_apply']
      rw [← he]
      change c * Complex.exp w =
        (c * Complex.exp (lagPoint c (x n) (q n) 1)) * Complex.exp _
      rw [mul_assoc, ← Complex.exp_add, add_sub_cancel]
    have hproject (w : ℂ) (hw : w ∈ disk (lagPoint c (x n) (q n) 1) A) :
        f c w ∈ centralPiece c Γ m ∧ ‖f c w‖ < (b c i).toReal := by
      have hv : ‖w - lagPoint c (x n) (q n) 1‖ < A := by
        simpa only [dist_eq_norm] using Metric.mem_ball.mp hw
      have hmag : ‖f c w‖ ≤ K * r n := by
        rw [hform, norm_mul, Complex.norm_exp]
        calc
          _ ≤ ((max 0 Z + 1) * r n) * Real.exp A :=
            mul_le_mul hyn (Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans hv.le))
              (Real.exp_pos _).le (mul_nonneg (by positivity) (hrpos n).le)
          _ = _ := by unfold K; ring
      exact ⟨hball (by simpa [dist_zero_right] using hmag.trans_lt hsn), hmag.trans_lt hbi⟩
    have hA : 0 < A := by norm_num [A]
    have hbound := logarithmic_disk_le_deriv hb hcn.2 hi hiq hA hproject hχ
    linarith [show A = 5 from rfl]
  exact hbsmall

open private centralRadius_antitone from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MSmallCharts
open private radius_upper radius_lower_of_adjacent strictRecord_iterate_bound
  from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MRadiusCompare

theorem small_width_radius_uniform : MSmallRadius.small_width_radius_uniform_type := by
  intro c μ Γ m c₁ c₂ Z hreg hb hc₁ hc₂
  have hanti := centralRadius_antitone hb (centralOrbitAvoids_of_recurs c Γ hb hreg.2)
  obtain ⟨k, hk, hf⟩ := strictRecord_iterate_bound record_normal hb.1 hreg
  obtain ⟨A, hA, ha⟩ := adjacent_return_bound c μ hreg
  obtain ⟨L, hL, hloAll⟩ := radius_lower_of_adjacent hreg.2 hb hanti hk hf hA
    (fun p hp _ _ => ha p hp)
  obtain ⟨B, hB, hhiAll⟩ := radius_upper record_height_bound hreg hb hanti
  obtain ⟨D, _, _, hD, _, _, hdouble⟩ := closest_return_doubling c μ hreg
  let K := (max 0 Z + 1) * Real.exp 5
  have hK : 0 < K := by unfold K; positivity
  refine ⟨L * c₂ / D, B * K, by positivity, mul_pos hB hK, ?_⟩
  intro U r x q ζ hr hζne hZ hqpos hy₀ hinter heff hvanish
  have hadm := eventually_central_admissible c μ Γ U r m x q ζ
    ⟨hreg, hb, hr, hζne, hqpos, hy₀, ⟨c₁, hc₁, hinter⟩, ⟨c₂, hc₂, heff⟩⟩
  have hs := small_width_controls_return hreg.2 hb hr hqpos hy₀ hZ hadm
  have hKr : Tendsto (fun n => K * r n) (Limits.freeFilter U) (𝓝 0) := by
    simpa only [mul_zero] using hr.2.const_mul K
  -- Compare with a positive time even when N is zero, since b c 0 is infinite.
  have hq : Tendsto q (Limits.freeFilter U) atTop := by
    refine tendsto_atTop.2 fun N => ?_
    have hp : 0 < (b c (N + 1)).toReal :=
      ENNReal.toReal_pos (b_positive hb.1 (N + 1)).ne' (b_finite c (Nat.succ_pos N)).ne
    filter_upwards [hqpos, hs, hvanish.eventually_lt_const zero_lt_one,
      hKr.eventually_lt_const hp] with n hn hsn hwn hkn
    by_contra! h
    have hlo := ENNReal.toReal_mono (b_finite c hn).ne
      (b_antitone c (show q n ≤ N + 1 by omega))
    exact hkn.not_ge (hlo.trans (hsn (q n) hn le_rfl hwn.le))
  refine ⟨hq, ?_⟩
  filter_upwards [hqpos, (tendsto_atTop.1 hq) m, heff, hs] with n hqn hm hbq hsn
  intro i hi hiq hWi
  have hmi : 1 ≤ m + i := hi.trans (Nat.le_add_left i m)
  have hbqr : c₂ * r n ≤ (b c (q n)).toReal := by
    simpa [ENNReal.toReal_ofReal (mul_nonneg hc₂.le (hr.1 n).le)] using
      ENNReal.toReal_mono (b_finite c hqn).ne hbq
  have hlo : c₂ * r n / D ≤ (b c (m + i)).toReal := by
    apply (div_le_iff₀ hD).mpr
    rw [mul_comm _ D]
    exact (hbqr.trans (hdouble (q n) hqn).2.1).trans
      (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (b_finite c hmi).ne
        (b_antitone c (show m + i ≤ 2 * q n by omega))) hD.le)
  have hloR := hloAll (m + i) hmi
  have hhiR := hhiAll (m + i) hmi
  constructor
  · calc
      L * c₂ / D * r n = L * (c₂ * r n / D) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hlo hL.le).trans hloR
  · have hhi := ENNReal.toReal_mono (b_finite c hi).ne
      (b_antitone c (Nat.le_add_left i m))
    rw [mul_assoc B]
    exact hhiR.trans (mul_le_mul_of_nonneg_left (hhi.trans (hsn i hi hiq hWi)) hB.le)

theorem small_width_radius : MSmallRadius.small_width_radius_type := by
  intro c μ Γ U r m x q ζ hh
  obtain ⟨⟨hreg, hb, hr, hζne, hqpos, hy₀, ⟨c₁, hc₁, hinter⟩, c₂, hc₂, heff⟩,
    hvanish⟩ := hh
  obtain ⟨a, b, ha, hb', h⟩ :=
    small_width_radius_uniform c μ Γ m c₁ c₂ ‖ζ‖ hreg hb hc₁ hc₂
  obtain ⟨hq, hcompare⟩ := h U r x q ζ hr hζne le_rfl hqpos hy₀ hinter heff hvanish
  exact ⟨hq, a, b, ha, hb', hcompare⟩

end YeChenExp

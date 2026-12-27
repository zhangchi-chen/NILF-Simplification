import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CPropagate
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.L232
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LSmallReturns
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LEntryBounds
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Koebe
import Mathlib.Analysis.Complex.LocallyUniformLimit

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LInfimum
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LSmallReturns
noncomputable section

open Filter Function Metric Set
open scoped Topology

namespace YeChenExp

open Specs.YeChenExp.Base (disk UnivalentOn)
open Specs.YeChenExp.LEntries (FirstEntrySource IsEntryRadius orbitFirstEntryTime rescaledFirstEntry)
open Specs.YeChenExp.LMarkedBranches (rescaledLagPoint)
open Specs.YeChenExp.L232 (forwardMinimum)

local notation "F" => Specs.YeChenExp.Scales.rescaledIterate
local notation "f₀" => Specs.YeChenExp.Exp.f

private theorem rescaled_differentiable (c : ℂ) (r i n) :
    Differentiable ℂ (F c r i n) := by
  have hf : Differentiable ℂ (f₀ c) := by unfold Specs.YeChenExp.Exp.f; fun_prop
  have hi := hf.iterate (i n)
  unfold Specs.YeChenExp.Scales.rescaledIterate
  fun_prop

open private inverse_on_inner_disk from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CPropagate

private theorem affine_displacement {ι : Type*} {L : Filter ι} {w : ι → ℂ}
    {e : ι → ℝ} {G : ι → ℂ → ℂ} {R ε : ℝ}
    (he : ∀ᶠ p in L, 0 < e p) (hε : 0 < ε)
    (h : TendstoUniformlyOn
      (fun p z => (G p (w p + (e p : ℂ) * z) - w p) / (e p : ℂ)) id L (closedBall 0 R)) :
    ∀ᶠ p in L, ∀ z ∈ disk (w p) (R * e p), ‖G p z - z‖ ≤ ε * e p := by
  filter_upwards [he, Metric.tendstoUniformlyOn_iff.mp h ε hε] with p hep hp z hz
  let t := (z - w p) / (e p : ℂ)
  have hmem : t ∈ Metric.closedBall 0 R := by
    apply mem_closedBall_zero_iff.mpr
    change ‖(z - w p) / (e p : ℂ)‖ ≤ R
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hep]
    exact (div_le_iff₀ hep).mpr (by
      simpa only [Specs.YeChenExp.Base.disk, Metric.mem_ball, dist_eq_norm] using (Metric.mem_ball.mp hz).le)
  have hE : (e p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hep.ne'
  have ht : w p + (e p : ℂ) * t = z := by
    change w p + (e p : ℂ) * ((z - w p) / (e p : ℂ)) = z
    rw [mul_div_cancel₀ _ hE]
    ring
  have hD := hp t hmem
  change dist t ((G p (w p + (e p : ℂ) * t) - w p) / (e p : ℂ)) < ε at hD
  rw [dist_comm, dist_eq_norm, ht] at hD
  change ‖(G p z - w p) / (e p : ℂ) - (z - w p) / (e p : ℂ)‖ < ε at hD
  rw [← sub_div, sub_sub_sub_cancel_right, norm_div, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hep] at hD
  exact ((div_lt_iff₀ hep).mp hD).le

private theorem rescaledIterate_apply_lag {c : ℂ} {r : ℕ → ℝ} {n q D j : ℕ} {x : ℂ}
    (hr : 0 < r n) :
    F c r (fun _ => j) n (rescaledLagPoint c x (r n) q D) =
      (f₀ c)^[q - D + j] x / (r n : ℂ) := by
  have hc : (r n : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  change (f₀ c)^[j] ((r n : ℂ) * ((f₀ c)^[q - D] x / (r n : ℂ))) / (r n : ℂ) =
    (f₀ c)^[q - D + j] x / (r n : ℂ)
  rw [mul_div_cancel₀ _ hc, ← Function.iterate_add_apply, Nat.add_comm j]

private theorem prefix_univalent {c : ℂ} {r : ℕ → ℝ} {n D j : ℕ} {z : ℂ} {R : ℝ}
    (hr : 0 < r n) (hj : j ≤ D)
    (h : UnivalentOn (disk z R) (F c r (fun _ => D) n)) :
    UnivalentOn (disk z R) (F c r (fun _ => j) n) := by
  refine ⟨⟨isOpen_ball, fun v _ => rescaled_differentiable c r _ n v⟩, ?_⟩
  have hc : (r n : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hcomp (v : ℂ) :
      F c r (fun _ => D) n v =
        F c r (fun _ => D - j) n (F c r (fun _ => j) n v) := by
    simp only [Specs.YeChenExp.Scales.rescaledIterate, mul_div_cancel₀ _ hc]
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hj]
  intro v hv u hu he
  apply h.2 hv hu
  rw [hcomp, hcomp, he]

private theorem relative_modulus_bound :
    ∃ K : ℝ, 0 < K ∧
      ∀ (G : ℂ → ℂ) {y v : ℂ} {R : ℝ}, 0 < R →
        UnivalentOn (disk y R) G → (∀ z ∈ disk y R, G z ≠ 0) →
        ‖v - y‖ ≤ R / 2 →
        ‖G y‖ * (1 - K * (‖v - y‖ / R)) ≤ ‖G v‖ := by
  obtain ⟨_, C, _, hC, htwo⟩ :=
    (koebe_twoPoint : Specs.YeChenExp.Koebe.koebe_twoPoint_type) (1 / 2) (by norm_num) (by norm_num)
  refine ⟨4 * C, by positivity, ?_⟩
  intro G y v R hR hG hom hv
  by_cases h : y = v
  · simp [h]
  have hder : R * ‖deriv G y‖ / 4 ≤ ‖G y‖ := by
    apply le_of_not_gt
    intro he
    have hz : (0 : ℂ) ∈ disk (G y) (R * ‖deriv G y‖ / 4) := by
      simpa [Specs.YeChenExp.Base.disk, dist_eq_norm] using he
    obtain ⟨u, hu, hu0⟩ := (quarter : Specs.YeChenExp.Quarter.quarter_type) G y R hR hG hz
    exact hom u hu hu0
  have hq := (htwo G y R hR hG y (mem_closedBall_self (by positivity))
    v (mem_closedBall.mpr (by rw [dist_eq_norm]; linarith))).2 h |>.2
  rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm h)))] at hq
  have hupper : ‖G v - G y‖ ≤ ‖G y‖ * (4 * C * (‖v - y‖ / R)) := by
    have hh := mul_le_mul_of_nonneg_right hder (by positivity : 0 ≤ C * ‖v - y‖)
    calc
      ‖G v - G y‖ ≤ C * ‖deriv G y‖ * ‖v - y‖ := hq
      _ ≤ ‖G y‖ * (4 * C * (‖v - y‖ / R)) := by
        rw [show ‖G y‖ * (4 * C * (‖v - y‖ / R)) =
          (‖G y‖ * (C * ‖v - y‖)) / (R / 4) by field_simp]
        apply (le_div_iff₀ (by positivity : 0 < R / 4)).mpr
        convert hh using 1
        ring
  have ht := norm_sub_norm_le (G y) (G v)
  rw [norm_sub_rev] at ht
  linarith

private theorem rescaled_nonzero {c : ℂ} {r : ℕ → ℝ} {n j : ℕ} (hc : c ≠ 0)
    (hr : 0 < r n) (hj : 0 < j) (z : ℂ) : F c r (fun _ => j) n z ≠ 0 := by
  have hr' : (r n : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  apply div_ne_zero _ hr'
  rw [Function.iterate_succ_apply']
  exact mul_ne_zero hc (Complex.exp_ne_zero _)

private theorem forwardMinimum_lower {c : ℂ} {r : ℕ → ℝ} {n i : ℕ} {v : ℂ} {b : ℝ}
    (h : ∀ j ≤ i, b ≤ ‖F c r (fun _ => j) n v‖) : b ≤ forwardMinimum c r n i v :=
  Finset.le_inf' _ _ (fun j hj => h j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))

private theorem forwardMinimum_le_norm {c : ℂ} {r : ℕ → ℝ} {n i : ℕ} {v : ℂ}
    (hr : 0 < r n) : forwardMinimum c r n i v ≤ ‖v‖ := by
  have hc : (r n : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have h := Finset.inf'_le (f := fun j => ‖F c r (fun _ => j) n v‖)
    (Finset.mem_range.mpr (Nat.zero_lt_succ i) : 0 ∈ Finset.range (i + 1))
  simpa [forwardMinimum, Specs.YeChenExp.Scales.rescaledIterate, mul_div_cancel_left₀ _ hc] using h

private theorem eventually_inner_of_curry {l m : Filter ℕ} [NeBot l] {P : ℕ → Prop}
    (h : ∀ᶠ p in l.curry m, P p.2) : ∀ᶠ n in m, P n :=
  let ⟨_, hn⟩ := (Filter.eventually_curry_iff.mp h).exists
  hn

private theorem liminf_forwardMinimum {U : Specs.YeChenExp.Limits.FreeUltrafilter}
    {c : ℂ} {r : ℕ → ℝ} {i : ℕ → ℕ} {v : ℕ → ℂ} {w : ℂ} {α : ℝ}
    (hr : ∀ n, 0 < r n) (hv : Tendsto v (Specs.YeChenExp.Limits.freeFilter U) (𝓝 w))
    (hl : ∀ b < α, ∀ᶠ n in Specs.YeChenExp.Limits.freeFilter U,
      b ≤ forwardMinimum c r n (i n) (v n)) :
    α ≤ (Specs.YeChenExp.Limits.freeFilter U).liminf
      (fun n => forwardMinimum c r n (i n) (v n)) := by
  let l := Specs.YeChenExp.Limits.freeFilter U
  have : NeBot l := U.1.neBot
  have huv : ∀ᶠ n in l, forwardMinimum c r n (i n) (v n) ≤ ‖w‖ + 1 := by
    filter_upwards [hv.norm.eventually (eventually_lt_nhds (lt_add_one ‖w‖))] with n hn
    exact (forwardMinimum_le_norm (hr n)).trans hn.le
  apply le_of_forall_lt
  intro b hb
  obtain ⟨t, hbt, htα⟩ := exists_between hb
  exact hbt.trans_le (le_liminf_of_le
    ((isBoundedUnder_of_eventually_le huv).isCoboundedUnder_ge) (hl t htα))

private theorem disk_subset_of_near {a y : ℂ} {R : ℝ}
    (h : ‖y - a‖ < R) : disk y R ⊆ disk a (2 * R) := by
  intro z hz
  change dist z y < R at hz
  change dist z a < 2 * R
  rw [← dist_eq_norm] at h
  linarith [dist_triangle z y a]

private theorem univalent_mono {f : ℂ → ℂ} {a b : ℂ} {R S : ℝ}
    (h : UnivalentOn (disk a R) f) (hs : disk b S ⊆ disk a R) :
    UnivalentOn (disk b S) f :=
  ⟨⟨isOpen_ball, fun z hz => h.1.2 z (hs hz)⟩, h.2.mono hs⟩

open Specs.YeChenExp MeasureTheory Specs.YeChenExp.Limits Specs.YeChenExp.LEntries
  Specs.YeChenExp.LMarkedBranches Specs.YeChenExp.Scales in
private theorem return_prefix_at_mark
    (returns : Specs.YeChenExp.LSmallReturns.smallReturns_type) :
  ∀ {c : ℂ} {Γ E : Set ℂ} {μ : ℂ → ℂ} {U : FreeUltrafilter}
    {r : ℕ → ℝ} {α : ℝ} {ν : ProbabilityMeasure ℂ},
    MRegime.MRegime c μ → CPuzzleDef.PuzzleBoundary c Γ → IsScale U r →
    FirstEntrySource c Γ μ E → IsEntryRadius c U r α →
    IsEntryDistributionLimit c U r α E ν →
    ∀ (_m : ℕ) {w : ℂ} {x : ℕ → ℂ},
      IsMarkedEntrySequence c U r α E ν w x →
      ∀ i ∈ effectiveTimes c U r,
      let l := freeFilter U
      let a n := rescaledFirstEntry c r α n (x n)
      (∀ᶠ n in l, i n < orbitFirstEntryTime c r α n (x n)) ∧
      (∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ n in l, ∀ j ≤ i n,
        UnivalentOn (disk w ρ) (F c r (fun _ => j) n)) ∧
      ∀ b < α, ∀ᶠ n in l, b ≤ forwardMinimum c r n (i n) (a n) ∧
        b ≤ forwardMinimum c r n (i n) w := by
  intro c Γ E μ U r α ν hreg hΓ hr hE hα hν m w x hx i hi
  dsimp only
  let Q n := orbitFirstEntryTime c r α n (x n)
  let a n := rescaledFirstEntry c r α n (x n)
  let l := Specs.YeChenExp.Limits.freeFilter U
  have : NeBot l := U.1.neBot
  have hc : c ≠ 0 := hreg.1.1
  have hαpos : 0 < α := lt_trans zero_lt_one hα.1.1
  have ha : Tendsto a l (𝓝 w) := hx.2.2
  let L := l.curry l
  obtain ⟨η, hanti, hη, hηlim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have hηv : Tendsto η l (𝓝 0) := hηlim.mono_left U.2
  obtain ⟨_, D, γ, d, hd, hrow, hbranch, hinv, _, hpass⟩ :=
    returns hreg hΓ hr hE hα hν m hx U η hη hanti.antitone hηlim
  let y (p : ℕ × ℕ) := rescaledLagPoint c (x p.2) (r p.2) (Q p.2) (D p.1 p.2)
  let R (p : ℕ × ℕ) := (d / 4) * η p.1
  have hR (p : ℕ × ℕ) : 0 < R p := mul_pos (by positivity) (hη p.1)
  let rad := 3 * d / 4
  have hrad : 0 < rad := by dsimp [rad]; positivity
  have hcpt : closedBall (0 : ℂ) rad ⊆ disk 0 d :=
    closedBall_subset_ball (by dsimp [rad]; linarith)
  have hnear := affine_displacement (L := L) (w := fun p => a p.2)
    (G := γ) (e := fun p => η p.1) (R := rad)
    (Eventually.of_forall fun p => hη p.1) (show 0 < rad / 100 by positivity)
    ((tendstoLocallyUniformlyOn_iff_forall_isCompact (s := disk 0 d) isOpen_ball).mp
      hinv _ hcpt (isCompact_closedBall _ _))
  have hprefix : ∀ᶠ p in L, ∀ j ≤ i p.2,
      UnivalentOn (disk (a p.2) (2 * R p)) (F c r (fun _ => j) p.2) := by
    filter_upwards [hbranch, hnear, hpass i hi] with p hp hn hpassp j hj
    have sub : disk (a p.2) (rad * η p.1) ⊆ disk (a p.2) (d * η p.1) :=
      ball_subset_ball (mul_le_mul_of_nonneg_right (by dsimp [rad]; linarith) (hη p.1).le)
    have han : AnalyticOnNhd ℂ (γ p) (disk (a p.2) (rad * η p.1)) :=
      DifferentiableOn.analyticOnNhd
        (fun z hz => (hp.1.1.2 z (sub hz)).differentiableWithinAt) isOpen_ball
    have hsmall : ∀ z ∈ disk (a p.2) (rad * η p.1), ‖γ p z - z‖ ≤ rad * η p.1 / 100 := by
      intro z hz
      exact (hn z hz).trans_eq (by ring)
    have hu := (inverse_on_inner_disk (P := F c r (D p.1) p.2) (mul_pos hrad (hη p.1))
      han (hp.1.2.mono sub) hsmall (fun _ hz => hp.2.2 (sub hz))).1
    apply prefix_univalent (D := D p.1 p.2) (hr.1 p.2) (hj.trans hpassp.le)
    refine ⟨⟨isOpen_ball, fun z _ => rescaled_differentiable c r _ p.2 z⟩, hu.mono ?_⟩
    apply ball_subset_ball
    dsimp only [R, rad]
    nlinarith [mul_pos hd (hη p.1)]
  have hD : ∀ᶠ p in L, D p.1 p.2 ≤ Q p.2 :=
    Filter.eventually_curry_iff.mpr (.of_forall fun h =>
      ((hrow h).2.2).mono fun n hn => hn.2.1.trans hn.2.2.1)
  have haw (ε : ℝ) (hε : 0 < ε) : ∀ᶠ p in L, ‖a p.2 - w‖ < ε * η p.1 :=
    Filter.eventually_curry_iff.mpr (.of_forall fun h =>
      (Metric.tendsto_nhds.mp ha _ (mul_pos hε (hη h))).mono fun n hn => by
        simpa only [dist_eq_norm] using hn)
  have hya (ε : ℝ) (hε : 0 < ε) : ∀ᶠ p in L, ‖y p - a p.2‖ < ε * η p.1 := by
    have hh := hinv.tendsto_at (a := (0 : ℂ)) (mem_ball_self hd)
    filter_upwards [Metric.tendsto_nhds.mp hh ε hε, hbranch] with p hp hγ
    have hmark : γ p (a p.2) = y p := hγ.2.1
    change dist ((γ p (a p.2 + (η p.1 : ℂ) * 0) - a p.2) / (η p.1 : ℂ))
      (id 0) < ε at hp
    simpa [hmark, dist_eq_norm, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (hη p.1), div_lt_iff₀ (hη p.1)] using hp
  have hyw (ε : ℝ) (hε : 0 < ε) : ∀ᶠ p in L, ‖y p - w‖ < ε * η p.1 := by
    filter_upwards [hya (ε / 2) (by positivity), haw (ε / 2) (by positivity)] with p h₁ h₂
    have ht := norm_sub_le (y p - a p.2) (w - a p.2)
    rw [norm_sub_rev w, sub_sub_sub_cancel_right] at ht
    linarith
  -- Fix an outer row to retain a disk of positive radius in the inner limit.
  have huniv : ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ n in l, ∀ j ≤ i n,
      UnivalentOn (disk w ρ) (F c r (fun _ => j) n) := by
    have hh : ∀ᶠ p in L, ∀ j ≤ i p.2,
        UnivalentOn (disk w (R p)) (F c r (fun _ => j) p.2) := by
      filter_upwards [hprefix, haw (d / 4) (by positivity)] with p hp ha' j hj
      exact univalent_mono (hp j hj) (disk_subset_of_near (by simpa [norm_sub_rev] using ha'))
    obtain ⟨h, hh⟩ := (Filter.eventually_curry_iff.mp hh).exists
    exact ⟨R (h, 0), hR (h, 0), hh⟩
  have hiQ : ∀ᶠ n in l, i n < Q n := by
    apply eventually_inner_of_curry (l := l)
    exact ((hpass i hi).and hD).mono fun _ h => h.1.trans_le h.2
  refine ⟨hiQ, huniv, ?_⟩
  obtain ⟨K, hK, hmod⟩ := relative_modulus_bound
  intro b hb
  have hb0 : max b 0 < α := max_lt hb hαpos
  let τ := min (1 / 2) ((1 - max b 0 / α) / K)
  have hτ : 0 < τ := lt_min (by norm_num) (div_pos (by
    have := (div_lt_one hαpos).mpr hb0
    linarith) hK)
  have hτhalf : τ ≤ 1 / 2 := min_le_left _ _
  have hτK : K * τ ≤ 1 - max b 0 / α := by
    have := (le_div_iff₀ hK).mp (min_le_right (1 / 2) ((1 - max b 0 / α) / K))
    simpa [τ, mul_comm] using this
  obtain ⟨δ, hδ, hrec⟩ := firstEntryRecordBounds hc hE hα 1 zero_lt_one
  have hentry : ∀ᶠ p in L, ∀ t < Q p.2, α ≤ ‖(f₀ c)^[t] (x p.2) / (r p.2 : ℂ)‖ := by
    apply Filter.eventually_curry_iff.mpr
    refine Eventually.of_forall fun _ => ?_
    filter_upwards [hr.2.eventually (eventually_lt_nhds hδ)] with n hn t ht
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hr.1 n), le_div_iff₀ (hr.1 n)]
    exact ((hrec n (hr.1 n) hn (x n) (hx.2.1 n)).1 t ht).le
  have hRα : ∀ᶠ p in L, R p < α := Filter.eventually_curry_iff.mpr <|
    ((tendsto_const_nhds.mul hηv : Tendsto (fun h => (d / 4) * η h) l
      (𝓝 ((d / 4) * 0))).eventually (eventually_lt_nhds (by simpa using hαpos))).mono
      (fun _ h => .of_forall fun _ => h)
  -- The forward minima depend only on the inner index.
  apply eventually_inner_of_curry (l := l)
  filter_upwards [hprefix, hD, hpass i hi, hentry, hRα,
    hya (τ * (d / 4)) (by positivity), hyw (τ * (d / 4)) (by positivity)]
    with p hp hD' hpass' hentry' hRα' hya' hyw'
  have hay : ‖y p - a p.2‖ < τ * R p := by
    simpa only [R, mul_assoc] using hya'
  have hwy : ‖y p - w‖ < τ * R p := by
    simpa only [R, mul_assoc] using hyw'
  have hsub : disk (y p) (R p) ⊆ disk (a p.2) (2 * R p) :=
    disk_subset_of_near (hay.trans_le (by
      simpa using mul_le_mul_of_nonneg_right (hτhalf.trans (by norm_num : (1 : ℝ) / 2 ≤ 1))
        (hR p).le))
  have hyα : α ≤ ‖y p‖ := hentry' (Q p.2 - D p.1 p.2) (by omega)
  have hlower (z : ℂ) (hz : ‖y p - z‖ ≤ τ * R p) (j : ℕ) (hj : j ≤ i p.2) :
      b ≤ ‖F c r (fun _ => j) p.2 z‖ := by
    let G := F c r (fun _ => j) p.2
    have hG : UnivalentOn (disk (y p) (R p)) G := univalent_mono (hp j hj) hsub
    have hom (u : ℂ) (hu : u ∈ disk (y p) (R p)) : G u ≠ 0 := by
      rcases Nat.eq_zero_or_pos j with rfl | hj'
      · have hr' : (r p.2 : ℂ) ≠ 0 := by exact_mod_cast (hr.1 p.2).ne'
        have hu0 : u ≠ 0 := by
          rintro rfl
          have : ‖y p‖ < R p := by simpa [Specs.YeChenExp.Base.disk, dist_eq_norm] using hu
          linarith
        simpa [G, Specs.YeChenExp.Scales.rescaledIterate, mul_div_cancel_left₀ _ hr'] using hu0
      · exact rescaled_nonzero hc (hr.1 p.2) hj' u
    have hGα : α ≤ ‖G (y p)‖ := by
      dsimp [G, y]
      rw [rescaledIterate_apply_lag (hr.1 p.2)]
      exact hentry' _ (by omega)
    have hrel : ‖z - y p‖ / R p ≤ τ := by
      apply (div_le_iff₀ (hR p)).mpr
      simpa only [norm_sub_rev] using hz
    have hhalf : ‖z - y p‖ ≤ R p / 2 := by
      rw [norm_sub_rev]
      exact hz.trans (by simpa [div_eq_mul_inv, mul_comm] using
        mul_le_mul_of_nonneg_right hτhalf (hR p).le)
    have hfactor : max b 0 / α ≤ 1 - K * (‖z - y p‖ / R p) := by
      linarith [mul_le_mul_of_nonneg_left hrel hK.le]
    calc
      b ≤ max b 0 := le_max_left _ _
      _ = α * (max b 0 / α) := by field_simp
      _ ≤ ‖G (y p)‖ * (1 - K * (‖z - y p‖ / R p)) :=
        mul_le_mul hGα hfactor (by positivity)
          (hαpos.le.trans hGα)
      _ ≤ ‖G z‖ := hmod G (hR p) hG hom hhalf
  exact ⟨forwardMinimum_lower (hlower _ hay.le), forwardMinimum_lower (hlower _ hwy.le)⟩

theorem positiveWidthsZeroInfimum_conditional
    (widths : Specs.YeChenExp.LInfimum.markedWidthInfimum_type)
    (returns : Specs.YeChenExp.LSmallReturns.smallReturns_type) :
    Specs.YeChenExp.L232.positiveWidthsZeroInfimum_type := by
  intro c Γ E μ U r α ν hreg hΓ hr hE hα hν m w x hx
  let a n := rescaledFirstEntry c r α n (x n)
  have ha : Tendsto a (Specs.YeChenExp.Limits.freeFilter U) (𝓝 w) := hx.2.2
  obtain ⟨hQ, hpos, hinf, _⟩ := widths hreg hΓ hr hE hα hν m hx
  refine ⟨hQ, hpos, hinf, fun i hi => ?_⟩
  obtain ⟨hiQ, hu, lower⟩ := return_prefix_at_mark returns hreg hΓ hr hE hα hν m hx i hi
  refine ⟨hiQ, hu, ?_⟩
  exact ⟨liminf_forwardMinimum hr.1 ha (fun b hb => (lower b hb).mono fun _ => And.left),
    liminf_forwardMinimum hr.1 tendsto_const_nhds (fun b hb => (lower b hb).mono fun _ => And.right)⟩

end YeChenExp

theorem _root_.«YeChenExp».«positiveWidthsZeroInfimum» : _root_.«Specs».«YeChenExp».«L232».«positiveWidthsZeroInfimum_type» :=
  @_root_.«YeChenExp».«positiveWidthsZeroInfimum_conditional» (@_root_.«YeChenExp».«markedWidthInfimum») (@_root_.«YeChenExp».«smallReturns»)

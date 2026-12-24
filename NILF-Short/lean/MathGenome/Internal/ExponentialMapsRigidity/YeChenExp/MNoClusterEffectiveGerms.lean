import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MNoClusterEffectiveGerms
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.M153
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MAdjacent
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MAvoid
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MNoTriple
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MStarAccumulation
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.M121
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Koebe
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.KoebeLimit
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.M136
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.M152
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MDisplace
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MEntrySet
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MHalfInverse
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MRegularLaw
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MSingularSet
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MRescale
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Scales
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.NoTrapping
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Topology.Algebra.Module.Cardinality

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.M153
noncomputable section

open Filter Set Metric
open scoped Asymptotics ENNReal Topology
open Specs.YeChenExp.MRegime (MRegime)

namespace YeChenExp

open private exists_orbit_tendsto_of_mem_singularSet mem_singularSet_of_orbit_tendsto
  from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MSingularSet
open private holomorphic_rescaled from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MRegularLaw

private theorem orbit_tendsto_of_rescaledIterate_limit_at_zero
    {c : ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ} {i : ℕ → ℕ} {D : Set ℂ} {G : ℂ → ℂ}
    (hconv : Specs.YeChenExp.Limits.HolomorphicConvergesOn (freeFilter U) (fun _ => univ) D
      (rescaledIterate c r i) G) (hzero : (0 : ℂ) ∈ D) :
    Tendsto (rescaledOrbit c r i) (freeFilter U) (𝓝 (G 0)) := by
  have hunif := (hconv.2.2 isCompact_singleton (singleton_subset_iff.mpr hzero)).2
  have hpoint := hunif.tendsto_at (mem_singleton (0 : ℂ))
  simpa only [rescaledIterate_zero] using hpoint

private theorem small_disk_with_sphere_disjoint {S : Set ℂ} {w : ℂ} {ε : ℝ}
    (hS : S.Countable) (hw : w ≠ 0) (hwε : ‖w‖ < ε) :
    ∃ R : ℝ, 0 < R ∧ (0 : ℂ) ∉ closedBall w R ∧
      ball w R ⊆ ball 0 ε ∧ Disjoint (sphere w R) S := by
  let distances := (fun z => dist z w) '' S
  have hdense : Dense distancesᶜ := (hS.image (fun z => dist z w)).dense_compl ℝ
  have hpos : 0 < min ‖w‖ (ε - ‖w‖) :=
    lt_min (norm_pos_iff.mpr hw) (sub_pos.mpr hwε)
  obtain ⟨R, hR, havoid⟩ :=
    hdense.inter_open_nonempty (Ioo 0 (min ‖w‖ (ε - ‖w‖))) isOpen_Ioo
      (nonempty_Ioo.mpr hpos)
  have hRw : R < ‖w‖ := hR.2.trans_le (min_le_left _ _)
  have hRε : R < ε - ‖w‖ := hR.2.trans_le (min_le_right _ _)
  refine ⟨R, hR.1, ?_, ?_, Set.disjoint_left.mpr ?_⟩
  · intro h
    exact (not_le_of_gt hRw) (by simpa [dist_eq_norm] using mem_closedBall.mp h)
  · apply ball_subset_ball'
    rw [dist_zero_right]
    linarith
  · intro z hz hzs
    exact havoid ⟨z, hzs, mem_sphere.mp hz⟩

-- The four return estimates have already been proved in the indicated modules.
theorem no_three_marked_orbits_of_accumulation
    (hacc : Specs.YeChenExp.M121.accumulation_at_zero_type) :
    Specs.YeChenExp.MNoTriple.no_three_marked_orbits_type :=
  no_three_marked_orbits_conditional hacc

theorem disk_avoidance_of_no_three_marked_orbits
    (htriple : Specs.YeChenExp.MNoTriple.no_three_marked_orbits_type) :
    Specs.YeChenExp.MAvoid.disk_avoidance_type :=
  disk_avoidance_conditional htriple

theorem adjacent_return_bound_of_avoidance
    (havoid : Specs.YeChenExp.MAvoid.disk_avoidance_type)
    (htriple : Specs.YeChenExp.MNoTriple.no_three_marked_orbits_type) :
    Specs.YeChenExp.MAdjacent.adjacent_return_bound_type :=
  adjacent_return_bound_of_no_three_marked_orbits havoid htriple

theorem singularCandidateSet_accumulation_of_adjacent
    (hadj : Specs.YeChenExp.MAdjacent.adjacent_return_bound_type) :
    Specs.YeChenExp.MStarAccumulation.singularCandidateSet_accumulation_type :=
  singularCandidateSet_accumulation_conditional hadj

open private exists_rescaled_inverse from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.M152

/-- A marked inverse over a disk about the image of zero gives uniform
univalence and slope bounds for the forward iterate. Disk avoidance bounds
the derivative of its reciprocal, and the quarter theorem and absence of
attracting cycles bound the inverse derivative. -/
private theorem marked_inverse_forward_bounds
    {c : ℂ} {μ : ℂ → ℂ} (hc : MRegime c μ)
    {r : ℕ → ℝ} {j : ℕ → ℕ} {n : ℕ} (hr : 0 < r n) (hj : 0 < j n)
    {x : ℂ} {B d k t : ℝ} (hB : 0 < B) (hd : 0 < d) (hk : 0 < k) (ht : 0 < t)
    (hx : rescaledIterate c r j n 0 = x) (hxB : ‖x‖ ≤ B)
    (hballB : ball x t ⊆ ball (0 : ℂ) (B + 1))
    (havoid : ∀ z ∈ ball (0 : ℂ) d, k ≤ ‖rescaledIterate c r j n z‖)
    {J : ℂ → ℂ} (hJ : UnivalentOn (ball x t) J) (hJx : J x = 0)
    (hinv : RightInvOn J (rescaledIterate c r j n) (ball x t)) :
    let C := (2 * k⁻¹ / d) * B ^ 2
    let ρ := t * (1 + C)⁻¹ / 4
    UnivalentOn (ball 0 ρ) (rescaledIterate c r j n) ∧
      t / (4 * (B + 1)) ≤ ‖deriv (rescaledIterate c r j n) 0‖ ∧
      ‖deriv (rescaledIterate c r j n) 0‖ ≤ C := by
  dsimp only
  let F := rescaledIterate c r j n
  let C := (2 * k⁻¹ / d) * B ^ 2
  have hC : 0 < C := by dsimp [C]; positivity
  have hF : Differentiable ℂ F := fun z => (holomorphic_rescaled c r j n).2 z (mem_univ z)
  have hFn (z : ℂ) (hz : z ∈ ball 0 d) : F z ≠ 0 :=
    norm_pos_iff.mp (hk.trans_le (havoid z hz))
  have hF0 := hFn 0 (mem_ball_self hd)
  have hrecip : ‖deriv (fun z => (F z)⁻¹) 0‖ ≤ 2 * k⁻¹ / d := by
    apply Complex.norm_deriv_le_div_of_mapsTo_ball ?_ ?_ hd
    · exact fun z hz => ((hF z).inv (hFn z hz)).differentiableWithinAt
    · intro z hz
      rw [mem_closedBall, dist_eq_norm]
      calc
        ‖(F z)⁻¹ - (F 0)⁻¹‖ ≤ ‖(F z)⁻¹‖ + ‖(F 0)⁻¹‖ := norm_sub_le _ _
        _ ≤ 2 * k⁻¹ := by
          rw [norm_inv, norm_inv, two_mul]
          exact add_le_add (inv_anti₀ hk (havoid z hz))
            (inv_anti₀ hk (havoid 0 (mem_ball_self hd)))
  have hxF : F 0 = x := hx
  have hder : ‖deriv F 0‖ ≤ C := by
    change ‖deriv F⁻¹ 0‖ ≤ _ at hrecip
    rw [((hF 0).hasDerivAt.inv hF0).deriv, norm_div, norm_neg, norm_pow] at hrecip
    exact ((div_le_iff₀ (pow_pos (norm_pos_iff.mpr hF0) 2)).mp hrecip).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hxF.symm ▸ hxB) 2)
        (by positivity))
  have hcomp : deriv F 0 * deriv J x = 1 := by
    have he : (F ∘ J) =ᶠ[𝓝 x] id :=
      Filter.mem_of_superset (ball_mem_nhds x ht) (fun z hz => hinv hz)
    have h := ((hF (J x)).hasDerivAt.comp x (hJ.1.2 x (mem_ball_self ht)).hasDerivAt)
    have hh := (h.congr_of_eventuallyEq he.symm).deriv
    simpa only [deriv_id, hJx] using hh.symm
  have hprod : ‖deriv F 0‖ * ‖deriv J x‖ = 1 := by
    simpa only [norm_mul, norm_one] using congrArg norm hcomp
  let s := t * ‖deriv J x‖ / 4
  have hquarter : ball 0 s ⊆ J '' ball x t := by
    have h := quarter J x t ht hJ
    rwa [hJx] at h
  have hs : s ≤ B + 1 := by
    by_contra! hlarge
    apply no_trapping_affine
      (not_hyperbolic_of_all_repelling (c := ⟨c, hc.1.1⟩) hc.1.2.2.1)
      hj (Complex.ofReal_ne_zero.mpr hr.ne') (show 0 < B + 1 by positivity)
      (a := 0) (x := 0)
    intro z hz
    obtain ⟨y, hy, hyz⟩ := hquarter (closedBall_subset_ball hlarge hz)
    have hyB := mem_ball_zero_iff.mp (hballB hy)
    have hyF : F z = y := hyz ▸ hinv hy
    have hzF : ‖F z‖ < B + 1 := hyF.symm ▸ hyB
    have hmap : f c = Specs.YeChenExp.Exp.f c := rfl
    simpa only [zero_add, sub_zero, mem_ball_zero_iff, F, rescaledIterate, ← hmap] using hzF
  have hlow : (1 + C)⁻¹ ≤ ‖deriv J x‖ := by
    apply (inv_le_iff_one_le_mul₀ (by positivity : 0 < 1 + C)).mpr
    nlinarith [norm_nonneg (deriv J x)]
  have hρs : t * (1 + C)⁻¹ / 4 ≤ s := by
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlow ht.le) (by norm_num)
  refine ⟨⟨⟨isOpen_ball, fun z _ => hF z⟩, ?_⟩, ?_, hder⟩
  · intro z hz u hu he
    obtain ⟨y, hy, rfl⟩ := hquarter (ball_subset_ball hρs hz)
    obtain ⟨v, hv, rfl⟩ := hquarter (ball_subset_ball hρs hu)
    rw [hinv hy, hinv hv] at he
    rw [he]
  · apply (div_le_iff₀ (by positivity : 0 < 4 * (B + 1))).mpr
    have ht' : t * ‖deriv J x‖ ≤ 4 * (B + 1) := by dsimp [s] at hs; linarith
    calc
      t = (t * ‖deriv J x‖) * ‖deriv F 0‖ := by rw [mul_assoc, mul_comm ‖deriv J x‖, hprod, mul_one]
      _ ≤ _ := by simpa only [mul_comm] using mul_le_mul_of_nonneg_right ht' (norm_nonneg (deriv F 0))

/-- A disk with singular-set-free boundary gives an effective first-visit
germ using disk avoidance. The inverse estimates use only the orbit and
repelling periodic points. -/
private theorem first_visit_effective_germ
    (havoid : Specs.YeChenExp.MAvoid.disk_avoidance_type)
    {c : ℂ} {μ : ℂ → ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ} (hc : MRegime c μ)
    (hr : IsScale U r) {δ : ℝ} (hδ : 0 < δ) {w : ℂ} {R : ℝ} (hR : 0 < R)
    (hzero : (0 : ℂ) ∉ closedBall w R)
    (hmeet : (ball w R ∩ cutoffSingularSet c U r δ).Nonempty)
    (hdisj : Disjoint (sphere w R) (cutoffSingularSet c U r δ)) :
    ∃ (j : ℕ → ℕ) (p : ℂ) (ρ : ℝ) (G : ℂ → ℂ),
      j ∈ effectiveTimes c U r ∧ (∀ᶠ n in freeFilter U, 0 < j n) ∧ p ∈ ball w R ∧
      0 < ρ ∧ UnivalentOn (ball 0 ρ) G ∧ G 0 = p ∧
      HolomorphicConvergesOn (freeFilter U) (fun _ => univ) (ball 0 ρ)
        (rescaledIterate c r j) G := by
  classical
  let N := cutoffTime c r δ
  obtain ⟨q, hq, hqS⟩ := hmeet
  obtain ⟨i, hi, hti⟩ := exists_orbit_tendsto_of_mem_singularSet
    (show q ∈ singularSet c U r N from hqS)
  let P (n k : ℕ) : Prop :=
    1 ≤ k ∧ k ≤ N n ∧ rescaledOrbit c r (fun _ => k) n ∈ closedBall w R
  let j (n : ℕ) : ℕ := if h : ∃ k, P n k then Nat.find h else 0
  have hex : ∀ᶠ n in freeFilter U, ∃ k, P n k := by
    filter_upwards [hi, hti.eventually (isOpen_ball.mem_nhds hq)] with n hn hm
    exact ⟨i n, hn.1, hn.2, ball_subset_closedBall hm⟩
  have hfirst : ∀ᶠ n in freeFilter U, P n (j n) ∧ ∀ k < j n, ¬ P n k := by
    filter_upwards [hex] with n hn
    simpa only [j, dite_eq_left hn] using
      And.intro (Nat.find_spec hn) (fun k hk => Nat.find_min hn hk)
  have hmarked : ∀ᶠ n in freeFilter U, rescaledOrbit c r j n ∈ closedBall w R :=
    hfirst.mono fun n hn => hn.1.2.2
  obtain ⟨p, hp, htp⟩ := (isCompact_closedBall w R).ultrafilter_le_nhds
    (U.1.map (rescaledOrbit c r j)) (le_principal_iff.mpr hmarked)
  have htp : Tendsto (rescaledOrbit c r j) (freeFilter U) (𝓝 p) := htp
  have hpS : p ∈ cutoffSingularSet c U r δ :=
    mem_singularSet_of_orbit_tendsto (hfirst.mono fun _ hn => ⟨hn.1.1, hn.1.2.1⟩) htp
  have hpR : p ∈ ball w R := by
    refine mem_ball.mpr ((mem_closedBall.mp hp).lt_of_ne ?_)
    intro he
    exact Set.disjoint_left.mp hdisj (mem_sphere.mpr he) hpS
  let t := (R - dist p w) / 2
  have ht : 0 < t := by dsimp [t]; linarith [mem_ball.mp hpR]
  have hevent : ∀ᶠ n in freeFilter U, rescaledOrbit c r j n ∈ ball p t :=
    htp.eventually (ball_mem_nhds _ ht)
  obtain ⟨κ, hκ, hav⟩ := havoid c μ hc
  let k := κ * δ
  have hk : 0 < k := mul_pos hκ hδ
  let B := ‖w‖ + R
  have hB : 0 < B := by dsimp [B]; positivity
  let C := (2 * k⁻¹ / k) * B ^ 2
  have hC : 0 < C := by dsimp [C]; positivity
  let ρ := t * (1 + C)⁻¹ / 4
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  let L := t / (4 * (B + 1))
  have hL : 0 < L := by dsimp [L]; positivity
  have hnorm {y : ℂ} (hy : y ∈ closedBall w R) : ‖y‖ ≤ B := by
    rw [mem_closedBall, dist_eq_norm] at hy
    calc
      ‖y‖ ≤ ‖y - w‖ + ‖w‖ := by simpa only [sub_add_cancel] using norm_add_le (y - w) w
      _ ≤ B := by dsimp [B]; linarith
  have hF : ∀ᶠ n in freeFilter U,
      UnivalentOn (ball 0 ρ) (rescaledIterate c r j n) ∧
        L ≤ ‖deriv (rescaledIterate c r j n) 0‖ ∧
        ‖deriv (rescaledIterate c r j n) 0‖ ≤ C := by
    filter_upwards [hfirst, hevent] with n hn hnear
    let x := rescaledOrbit c r j n
    have hsub : ball x t ⊆ ball w R := by
      apply ball_subset_ball'
      have htri := dist_triangle x p w
      have hxnear := mem_ball.mp hnear
      change dist x p < t at hxnear
      dsimp [t] at hxnear ⊢
      linarith
    have hx : x ∈ ball w R := hsub (mem_ball_self ht)
    have hmark : ∀ m < j n, rescaledOrbit c r (fun _ => m) n ∉ ball w R := by
      intro m hm hv
      by_cases h0 : m = 0
      · subst m
        apply hzero
        apply ball_subset_closedBall
        simpa [rescaledOrbit, a] using hv
      · exact hn.2 m hm ⟨by omega, hm.le.trans hn.1.2.1, ball_subset_closedBall hv⟩
    obtain ⟨J, hJu, hJx, hinv⟩ := exists_rescaled_inverse hc.1.1
      (hr.1 n).ne' hx hmark (rescaledIterate_zero c r j n)
    have hb := (le_cutoffTime_iff c r δ n (j n) hc.2 (hr.1 n) hδ).mp hn.1.2.1
    have hb' : δ * r n ≤ (b c (j n)).toReal := by
      have hfin := b_finite c hn.1.1
      simpa [ENNReal.toReal_ofReal (mul_nonneg hδ.le (hr.1 n).le)] using
        ENNReal.toReal_mono hfin.ne hb
    have hsmall (z : ℂ) (hz : z ∈ ball (0 : ℂ) k) :
        k ≤ ‖rescaledIterate c r j n z‖ := by
      have hmax := (mul_le_mul_of_nonneg_left hb' hκ.le).trans
        (hav (j n) (j n) hn.1.1 le_rfl ((r n : ℂ) * z))
      have hz' : (r n) * ‖z‖ < k * r n := by
        rw [mul_comm k]
        exact mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hz) (hr.1 n)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr.1 n).le, ← mul_assoc] at hmax
      have hle := (le_max_iff.mp hmax).resolve_left (not_le_of_gt hz')
      change k ≤ ‖(f c)^[j n] ((r n : ℂ) * z) / (r n : ℂ)‖
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hr.1 n).le, le_div_iff₀ (hr.1 n)]
      exact hle
    exact marked_inverse_forward_bounds hc (hr.1 n) hn.1.1 hB hk hk ht
      (rescaledIterate_zero c r j n) (hnorm (ball_subset_closedBall hx))
      (fun y hy => mem_ball_zero_iff.mpr
        ((hnorm (ball_subset_closedBall (hsub hy))).trans_lt (by linarith)))
      hsmall ⟨⟨isOpen_ball, fun z hz => hJu.1.2 _ (hsub hz)⟩, hJu.2.mono hsub⟩
      hJx (fun z hz => hinv (hsub hz))
  have hDom : D12Complex.IsDomain (ball (0 : ℂ) ρ) :=
    ⟨⟨0, mem_ball_self hρ⟩, isOpen_ball, (convex_ball 0 ρ).isPreconnected⟩
  let A := {z : ℂ | L ≤ ‖z‖ ∧ ‖z‖ ≤ C}
  have hAc : IsCompact A := by
    apply (isCompact_closedBall (0 : ℂ) C).of_isClosed_subset
    · exact (isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)
    · exact fun z hz => mem_closedBall_zero_iff.mpr hz.2
  have hA0 : (0 : ℂ) ∉ A := fun h => (not_le_of_gt hL) (by simpa using h.1)
  obtain ⟨G, hGu, hG0, _, hconv⟩ := koebe_marked_ultralimit U (fun _ => ball 0 ρ)
    (ball 0 ρ) (rescaledIterate c r j) (fun _ => 0) 0 (closedBall w R) A hDom
    (mem_ball_self hρ) tendsto_const_nhds (isCompact_closedBall _ _) hAc hA0
    (by
      filter_upwards [hF, hmarked] with n hf hm
      exact ⟨hf.1, (rescaledIterate_zero c r j n).symm ▸ hm, hf.2⟩)
    (fun _ _ hsub => Eventually.of_forall fun _ => hsub)
  have hconv' : HolomorphicConvergesOn (freeFilter U) (fun _ => univ) (ball 0 ρ)
      (rescaledIterate c r j) G :=
    ⟨hconv.1, Eventually.of_forall (holomorphic_rescaled c r j),
      fun _ hK hsub => ⟨Eventually.of_forall fun _ => subset_univ _, (hconv.2.2 hK hsub).2⟩⟩
  have hGp : G 0 = p := by
    let : NeBot (freeFilter U) := U.1.neBot
    exact tendsto_nhds_unique (orbit_tendsto_of_rescaledIterate_limit_at_zero hconv'
      (mem_ball_self hρ)) htp
  exact ⟨j, p, ρ, G, (mem_effectiveTimes_iff_eventually_le_cutoffTime c U r j hc.2 hr).mpr
    ⟨δ, hδ, hfirst.mono fun _ h => h.1.2.1⟩,
    hfirst.mono (fun _ hn => hn.1.1), hpR, hρ, hGu, hGp, hconv'⟩

/-- Under cutoff countability, effective first visits give arbitrarily
small nonzero values of univalent limit germs at zero. -/
theorem exists_small_effective_germ_conditional
    (hcount : Specs.YeChenExp.M153.countability_and_exclusion_of_identity_limits_type) :
    Specs.YeChenExp.MNoClusterEffectiveGerms.exists_small_effective_germ_type := by
  have havoid := disk_avoidance
  have hstar := singularCandidateSet_accumulation
  intro c μ U r hc hr ε hε
  obtain ⟨w, ⟨hwε, hwS⟩, hw0⟩ := accPt_iff_nhds.mp (hstar c μ U r hc hr).2.2
    (ball 0 ε) (ball_mem_nhds _ hε)
  have hwUnion : w ∈ ⋃ δ : Specs.YeChenExp.MSingularSet.PositiveRational,
      cutoffSingularSet c U r (δ.1 : ℝ) :=
    (mem_insert_iff.mp hwS).resolve_left hw0
  obtain ⟨δ, hwδ⟩ := mem_iUnion.mp hwUnion
  have hδ : 0 < (δ.1 : ℝ) := by exact_mod_cast δ.2
  obtain ⟨R, hR, h0R, hsmall, hdisj⟩ :=
    small_disk_with_sphere_disjoint ((hcount c μ U r hc hr).2.1 _ hδ)
      hw0 (mem_ball_zero_iff.mp hwε)
  obtain ⟨j, p, ρ, G, hj, hjpos, hp, hρ, hGu, hGp, hconv⟩ :=
    first_visit_effective_germ havoid hc hr hδ hR h0R ⟨w, mem_ball_self hR, hwδ⟩ hdisj
  have hp0 : p ≠ 0 := fun heq => h0R (heq ▸ ball_subset_closedBall hp)
  refine ⟨j, ρ, G, hj, hjpos, hρ, hGu.2, ?_, ?_, hconv⟩
  · rw [hGp]
    exact norm_pos_iff.mpr hp0
  · rw [hGp]
    exact mem_ball_zero_iff.mp (hsmall hp)

end YeChenExp

theorem _root_.«YeChenExp».«exists_small_effective_germ» : _root_.«Specs».«YeChenExp».«MNoClusterEffectiveGerms».«exists_small_effective_germ_type» :=
  @_root_.«YeChenExp».«exists_small_effective_germ_conditional» (@_root_.«YeChenExp».«countability_and_exclusion_of_identity_limits»)

import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MPreGermInverseLimit
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.KoebeLimit
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.NormalUltra
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Quarter
import Batteries.Tactic.OpenPrivate

open Filter Function Metric Set D12Complex
open scoped Topology

namespace YeChenExp

open Specs.YeChenExp.Limits (freeFilter)
open private tendsto_at_moving_point from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.KoebeLimit
open private holomorphic_iteratedDeriv from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.NormalUltra

private theorem bounded_holomorphic_ultralimit (U : FreeUltrafilter) (O : ℕ → Set ℂ)
    (D : Set ℂ) (g : ℕ → ℂ → ℂ) (hD : IsDomain D)
    (hh : ∀ᶠ n in freeFilter U, HolomorphicOn (O n) (g n))
    (hb : ∀ K : Set ℂ, IsCompact K → K ⊆ D → ∃ M : ℝ, 0 ≤ M ∧
      ∀ᶠ n in freeFilter U, K ⊆ O n ∧ ∀ z ∈ K, ‖g n z‖ ≤ M) :
    ∃ G, HolomorphicConvergesOn (freeFilter U) O D g G := by
  let _ : NeBot (freeFilter U) := U.1.neBot
  obtain ⟨S, hS⟩ := spherical_ultralimit_of_bounded U O D g hD hh
    (fun K hK hKD => (hb K hK hKD).imp fun _ h => h.2)
  have hfinite : ¬ EqOn S (fun _ => sphereInfty) D := by
    intro h
    obtain ⟨z, hz⟩ := hD.1
    obtain ⟨M, hM, hbound⟩ := hb {z} isCompact_singleton (singleton_subset_iff.mpr hz)
    have hpos : 0 < 1 / Real.sqrt (1 + M ^ 2) := by positivity
    obtain ⟨n, hn, hc⟩ := (hbound.and
      ((hS {z} isCompact_singleton (singleton_subset_iff.mpr hz)).2 _ hpos)).exists
    have hcz := hc z (mem_singleton z)
    change Chordal.chordal (S z) (sphereFinite (g n z)) < _ at hcz
    rw [h hz, (Chordal.chordal_infty.2 (g n z)).2] at hcz
    have hden : Real.sqrt (1 + ‖g n z‖ ^ 2) ≤ Real.sqrt (1 + M ^ 2) := by
      apply Real.sqrt_le_sqrt
      gcongr
      exact hn.2 z (mem_singleton z)
    exact (not_lt_of_ge (one_div_le_one_div_of_le (by positivity) hden)) hcz
  exact ⟨_, ((finite_spherical_ultralimit U O D g S hD hh hS).resolve_right hfinite).2⟩

private theorem germ_of_bounded_inverse :
  ∀ (U : FreeUltrafilter) (F J : ℕ → ℂ → ℂ) (a b : ℕ → ℂ) (ζ : ℂ) (R : ℝ),
    0 < R →
    Tendsto a (freeFilter U) (𝓝 ζ) →
    Tendsto b (freeFilter U) (𝓝 ζ) →
    (∀ᶠ n in freeFilter U, ‖deriv (F n) (b n)‖ ≤ 16) →
    (∀ᶠ n in freeFilter U,
      Differentiable ℂ (F n) ∧ Specs.YeChenExp.Base.UnivalentOn (ball (a n) R) (J n) ∧
      RightInvOn (J n) (F n) (ball (a n) R) ∧ J n (a n) = b n) →
    ∃ (η : ℝ) (G : ℂ → ℂ), 0 < η ∧
      (∀ᶠ n in freeFilter U, Specs.YeChenExp.Base.UnivalentOn (ball ζ η) (F n)) ∧
      Specs.YeChenExp.Limits.HolomorphicConvergesOn (freeFilter U) (fun _ => ball ζ η) (ball ζ η) F G ∧
      G ζ = ζ := by
  intro U F J a b ζ R hR ha hb hd hbranch
  have : NeBot (freeFilter U) := U.val.neBot
  let η := R / 128
  have hη : 0 < η := by dsimp [η]; positivity
  have hnorm : ∀ᶠ n in freeFilter U, 1 / 16 ≤ ‖deriv (J n) (a n)‖ := by
    filter_upwards [hbranch, hd] with n hn hd'
    have hx := mem_ball_self (x := a n) hR
    have heq : F n ∘ J n =ᶠ[𝓝 (a n)] id :=
      Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨ball (a n) R, isOpen_ball.mem_nhds hx, fun _ hz => hn.2.2.1 hz⟩
    have hcomp := (hn.1 (J n (a n))).hasDerivAt.comp (a n)
      (hn.2.1.1.2 (a n) hx).hasDerivAt
    have hmul : deriv (F n) (b n) * deriv (J n) (a n) = 1 := by
      rw [← hn.2.2.2, ← hcomp.deriv, heq.deriv_eq, deriv_id]
    have he := congrArg norm hmul
    rw [norm_mul, norm_one] at he
    linarith only [he, mul_le_mul_of_nonneg_right hd' (norm_nonneg (deriv (J n) (a n)))]
  have hdata : ∀ᶠ n in freeFilter U,
      Specs.YeChenExp.Base.UnivalentOn (ball ζ η) (F n) ∧
      MapsTo (F n) (ball ζ η) (ball (a n) R) := by
    filter_upwards [hbranch, hnorm, hb.eventually (ball_mem_nhds ζ hη)] with n hn hdn hbn
    have hsub : ball ζ η ⊆ J n '' ball (a n) R := by
      intro z hz
      apply quarter (J n) (a n) R hR hn.2.1
      change dist z (J n (a n)) < R * ‖deriv (J n) (a n)‖ / 4
      rw [hn.2.2.2]
      have hz' := mem_ball.mp hz
      have hb' := mem_ball.mp hbn
      have hsum := dist_triangle_right z (b n) ζ
      have hmul := mul_le_mul_of_nonneg_left hdn hR.le
      dsimp [η] at hz' hb'
      linarith
    refine ⟨⟨⟨isOpen_ball, fun z _ => hn.1 z⟩, ?_⟩, ?_⟩
    · intro z hz v hv he
      obtain ⟨z', hz', rfl⟩ := hsub hz
      obtain ⟨v', hv', rfl⟩ := hsub hv
      rw [hn.2.2.1 hz', hn.2.2.1 hv'] at he
      rw [he]
    · intro z hz
      obtain ⟨z', hz', rfl⟩ := hsub hz
      rwa [hn.2.2.1 hz']
  let D := ball ζ η
  have hx : ζ ∈ D := mem_ball_self hη
  have hD : IsDomain D := ⟨⟨ζ, hx⟩, isOpen_ball, isPreconnected_ball⟩
  have hFa : (fun n => F n (b n)) =ᶠ[freeFilter U] a :=
    hbranch.mono fun n hn => by
      change F n (b n) = a n
      rw [← hn.2.2.2]
      exact hn.2.2.1 (mem_ball_self hR)
  have hFaLim := ha.congr' hFa.symm
  obtain ⟨G, hG⟩ := bounded_holomorphic_ultralimit U (fun _ => D) D F hD
    (hdata.mono fun _ hn => hn.1.1) (by
      intro K _ hKD
      refine ⟨R + ‖ζ‖ + 1, by positivity, ?_⟩
      filter_upwards [hdata, ha.norm.eventually_lt_const (lt_add_one ‖ζ‖)] with n hn han
      refine ⟨hKD, fun z hz => ?_⟩
      have hv := mem_ball.mp (hn.2 (hKD hz))
      rw [dist_eq_norm] at hv
      linarith [norm_le_norm_sub_add (F n z) (a n)])
  let K := closedBall ζ (η / 2)
  have hK : K ⊆ D := closedBall_subset_ball (half_lt_self hη)
  have hKn : K ∈ 𝓝 ζ := closedBall_mem_nhds _ (half_pos hη)
  have hval := tendsto_at_moving_point (hG.2.2 (isCompact_closedBall _ _) hK).2 hKn hb
    (hG.1.2 ζ hx).continuousAt
  exact ⟨η, G, hη, hdata.mono (fun _ hn => hn.1), hG, tendsto_nhds_unique hval hFaLim⟩

theorem germ_of_uniform_inverse :
    Specs.YeChenExp.MPreGermInverseLimit.germ_of_uniform_inverse_type := by
  intro U F J a b ζ R hR ha hb hd hbranch
  have : NeBot (freeFilter U) := U.val.neBot
  obtain ⟨η, G, hη, hF, hG, hfix⟩ := germ_of_bounded_inverse U F J a b ζ R hR ha hb
    ((hd.norm.eventually_lt_const (by norm_num : ‖(1 : ℂ)‖ < 16)).mono fun _ hn => hn.le)
    hbranch
  let D := ball ζ η
  have hx : ζ ∈ D := mem_ball_self hη
  have hD : IsDomain D := ⟨⟨ζ, hx⟩, isOpen_ball, isPreconnected_ball⟩
  let K := closedBall ζ (η / 2)
  have hK : K ⊆ D := closedBall_subset_ball (half_lt_self hη)
  have hKn : K ∈ 𝓝 ζ := closedBall_mem_nhds _ (half_pos hη)
  have hder : TendstoUniformlyOn (fun n => deriv (F n)) (deriv G)
      (freeFilter U) K := by
    simpa only [iteratedDeriv_one] using
      (iteratedDeriv_compactConvergesOn _ _ _ _ _ hG 1 (isCompact_closedBall _ _) hK).2
  have hcont : ContinuousAt (deriv G) ζ := by
    simpa only [iteratedDeriv_one] using
      ((holomorphic_iteratedDeriv hG.1 1).2 ζ hx).continuousAt
  have hdG := tendsto_nhds_unique (tendsto_at_moving_point hder hKn hb hcont) hd
  refine ⟨η, G, hη, hF, hG, ⟨hG.1, ?_⟩, hfix, hdG⟩
  apply (injective_or_constant_ultralimit U (fun _ => D) D F G hD hG ?_).resolve_right
  · rintro ⟨c, hc⟩
    have heq : G =ᶠ[𝓝 ζ] fun _ => c :=
      (show ∀ᶠ z in 𝓝 ζ, z ∈ D from hD.2.1.mem_nhds hx).mono fun _ hz => hc hz
    have hz := heq.deriv_eq
    simp [hdG] at hz
  · intro L hL hLD
    exact hF.mono fun _ hn => hn.2.mono hLD

end YeChenExp

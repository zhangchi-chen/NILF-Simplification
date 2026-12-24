import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtCriticalTargets

open Filter Set Function Metric
open scoped Topology

namespace YeChenII

open DiskSpec (sphereFinite)
open RatdefsSpec (Rat ratIterate)
open LagSpec (affineLagChart affineLagReturn)
open DegreeDefsSpec (criticalSet)

open private targetCenterExp affineFinite twoSamples two_point_critical_orbit
  affineCoordinate affineCoordinate_finite affineCoordinate_differentiable affineFinite_embedding
  iterateHolomorphic
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtCriticalTargets

/-- The forward argument only needs the time-one horizon. -/
theorem criticalTargets_time_one :
  ∀ {ι : Type*} {d : ℕ} (l : Filter ι) (f : Rat d)
    (y s : ι → ℂ) (hs : ∀ n, s n ≠ 0) (p : ι → ℕ)
    (ε : ι → ℝ) (v : ℂ) (m : ι → ℂ → ℂ),
    LagSpec.AffineLagHypotheses f s p →
    (∀ᶠ n in l, 0 < ε n) →
    Tendsto ε l (𝓝 0) →
    ‖v‖ = 1 →
    (∀ K : Set ℂ, IsCompact K → ∀ δ : ℝ, 0 < δ → ∀ᶠ n in l,
      ∀ z ∈ K,
        affineLagReturn f (affineLagChart (y n) (s n) (hs n)) (p n)
          (sphereFinite z) = sphereFinite (m n z) ∧
        ‖m n z - z - (ε n : ℂ) * v * Complex.exp z‖ ≤ δ * ε n) →
    ∀ j : ℤ, ∀ᶠ n in l,
      ∃ c ∈ criticalSet univ f.val, ∃ t : ℕ, 1 ≤ t ∧
        t ≤ p n * ⌊1 / ε n⌋₊ ∧
        ratIterate f t c ∈
          (fun z : ℂ => sphereFinite (y n + s n * z)) ''
            Metric.ball
              (Complex.I * (((2 * (j : ℝ) + 1) * Real.pi - v.arg : ℝ) : ℂ))
              (1 / 10 : ℝ) := by
  intro ι d l f y s hs p ε v m hdata hpos hlim hv hfit j
  let a := Complex.I * (((2 * (j : ℝ) + 1) * Real.pi - v.arg : ℝ) : ℂ)
  let b := a + 40
  have hsmall := hlim.eventually_lt_const (show (0:ℝ) < (1/1000000) / Real.exp 40 by positivity)
  filter_upwards [hpos, hsmall, hlim.eventually_lt_const one_pos,
    hfit (closedBall a (40+3)) (isCompact_closedBall _ _) (1/1000000) (by norm_num)]
    with n hn he he1 hlocal
  let L := ⌊1 / ε n⌋₊
  let k := p n * L
  have hL : 1 ≤ L := (Nat.le_floor_iff (by positivity)).mpr (by
    rw [Nat.cast_one, le_div_iff₀ hn, one_mul]
    exact he1.le)
  let E := affineFinite (y n) (s n)
  have hflow := twoSamples (f.val^[p n]) E (targetCenterExp v hv j) hn
    ((lt_div_iff₀ (Real.exp_pos 40)).mp he).le (by
      intro z hz
      obtain ⟨h₁, h₂⟩ := hlocal z hz
      refine ⟨m n z, ?_, by linarith⟩
      apply_fun LagSpec.affineLagChart (y n) (s n) (hs n) at h₁
      exact (Equiv.apply_symm_apply _ _).symm.trans h₁)
  dsimp only at hflow
  rw [← iterate_mul] at hflow
  obtain ⟨⟨x,hx,hFx⟩,hnear⟩ := hflow
  let H := fun u => affineCoordinate (y n) (s n) ((f.val^[k]) (E u))
  have data : ∀ z ∈ closedBall b (1/10), (f.val^[k]) (E z) = E (H z) ∧
      DifferentiableAt ℂ H z ∧ ‖H z - a‖ ≤ 1/100000 := by
    intro z hz
    obtain ⟨w,hw,hw'⟩ := hnear z hz
    have e : H z = w := by dsimp [H,k,L]; rw [hw', affineCoordinate_finite _ _ (hs n)]
    refine ⟨e.symm ▸ hw', affineCoordinate_differentiable (iterateHolomorphic f k)
      (mem_univ _) ?_, ?_⟩
    · rw [show (f.val^[k]) (affineFinite (y n) (s n) z) = E w from hw']
      exact OnePoint.coe_ne_infty _
    · rw [e, ← dist_eq_norm]; exact hw
  have bd := data b (mem_closedBall_self (by norm_num))
  have hsub : ball (H b) (1/20) ⊆ ball a (1/10) := by
    intro z hz
    exact (dist_triangle z (H b) a).trans_lt (by
      linarith [mem_ball.mp hz, show dist (H b) a ≤ 1/100000 by rw [dist_eq_norm]; exact bd.2.2])
  have homit : (f.val^[k]) (E a) ∉ E '' ball (H b) (1/20) := by
    rintro ⟨w,hw,hw'⟩
    have : w = x := (affineFinite_embedding _ _ (hs n)).injective (hw'.trans hFx)
    exact (not_lt_of_ge hx) (this ▸ mem_ball.mp (hsub hw))
  have sm : 4 * dist a b * ‖deriv H b‖ < 1/20 := by
    have hc := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
      (f := fun u => H u - a) (c := b) (R := 1/10) (C := 1/100000) (by norm_num)
      (DifferentiableOn.diffContOnCl (by
        rw [closure_ball _ (by norm_num : (1/10:ℝ) ≠ 0)]
        exact fun z hz => ((data z hz).2.1.sub_const a).differentiableWithinAt))
      (fun z hz => (data z (sphere_subset_closedBall hz)).2.2)
    rw [deriv_sub_const] at hc
    have : dist a b = 40 := by
      rw [dist_comm, dist_eq_norm, show b = a+40 by rfl, add_sub_cancel_left]; norm_num
    rw [this]; linarith
  obtain ⟨c, hc, t, ht, ht', hmem⟩ := two_point_critical_orbit f (hs n) hdata.2.1
    (Nat.mul_pos (hdata.2.2.2 n) hL) (by norm_num : (0:ℝ) < 1/20) H
    (by filter_upwards [closedBall_mem_nhds b (by norm_num : (0:ℝ) < 1/10)]
        with z hz using (data z hz).1) homit bd.2.1 sm
  exact ⟨c,hc,t,ht,ht',Set.image_mono hsub hmem⟩

end YeChenII

#print axioms YeChenII.criticalTargets_time_one

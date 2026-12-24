import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtCriticalTargets

open Set Filter Function Metric Topology
open scoped Topology

namespace YeChenII

open private affineFinite affineFinite_embedding inverseOnAffineDisk
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtCriticalTargets

/-- A two-point test for a critical orbit. Only a local affine formula near b is
needed. The omission and the differential estimate are finite-time hypotheses. -/
theorem two_point_critical_orbit {d : ℕ} (f : Rat d) {y s a b : ℂ} (hs : s ≠ 0)
    (hinfty : DiskSpec.sphereInfty ∈ DegreeDefsSpec.criticalSet univ f.val)
    {k : ℕ} (hk : 1 ≤ k) {r : ℝ} (hr : 0 < r)
    (H : ℂ → ℂ)
    (hrep : ∀ᶠ z in 𝓝 b, (f.val^[k]) (affineFinite y s z) = affineFinite y s (H z))
    (homit : (f.val^[k]) (affineFinite y s a) ∉ affineFinite y s '' ball (H b) r)
    (hd : DifferentiableAt ℂ H b)
    (hsmall : 4 * dist a b * ‖deriv H b‖ < r) :
    ∃ c ∈ DegreeDefsSpec.criticalSet univ f.val, ∃ t : ℕ, 1 ≤ t ∧ t ≤ k ∧
      (f.val^[t]) c ∈ affineFinite y s '' ball (H b) r := by
  by_contra! hno
  obtain ⟨K,hKb,hK,hid⟩ := inverseOnAffineDisk f hs hr hinfty hk le_rfl hno
    hrep.self_of_nhds
  have dw := hK.1.2 (H b) (mem_ball_self hr)
  have eq : H ∘ K =ᶠ[𝓝 (H b)] id := by
    have he : Tendsto K (𝓝 (H b)) (𝓝 b) := by
      have ht := dw.continuousAt.tendsto
      rwa [hKb] at ht
    filter_upwards [he.eventually hrep, ball_mem_nhds (H b) hr] with z hz hzr
    exact (affineFinite_embedding y s hs).injective (hz.symm.trans (hid z hzr))
  have mul : deriv H b * deriv K (H b) = 1 := by
    have h : DifferentiableAt ℂ H (K (H b)) := hKb.symm ▸ hd
    simpa only [deriv_comp _ h dw, hKb, deriv_id] using eq.deriv_eq
  have bound : dist a b < r * ‖deriv K (H b)‖ / 4 := by
    have he : ‖deriv H b‖ * ‖deriv K (H b)‖ = 1 := by rw [← norm_mul, mul, norm_one]
    have hp : 0 < ‖deriv K (H b)‖ := norm_pos_iff.mpr (right_ne_zero_of_mul_eq_one mul)
    have := mul_lt_mul_of_pos_right hsmall hp
    rw [mul_assoc, he] at this
    linarith
  have ha : a ∈ ball (K (H b)) (r * ‖deriv K (H b)‖ / 4) := by
    rwa [mem_ball, hKb]
  obtain ⟨u,hu,hu'⟩ := quarter K (H b) r hr hK ha
  exact homit ⟨u,hu,by rw [← hu', hid u hu]⟩

#print axioms two_point_critical_orbit

end YeChenII

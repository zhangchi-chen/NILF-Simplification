import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CPropagate
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CHistoryDef
import Mathlib.Analysis.Complex.AbsMax

namespace YeChenExp

open Function Set Filter Metric
open scoped Topology

private theorem dist_image_lt {f : ℂ → ℂ} {c z : ℂ} {a ε : ℝ}
    (hz : z ∈ ball c a) (hf : ‖f z - z‖ ≤ ε) :
    f z ∈ ball c (a + ε) := by
  rw [← dist_eq_norm] at hf
  exact mem_ball.mpr (by linarith [dist_triangle (f z) z c, mem_ball.mp hz])

/-- A missed value would make the reciprocal larger at the center than
anywhere on the surrounding circle. The injectivity hypothesis is retained
only for compatibility with callers. -/
private theorem near_identity_disk_coverage {f : ℂ → ℂ} {c : ℂ} {r : ℝ}
    (hr : 0 < r) (hf : AnalyticOnNhd ℂ f (ball c r)) (_hi : InjOn f (ball c r))
    (he : ∀ z ∈ ball c r, ‖f z - z‖ ≤ r / 100) :
    ball c (7 * r / 8) ⊆ f '' ball c r := by
  intro y hy
  by_contra hmiss
  have hsub : closure (ball y (r / 10)) ⊆ ball c r := by
    intro z hz
    have hz' := mem_closedBall.mp (closure_ball_subset_closedBall hz)
    exact mem_ball.mpr (by linarith [mem_ball.mp hy, dist_triangle z y c])
  have hn (z : ℂ) (hz : z ∈ ball c r) : f z - y ≠ 0 :=
    sub_ne_zero.mpr (fun h => hmiss ⟨z, hz, h⟩)
  have hd : DiffContOnCl ℂ (fun z => (f z - y)⁻¹) (ball y (r / 10)) :=
    DifferentiableOn.diffContOnCl fun z hz =>
      (((hf z (hsub hz)).differentiableAt.sub_const y).inv (hn z (hsub hz))).differentiableWithinAt
  have hy' : y ∈ ball y (r / 10) := mem_ball_self (by positivity)
  obtain ⟨z, hz, hmax⟩ := Complex.exists_mem_frontier_isMaxOn_norm
    isBounded_ball ⟨y, hy'⟩ hd
  have hz' := hsub (frontier_subset_closure hz)
  have h : ‖(f y - y)⁻¹‖ ≤ ‖(f z - y)⁻¹‖ := hmax (subset_closure hy')
  rw [norm_inv, norm_inv, inv_le_inv₀ (norm_pos_iff.mpr (hn y (hsub (subset_closure hy'))))
    (norm_pos_iff.mpr (hn z hz'))] at h
  rw [frontier_ball _ (by positivity), mem_sphere] at hz
  have ht := dist_triangle z (f z) y
  rw [dist_comm z (f z), dist_eq_norm (f z), dist_eq_norm (f z)] at ht
  linarith [he z hz', he y (hsub (subset_closure hy'))]

private theorem inverse_on_inner_disk {P : ℂ → ℂ} {branch : ℂ → ℂ} {c : ℂ} {r : ℝ}
    (hr : 0 < r) (hf : AnalyticOnNhd ℂ branch (ball c r))
    (hi : InjOn branch (ball c r))
    (he : ∀ z ∈ ball c r, ‖branch z - z‖ ≤ r / 100)
    (hinv : ∀ z ∈ ball c r, P (branch z) = z) :
    InjOn P (ball c (7 * r / 8)) ∧
      ∀ z ∈ ball c (7 * r / 8), ‖P z - z‖ ≤ r / 100 := by
  have hc : SurjOn branch (ball c r) (ball c (7 * r / 8)) :=
    near_identity_disk_coverage hr hf hi he
  refine ⟨(hc.leftInvOn_of_rightInvOn (fun {_} hz => hinv _ hz)).injOn, ?_⟩
  intro z hz
  obtain ⟨w, hw, rfl⟩ := hc hz
  rw [hinv w hw, norm_sub_rev]
  exact he w hw

/-- Propagation of a second lag (Lemma 3.3). -/
theorem propagate_second_lag : Specs.YeChenExp.CPropagate.propagate_second_lag_type := by
  intro P c r I D h B hB hD hshift hh hI hcloseH hcloseD
  obtain ⟨_, _, hr, ⟨huniv, hcoh⟩, hzero⟩ := hB
  have hana : ∀ j ≤ I + D, AnalyticOnNhd ℂ (B j) (ball c r) := by
    intro j hj
    exact (show DifferentiableOn ℂ (B j) (ball c r) from
      fun z hz => ((huniv j hj).1.2 z hz).differentiableWithinAt).analyticOnNhd isOpen_ball
  have hproj (j k : ℕ) (hj : j ≤ I + D) (hk : k ≤ j) {z : ℂ} (hz : z ∈ ball c r) :
      P^[j - k] (B j z) = B k z := hcoh j hj k hk hz
  have hleft : LeftInvOn (P^[D]) (B D) (ball c r) := by
    intro z hz
    simpa only [Nat.sub_zero, id_eq] using
      (hproj D 0 (by omega) (Nat.zero_le _) hz).trans (hzero hz)

  -- Restore the half disk from a germ for either lag.
  have half_full : ball c (r / 2) ⊆ ball c r := ball_subset_ball (by linarith)
  have step {k : ℕ} (hk : ∀ z ∈ ball c r, ‖B k z - z‖ ≤ r / 100)
      {a b : ℝ} (ha : a ≤ r) (hab : a + r / 100 ≤ b) : MapsTo (B k) (ball c a) (ball c b) :=
    fun _ hz => ball_subset_ball hab (dist_image_lt hz (hk _ (ball_subset_ball ha hz)))
  have extend {j k : ℕ} (hjk : j + k ≤ I + D)
      (hk : ∀ z ∈ ball c r, ‖B k z - z‖ ≤ r / 100)
      (heq : B (j + k) =ᶠ[𝓝 c] B j ∘ B k) :
      EqOn (B (j + k)) (B j ∘ B k) (ball c (r / 2)) :=
    ((hana (j + k) hjk).mono half_full).eqOn_of_preconnected_of_eventuallyEq
      (fun z hz => (hana j (by omega) _ (step hk (by linarith) (by linarith) hz)).comp
        (hana k (by omega) z (half_full hz)))
      (convex_ball c _).isPreconnected (mem_ball_self (by positivity)) heq
  have shift (j : ℕ) (hj : j ≤ I) := extend (by omega) hcloseD (hshift j hj)
  have hcover := near_identity_disk_coverage hr (hana D (by omega))
    (huniv D (by omega)).2 hcloseD
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    apply extend (by omega) hcloseH
    filter_upwards [ball_mem_nhds c (show 0 < r / 4 by positivity)] with z hz
    have hz' : z ∈ ball c (r / 2) := ball_subset_ball (by linarith) hz
    have hd : B D z ∈ ball c (r / 2) := step hcloseD (by linarith) (by linarith) hz
    have hh' : B h z ∈ ball c (r / 2) := step hcloseH (by linarith) (by linarith) hz
    -- The prescribed branch at h + D lands in the image of B D.
    -- Its projection under P^[D] is B h, so the lift is unique there.
    have hlift : B (h + D) z = B D (B h z) := by
      have him : B (h + D) z ∈ B D '' ball c r := by
        rw [shift h hI hz']
        exact hcover (step hcloseH (by linarith) (by linarith) hd)
      have hp : P^[D] (B (h + D) z) = B h z := by
        simpa using hproj (h + D) h (by omega) (by omega) (half_full hz')
      rw [← hp]
      exact (hleft.rightInvOn_image him).symm
    change B (j + h) z = B j (B h z)
    by_cases hjD : j ≤ D
    · have hp := hproj (h + D) (j + h) (by omega) (by omega) (half_full hz')
      rw [hlift, show h + D - (j + h) = D - j by omega,
        hproj D j (by omega) hjD (half_full hh')] at hp
      exact hp.symm
    · have hcomm : B h (B D z) = B D (B h z) := (shift h hI hz').symm.trans hlift
      calc
        B (j + h) z = B (j - D + h) (B D z) := by
          rw [show j + h = j - D + h + D by omega]
          exact shift _ (by omega) hz'
        _ = B (j - D) (B h (B D z)) := ih (j - D) (by omega) (by omega) hd
        _ = B (j - D) (B D (B h z)) := congrArg (B (j - D)) hcomm
        _ = B j (B h z) := by
          simpa only [Nat.sub_add_cancel (by omega : D ≤ j), comp_apply] using
            (shift (j - D) (by omega) hh').symm

end YeChenExp

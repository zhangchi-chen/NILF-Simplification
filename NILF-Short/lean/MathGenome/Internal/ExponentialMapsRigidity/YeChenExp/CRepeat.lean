import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CRepeat
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CCluster
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CPropagate
import Batteries.Tactic.OpenPrivate

open Filter Function Set Metric
open scoped Topology

namespace YeChenExp

open private differentiable_affineEquiv from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CHistoryDef

private abbrev halfDisk : Set ℂ := closedBall 0 (1 / 2)

private theorem mul_mem_history_disk {r : ℝ} (hr : 0 < r) {Z : ℂ}
    (hZ : Z ∈ unitDisk) : (r : ℂ) * Z ∈ disk 0 r := by
  change (r : ℂ) * Z ∈ ball 0 r
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hr]
  simpa using mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hZ) hr

private theorem project_history_eq {F : ℂ → ℂ} {τ : ℂ ≃ᵃ[ℂ] ℂ} {r : ℝ}
    {L I D : ℕ} {h : ℕ → ℂ → ℂ} (hh : IsAffineInverseHistory F τ r L h)
    (hL : I + D ≤ L) {w v : ℂ} (hw : w ∈ disk 0 r) (hv : v ∈ disk 0 r)
    (heq : h I w = h (I + D) v) :
    w = normalizedBranch τ h D v ∧ ∀ j ≤ I, h (j + D) v = h j w := by
  have hc (a : ℕ) (ha : a ≤ L) (b : ℕ) (hb : b ≤ a) (x : ℂ) (hx : x ∈ disk 0 r) :
      F^[a - b] (h a x) = h b x := hh.2.2.2.1.2 a ha b hb hx
  have hi : I ≤ L := by omega
  have hleft : F^[I] (h I w) = τ w := by
    simpa using (hc I hi 0 (Nat.zero_le I) w hw).trans (hh.2.2.2.2 hw)
  have hright : F^[I] (h (I + D) v) = h D v := by
    simpa using hc (I + D) hL D (by omega) v hv
  refine ⟨?_, ?_⟩
  · apply τ.injective
    change τ w = τ (τ.symm (h D v))
    rw [τ.apply_symm_apply, ← hright, ← heq, hleft]
  · intro j hj
    have hleft' := hc I hi j hj w hw
    have hright' := hc (I + D) hL (j + D) (by omega) v hv
    rw [Nat.add_sub_add_right, ← heq, hleft'] at hright'
    exact hright'.symm

open private near_identity_disk_coverage from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CPropagate

/-- A rescaled inverse close to the identity covers a common smaller disk.
A left inverse there inherits the displacement estimate. -/
private theorem forward_uniform_of_inverse {l : Filter ℕ} {f g : ℕ → ℂ → ℂ}
    (hf : ∀ᶠ n in l, D12Complex.HolomorphicOn (ball 0 (1 / 2)) (f n))
    (hu : TendstoUniformlyOn f id l halfDisk)
    (hgf : ∀ᶠ n in l, ∀ x ∈ halfDisk, g n (f n x) = x) :
    TendstoUniformlyOn g id l (closedBall 0 (1 / 8)) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hu' := Metric.tendstoUniformlyOn_iff.mp hu
  filter_upwards [hf, hgf, hu' ε hε, hu' (1 / 200) (by norm_num)] with n hn hi hε' he z hz
  have hd : DifferentiableOn ℂ (f n) (ball 0 (1 / 2)) :=
    fun w hw => (hn.2 w hw).differentiableWithinAt
  have hleft : LeftInvOn (g n) (f n) (ball 0 (1 / 2)) :=
    fun w hw => hi w (ball_subset_closedBall hw)
  have hcover := near_identity_disk_coverage (by norm_num : 0 < (1 : ℝ) / 2)
    (hd.analyticOnNhd isOpen_ball) hleft.injOn (fun w hw => by
      simpa only [id_eq, dist_eq_norm, norm_sub_rev, show (1 : ℝ) / 2 / 100 = 1 / 200 by norm_num]
        using (he w (ball_subset_closedBall hw)).le)
  obtain ⟨x, hx, rfl⟩ := hcover (closedBall_subset_ball (by norm_num) hz)
  simpa [hleft hx, dist_comm] using hε' x (ball_subset_closedBall hx)

theorem repeatedHistoryBranch : Specs.YeChenExp.CRepeat.repeatedHistoryBranch_type := by
  intro l hl F τ r A L h S ρ hh hS hscale hm
  obtain ⟨I, D, J, hJ, hgap, hcon⟩ := closeHistoryBranches l hl F τ r A L h S ρ hh hS hscale hm
  let f (n : ℕ) (Z : ℂ) := normalizedBranch (τ n) (h n) (D n) ((r n : ℂ) * Z) / (r n : ℂ)
  have hdata : ∀ᶠ n in l, ∀ Z ∈ halfDisk,
      f n Z = J n Z ∧ ∀ j ≤ I n,
        h n (j + D n) ((r n : ℂ) * Z) =
          h n j (normalizedBranch (τ n) (h n) (D n) ((r n : ℂ) * Z)) := by
    filter_upwards [hh, hS, hJ] with n hn hs hJn Z hZ
    obtain ⟨_, hsum, _, heq⟩ := hJn
    obtain ⟨hmem, he⟩ := heq Z hZ
    have hr := hn.2.2.1
    have hv : Z ∈ unitDisk := closedBall_subset_ball (by norm_num : (1 : ℝ) / 2 < 1) hZ
    obtain ⟨hw, hshift⟩ := project_history_eq hn (hs _ hsum).2.1
      (mul_mem_history_disk hr hmem) (mul_mem_history_disk hr hv) he
    have hr' : (r n : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    refine ⟨?_, fun j hj => (hshift j hj).trans (congrArg (h n j) hw)⟩
    change normalizedBranch (τ n) (h n) (D n) ((r n : ℂ) * Z) / (r n : ℂ) = J n Z
    rw [← hw, mul_comm, mul_div_cancel_right₀ _ hr']
  have hu : TendstoUniformlyOn f id l halfDisk := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [hdata, Metric.tendstoUniformlyOn_iff.mp hcon ε hε] with n hd hcn Z hZ
    simpa [(hd Z hZ).1] using hcn Z hZ
  refine ⟨I, D, hJ.mono (fun _ hn => ⟨hn.1, hn.2.1, hn.2.2.1⟩), hgap, hu, ?_, ?_⟩
  · filter_upwards [hh, hdata] with n hn hd j hj v hv
    have hr := hn.2.2.1
    have hr' : (r n : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    let Z := v / (r n : ℂ)
    have hZ : Z ∈ halfDisk := by
      rw [mem_closedBall_zero_iff, show Z = v / (r n : ℂ) from rfl,
        norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, div_le_iff₀ hr]
      have hv' := mem_ball_zero_iff.mp hv
      linarith
    have hscale : (r n : ℂ) * Z = v := by
      rw [mul_comm]
      exact div_mul_cancel₀ v hr'
    simpa only [hscale, normalizedBranch] using (hd Z hZ).2 j hj
  · let g (n : ℕ) (Z : ℂ) :=
      (τ n).symm (F^[D n] ((τ n) ((r n : ℂ) * Z))) / (r n : ℂ)
    have hhol : ∀ᶠ n in l, D12Complex.HolomorphicOn (ball 0 (1 / 2)) (f n) := by
      filter_upwards [hh, hS, hJ] with n hn hs hJn
      have hD : D n ≤ L n := by have := (hs _ hJn.2.1).2.1; omega
      refine ⟨isOpen_ball, fun Z hZ => ?_⟩
      have hsub : ball (0 : ℂ) (1 / 2) ⊆ unitDisk := ball_subset_ball (by norm_num)
      have hv := mul_mem_history_disk hn.2.2.1 (hsub hZ)
      have hdiff := (hn.2.2.2.1.1 (D n) hD).1.2 _ hv
      have hmul : DifferentiableAt ℂ (fun x : ℂ => (r n : ℂ) * x) Z :=
        differentiableAt_id.const_mul (r n : ℂ)
      exact (((differentiable_affineEquiv (τ n).symm _).comp Z (hdiff.comp Z hmul)).div_const _)
    have hgf : ∀ᶠ n in l, ∀ Z ∈ halfDisk, g n (f n Z) = Z := by
      filter_upwards [hh, hS, hJ] with n hn hs hJn Z hZ
      have hD : D n ≤ L n := by have := (hs _ hJn.2.1).2.1; omega
      have hr := hn.2.2.1
      have hr' : (r n : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
      have hv : Z ∈ unitDisk := closedBall_subset_ball (by norm_num : (1 : ℝ) / 2 < 1) hZ
      have hm := mul_mem_history_disk hr hv
      have hc := (hn.2.2.2.1.2 (D n) hD 0 (Nat.zero_le _) hm).trans (hn.2.2.2.2 hm)
      change F^[D n - 0] (h n (D n) ((r n : ℂ) * Z)) = (τ n) ((r n : ℂ) * Z) at hc
      rw [Nat.sub_zero] at hc
      dsimp [g, f, normalizedBranch, Specs.YeChenExp.CHistoryDef.normalizedBranch]
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ hr', AffineEquiv.apply_symm_apply, hc,
        AffineEquiv.symm_apply_apply, mul_comm, mul_div_cancel_right₀ _ hr']
    exact forward_uniform_of_inverse hhol hu hgf

theorem shortIntervalMultiplicity_tendsto_of_energy :
    Specs.YeChenExp.CRepeat.shortIntervalMultiplicity_tendsto_of_energy_type := by
  intro l A S y ρ E _ ⟨c, hc, hlow⟩ hdec η hη
  apply Filter.tendsto_atTop.mpr
  intro M
  have hsmall := (hdec η hη M).eventually (eventually_lt_nhds hc)
  filter_upwards [eventually_inf_principal.mp hsmall, hlow] with n hsn hln
  exact le_of_not_gt fun h => (not_lt_of_ge hln) (hsn h.le)

end YeChenExp

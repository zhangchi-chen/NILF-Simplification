import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CEnergy
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CEnergySmall
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CCount
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CHeight
import Mathlib.Algebra.BigOperators.Intervals
import Batteries.Tactic.OpenPrivate

noncomputable section

namespace YeChenExp

open Set
open Specs.YeChenExp.CEnergy Specs.YeChenExp.CEnergySmall

private theorem energy_subinterval {c x : ℂ} {Γ : Set ℂ} {q m lo hi a b : ℕ}
    {r : ℝ} (h : EnergyInterval c Γ x q m lo hi r)
    (ha : lo ≤ a) (hab : a ≤ b) (hb : b ≤ hi) :
    EnergyInterval c Γ x q m a b r := by
  obtain ⟨hΓ, hadm, hlo, _, hhi, hr, hmarks⟩ := h
  exact ⟨hΓ, hadm, hlo.trans ha, hab, hb.trans hhi, hr,
    fun t ht => hmarks t (Finset.Icc_subset_Icc ha hb ht)⟩

open private central_defined_mono from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CSpacing
open private central_radius_positive central_radius_antitone
  from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CEnergySmall

private theorem energy_height_sq_le {c x : ℂ} {Γ : Set ℂ} {q m lo hi t : ℕ} {r : ℝ}
    (h : EnergyInterval c Γ x q m lo hi r) (ht : t ∈ Finset.Icc lo hi)
    (hd : PuzzlePieceDefined c Γ (m + t) 0) :
    (lagHeight c Γ x q m t).toReal ^ 2 ≤ centralRadius c Γ (m + t) / r := by
  obtain ⟨hΓ, hadm, _, _, hhi, hr, hmarks⟩ := h
  have hn := hr.trans_le (hmarks t ht)
  have hu := lagHeight_le_sqrt hΓ hadm ((Finset.mem_Icc.mp ht).2.trans hhi) (norm_pos_iff.mp hn) hd
  have hR := (central_radius_positive hΓ hd).le
  exact ((Real.le_sqrt ENNReal.toReal_nonneg (div_nonneg hR hn.le)).mp hu).trans
    (div_le_div_of_nonneg_left hR hr (hmarks t ht))

/-- Stop a block just before its scale falls by a factor of Q.
The uniform bound on each remaining tail absorbs this loss. -/
private theorem sum_by_scale_drop {lo hi : ℕ} (hlo : lo ≤ hi) (w u : ℕ → ℝ)
    {A Q : ℝ} (hA : 0 < A) (hQ : 0 < Q) (hQ1 : Q < 1) (hu : ∀ t ≤ hi, 0 < u t)
    (hblock : ∀ a b, lo ≤ a → a ≤ b → b ≤ hi → Q * u a ≤ u b →
      ∑ t ∈ Finset.Icc a b, w t ≤ A * u a) :
    ∑ t ∈ Finset.Icc lo hi, w t ≤ A / (1 - Q) * u lo := by
  let K := A / (1 - Q)
  have hK : 0 < K := div_pos hA (sub_pos.mpr hQ1)
  suffices ∀ a, lo ≤ a → a ≤ hi → ∑ t ∈ Finset.Icc a hi, w t ≤ K * u a from
    this lo le_rfl hlo
  intro a
  induction a using Nat.strong_decreasing_induction with
  | base => exact ⟨hi, fun _ hm _ h => (hm.not_ge h).elim⟩
  | step a ih =>
    intro ha ha'
    let F := (Finset.Icc a hi).filter (fun t => Q * u a ≤ u t)
    have hf : F.Nonempty := ⟨a, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨le_rfl, ha'⟩, mul_le_of_le_one_left (hu a ha').le hQ1.le⟩⟩
    let b := F.max' hf
    obtain ⟨hb, he⟩ := Finset.mem_filter.mp (Finset.max'_mem F hf)
    obtain ⟨hab, hb'⟩ : a ≤ b ∧ b ≤ hi := Finset.mem_Icc.mp hb
    have hsplit : K * u a = A * u a + K * (Q * u a) := by
      dsimp [K]
      field_simp [(sub_pos.mpr hQ1).ne']
      ring
    rw [← Finset.Ico_add_one_right_eq_Icc, ← Finset.sum_Ico_consecutive w
      (by omega : a ≤ b + 1) (by omega : b + 1 ≤ hi + 1),
      Finset.Ico_add_one_right_eq_Icc, Finset.Ico_add_one_right_eq_Icc, hsplit]
    refine add_le_add (hblock a b ha hab hb' he) ?_
    by_cases hlast : b = hi
    · rw [hlast, Finset.Icc_eq_empty_of_lt (Nat.lt_succ_self _), Finset.sum_empty]
      exact (mul_pos hK (mul_pos hQ (hu a ha'))).le
    have hnext : b + 1 ≤ hi := by omega
    have hdrop : u (b + 1) < Q * u a := by
      by_contra! hle
      exact (Nat.not_succ_le_self b) (Finset.le_max' F _ (Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, hnext⟩, hle⟩))
    exact (ih (b + 1) (by omega) (by omega) hnext).trans
      (mul_le_mul_of_nonneg_left hdrop.le hK.le)

private theorem bounded_interval_energy {c x : ℂ} {Γ : Set ℂ} {q m lo hi : ℕ}
    {r η M j C : ℝ} (hj : 0 < j) (hC : 0 < C)
    (hsmall : ∀ (x : ℂ) (q m a b : ℕ) (r : ℝ),
      EnergyInterval c Γ x q m a b r →
      PuzzlePieceDefined c Γ (m + b) 0 →
      ShortIntervalMultiplicityBound c Γ x q m a b η M →
      intervalEnergy c Γ x q m a b ≤ 2 →
      centralLogRadiusDrop c Γ m a b ≤ j →
      intervalEnergy c Γ x q m a b ≤ C * intervalSigma c Γ x q m a b r ^ (1 / 32 : ℝ))
    (h : EnergyInterval c Γ x q m lo hi r)
    (hd : PuzzlePieceDefined c Γ (m + hi) 0)
    (hmult : ShortIntervalMultiplicityBound c Γ x q m lo hi η M)
    (hs : centralRadius c Γ (m + lo) / r ≤ 1)
    (hE : intervalEnergy c Γ x q m lo hi ≤ 2) :
    intervalEnergy c Γ x q m lo hi ≤
      (C * (2 : ℝ) ^ (1 / 32 : ℝ) / (1 - Real.exp (-j / 64))) *
        (centralRadius c Γ (m + lo) / r) ^ (1 / 64 : ℝ) := by
  let R (t : ℕ) := centralRadius c Γ (m + t)
  let w (t : ℕ) := (lagHeight c Γ x q m t).toReal ^ 2
  let u (t : ℕ) := (R t / r) ^ (1 / 64 : ℝ)

  have hr := h.2.2.2.2.2.1
  have hd' (t : ℕ) (ht : t ≤ hi) : PuzzlePieceDefined c Γ (m + t) 0 :=
    central_defined_mono h.1 (Nat.add_le_add_left ht _) hd
  have hR (t : ℕ) (ht : t ≤ hi) : 0 < R t :=
    central_radius_positive h.1 (hd' t ht)
  have hRle {a b : ℕ} (hab : a ≤ b) (hb : b ≤ hi) : R b ≤ R a :=
    central_radius_antitone h.1 (Nat.add_le_add_left hab _) (hd' b hb)
  refine sum_by_scale_drop h.2.2.2.1 w u (A := C * (2 : ℝ) ^ (1 / 32 : ℝ))
    (Q := Real.exp (-j / 64)) (by positivity) (Real.exp_pos _)
    (Real.exp_lt_one_iff.mpr (by linarith))
    (fun t ht => Real.rpow_pos_of_pos (div_pos (hR t ht) hr) _) ?_
  intro a b ha hab hb hscale
  have ha' := hab.trans hb
  let v := R a / r
  have hv : 0 < v := div_pos (hR a ha') hr
  have hv1 : v ≤ 1 := (div_le_div_of_nonneg_right (hRle ha ha') hr.le).trans hs
  have hJ : centralLogRadiusDrop c Γ m a b ≤ j := by
    change Real.log (R a / R b) ≤ j
    dsimp only [u] at hscale
    rw [Real.rpow_def_of_pos (div_pos (hR a ha') hr), Real.rpow_def_of_pos (div_pos (hR b hb) hr),
      ← Real.exp_add, Real.exp_le_exp, Real.log_div (hR a ha').ne' hr.ne',
      Real.log_div (hR b hb).ne' hr.ne'] at hscale
    rw [Real.log_div (hR a ha').ne' (hR b hb).ne']
    linarith
  have hJ0 : 0 ≤ centralLogRadiusDrop c Γ m a b :=
    Real.log_nonneg ((one_le_div (hR b hb)).mpr (hRle hab hb))
  have hsub := energy_subinterval h ha hab hb
  have hEsub : intervalEnergy c Γ x q m a b ≤ 2 := by
    apply le_trans _ hE
    change ∑ t ∈ Finset.Icc a b, w t ≤ ∑ t ∈ Finset.Icc lo hi, w t
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc ha hb)
      (fun _ _ _ => sq_nonneg _)
  obtain ⟨t, ht, hmax⟩ := (intervalMaxHeight_spec c Γ x q m a b hab).1
  obtain ⟨hat, htb⟩ := Finset.mem_Icc.mp ht
  have hmax0 : 0 ≤ intervalMaxHeight c Γ x q m a b := hmax.symm ▸ ENNReal.toReal_nonneg
  have hmax_le : intervalMaxHeight c Γ x q m a b ≤ Real.sqrt v := by
    rw [hmax]
    exact Real.le_sqrt_of_sq_le ((energy_height_sq_le hsub ht (hd' t (htb.trans hb))).trans
      (div_le_div_of_nonneg_right (hRle hat (htb.trans hb)) hr.le))
  have hσ0 : 0 ≤ intervalSigma c Γ x q m a b r := add_nonneg hmax0 (le_min hJ0 hv.le)
  have hσ : intervalSigma c Γ x q m a b r ≤ 2 * Real.sqrt v := by
    rw [two_mul]
    exact add_le_add hmax_le ((min_le_right _ v).trans (Real.le_sqrt_self_iff.mpr hv1))
  apply (hsmall x q m a b r hsub (hd' b hb)
    (shortIntervalMultiplicityBound_mono ha hb hmult) hEsub hJ).trans
  calc
    _ ≤ C * (2 * Real.sqrt v) ^ (1 / 32 : ℝ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hσ0 hσ (by norm_num)) hC.le
    _ = _ := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (Real.sqrt_nonneg v),
        Real.sqrt_eq_rpow, ← Real.rpow_mul hv.le,
        show (1 / 2 : ℝ) * (1 / 32) = 1 / 64 by norm_num, ← mul_assoc]

/-- Bootstrap the energy one mark at a time. An inactive mark contributes
zero. An active mark supplies the central domain for the whole prefix. -/
private theorem energy_of_small (small : energy_small_type) (η M : ℝ) (hη : 0 < η) (hM : 1 ≤ M) :
    ∃ ε A : ℝ, 0 < ε ∧ 0 < A ∧
      ∀ (c : ℂ) (Γ : Set ℂ) (x : ℂ) (q m lo hi : ℕ) (r : ℝ),
        EnergyInterval c Γ x q m lo hi r → PuzzlePieceDefined c Γ (m + lo) 0 →
        ShortIntervalMultiplicityBound c Γ x q m lo hi η M →
        centralRadius c Γ (m + lo) / r ≤ ε →
        ∀ β : ℝ, β ≤ 1 / 64 →
          intervalEnergy c Γ x q m lo hi ≤ A * (centralRadius c Γ (m + lo) / r) ^ β := by
  obtain ⟨j, hj, hsmall⟩ := small
  obtain ⟨C, _, hC, _, hlocal⟩ := hsmall 2 η M (by norm_num) hη hM
  let A := C * (2 : ℝ) ^ (1 / 32 : ℝ) / (1 - Real.exp (-j / 64))
  have hA : 0 < A := by
    unfold A
    apply div_pos (by positivity)
    exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  let p : ℝ := 1 / 64
  have hp : 0 < p := by norm_num [p]
  refine ⟨min 1 (A⁻¹ ^ p⁻¹), A, lt_min zero_lt_one (by positivity), hA, ?_⟩
  intro c Γ x q m lo hi r h hstart hmult hs β hβ
  let s := centralRadius c Γ (m + lo) / r
  change s ≤ min 1 (A⁻¹ ^ p⁻¹) at hs
  have hs1 := hs.trans (min_le_left _ _)
  have hs0 : 0 < s :=
    div_pos (central_radius_positive h.1 hstart) h.2.2.2.2.2.1
  have hK : A * s ^ p ≤ 1 := by
    rw [mul_comm, ← le_div_iff₀ hA, one_div]
    simpa only [Real.rpow_inv_rpow (inv_pos.mpr hA).le hp.ne'] using
      Real.rpow_le_rpow hs0.le (hs.trans (min_le_right _ _)) hp.le
  suffices hstrong : intervalEnergy c Γ x q m lo hi ≤ A * s ^ p by
    exact hstrong.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hs0 hs1 hβ) hA.le)
  let w (t : ℕ) := (lagHeight c Γ x q m t).toReal ^ 2
  have hheight {t : ℕ} (ht : lo ≤ t) (ht' : t ≤ hi)
      (hd : PuzzlePieceDefined c Γ (m + t) 0) : w t ≤ 1 :=
    (energy_height_sq_le h (Finset.mem_Icc.mpr ⟨ht, ht'⟩) hd).trans
      ((div_le_div_of_nonneg_right (central_radius_antitone h.1
        (Nat.add_le_add_left ht _) hd) h.2.2.2.2.2.1.le).trans hs1)
  have close {t : ℕ} (ht : lo ≤ t) (ht' : t ≤ hi) (hd : PuzzlePieceDefined c Γ (m + t) 0)
      (hE : ∑ i ∈ Finset.Icc lo t, w i ≤ 2) : ∑ i ∈ Finset.Icc lo t, w i ≤ A * s ^ p :=
    bounded_interval_energy hj hC
      (fun x q m a b r hi hd hm he hJ => (hlocal c Γ x q m a b r hi hd hm he hJ).1)
      (energy_subinterval h le_rfl ht ht') hd
      (shortIntervalMultiplicityBound_mono le_rfl ht' hmult) hs1 hE
  suffices ∀ t, lo ≤ t → t ≤ hi → ∑ i ∈ Finset.Icc lo t, w i ≤ A * s ^ p from
    this hi h.2.2.2.1 le_rfl
  intro t ht
  induction t, ht using Nat.le_induction with
  | base =>
    intro hhi
    apply close le_rfl hhi hstart
    simpa using (hheight le_rfl hhi hstart).trans (by norm_num : (1 : ℝ) ≤ 2)
  | succ t ht ih =>
    intro hhi
    have hprev := ih (by omega)
    by_cases hactive : PuzzleActive c Γ x q m (t + 1)
    · have hd : PuzzlePieceDefined c Γ (m + (t + 1)) 0 := connectedComponentIn_subset _ _ hactive.2
      apply close (by omega) hhi hd
      rw [Finset.sum_Icc_succ_top (by omega)]
      linarith [hheight (by omega) hhi hd]
    · have hz : w (t + 1) = 0 := by
        have hz' : lagHeight c Γ x q m (t + 1) = 0 :=
          (lagHeight_inactive h.1 h.2.1 (hhi.trans h.2.2.2.2.1) hactive).1
        simp [w, hz']
      rw [Finset.sum_Icc_succ_top (by omega), hz, add_zero]
      exact hprev

/-- The arbitrary-interval energy estimates with constants uniform in the puzzle. -/
theorem energy_uniform : energy_uniform_type := by
  intro η M hη hM
  obtain ⟨ε, A, hε, hA, bound⟩ := energy_of_small energy_small_uniform η M hη hM
  refine ⟨ε, A, A, hε, hA, hA, ?_⟩
  intro c Γ x q m lo hi r h hstart hmult hs
  have H := bound c Γ x q m lo hi r h hstart hmult hs
  exact ⟨H (1 / 400) (by norm_num), H (1 / 64) le_rfl⟩

/-- The arbitrary-interval energy estimates for a fixed map and puzzle boundary. -/
theorem energy : energy_type := by
  intro c Γ η M hη hM
  obtain ⟨ε, C, C', hε, hC, hC', hbound⟩ := energy_uniform η M hη hM
  exact ⟨ε, C, C', hε, hC, hC', hbound c Γ⟩

end YeChenExp

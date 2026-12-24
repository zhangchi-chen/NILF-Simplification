import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CWidthLoss

/-! Supplement to Part I §7.  The two limits use the same hypotheses
as Specs.YeChenExp.CWidthLoss.width_halving_energy_type. -/

noncomputable section

open Set Filter YeChenExp
open scoped BigOperators Topology

namespace PartIWidth

theorem width_halving_of_energy :
  ∀ (F : Filter ℕ) (relative : Bool) (c : ℕ → ℂ) (Γ : ℕ → Set ℂ) (x : ℕ → ℂ)
    (q m a l : ℕ → ℕ),
    (∀ᶠ n in F, PuzzleBoundary (c n) (Γ n) ∧ PuzzleAdmissible (c n) (Γ n) (x n) (q n) (m n) ∧
      (relative = true → 0 ∈ lagPiece (c n) (Γ n) (x n) (q n) (m n) 0 ∧
        lagPoint (c n) (x n) (q n) 0 ≠ 0) ∧ 1 ≤ a n ∧ a n ≤ l n ∧ l n < q n) →
    let u := fun n i => (lagHeight (c n) (Γ n) (x n) (q n) (m n) i).toReal
    let W := fun n => if relative then relativeWidth (c n) (Γ n) (x n) (q n) (m n)
      else additiveWidth (c n) (Γ n) (x n) (q n) (m n)
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in F, ∀ i ∈ Finset.Icc (a n) (l n), u n i ≤ ε) →
    Tendsto (fun n => ∑ i ∈ Finset.Icc (a n) (l n), u n i ^ 2) F (𝓝 (6 * Real.log 2)) →
    Tendsto (fun n => W n (a n) / W n (l n + 1)) F (𝓝 2) := by
  intro F relative c Γ x q m a l hvalid u W hsmall henergy
  let I := fun n => Finset.Icc (a n) (l n)
  let E := fun n => ∑ i ∈ I n, u n i ^ 2
  let L := fun n => Real.log (W n (a n) / W n (l n + 1))
  have hsum : ∀ᶠ n in F, L n = ∑ i ∈ I n, H (u n i) := by
    filter_upwards [hvalid] with n ⟨hΓ, hadm, hrelative, ha, hal, hl⟩
    exact width_log_ratio relative (c n) (Γ n) (x n) (q n) (m n) (a n) (l n)
      hΓ hadm hrelative ha hal hl
  let D := 6 * Real.log 2 + 1
  have hD : 0 < D := by
    dsimp [D]
    linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  have hE : Tendsto E F (𝓝 (6 * Real.log 2)) := henergy
  have hEbound : ∀ᶠ n in F, E n ≤ D := by
    have hlt : 6 * Real.log 2 < D := by dsimp [D]; linarith
    filter_upwards [hE.eventually (gt_mem_nhds hlt)] with n hn
    exact hn.le
  -- Common Taylor estimate adapted from YeChenExp/CWidthLoss.lean, lines 151–184.
  obtain ⟨C, δ, hC, hδ, htaylor⟩ := loss_taylor_uniform
  have herror : Tendsto (fun n => L n - E n / 6) F (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let d := min δ (min 1 (ε / (2 * C * D)))
    have hd : 0 < d := lt_min hδ (lt_min zero_lt_one (div_pos hε (by positivity)))
    have hdδ : d ≤ δ := min_le_left _ _
    have hd1 : d ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
    have hdε : d ≤ ε / (2 * C * D) := (min_le_right _ _).trans (min_le_right _ _)
    filter_upwards [hsum, hsmall d hd, hEbound] with n hEq hn hEn
    rw [Real.dist_eq, sub_zero]
    calc
      |L n - E n / 6| = |∑ i ∈ I n, (H (u n i) - u n i ^ 2 / 6)| := by
        rw [hEq, Finset.sum_sub_distrib]
        simp only [E, Finset.sum_div]
      _ ≤ ∑ i ∈ I n, |H (u n i) - u n i ^ 2 / 6| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ I n, (C * d) * u n i ^ 2 := by
        apply Finset.sum_le_sum
        intro i hi
        have ht : 0 ≤ u n i := ENNReal.toReal_nonneg
        have hti : u n i ≤ d := hn i hi
        have hsq : u n i ^ 2 ≤ d := by
          simpa only [pow_two, mul_one] using
            mul_le_mul hti (hti.trans hd1) ht hd.le
        calc
          |H (u n i) - u n i ^ 2 / 6| ≤ C * u n i ^ 4 :=
            (htaylor _ (by rw [abs_of_nonneg ht]; exact hti.trans hdδ)).1
          _ = (C * u n i ^ 2) * u n i ^ 2 := by ring
          _ ≤ (C * d) * u n i ^ 2 := by gcongr
      _ = C * d * E n := by simp only [E, Finset.mul_sum]
      _ ≤ C * d * D := mul_le_mul_of_nonneg_left hEn (by positivity)
      _ < ε := by
        have hle := (le_div_iff₀ (show 0 < 2 * C * D by positivity)).mp hdε
        linarith only [show d * (2 * C * D) = 2 * (C * d * D) by ring, hle, hε]
  have hL : Tendsto L F (𝓝 (Real.log 2)) := by
    have h := herror.add (hE.div_const 6)
    have ht : (0 : ℝ) + 6 * Real.log 2 / 6 = Real.log 2 := by ring
    rw [ht] at h
    simpa only [sub_add_cancel] using h
  have hexp : Tendsto (fun n => Real.exp (L n)) F (𝓝 (Real.exp (Real.log 2))) :=
    Real.continuous_exp.continuousAt.tendsto.comp hL
  rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hexp
  refine hexp.congr' ?_
  filter_upwards [hvalid] with n ⟨hΓ, hadm, hrelative, ha, hal, hl⟩
  have hw := (width_steps relative (c n) (Γ n) (x n) (q n) (m n) hΓ hadm hrelative).1
  let first : ℕ := if relative then 1 else 0
  have hfa : first ≤ a n := by
    cases relative
    · exact Nat.zero_le _
    · exact ha
  have hwa : 0 < W n (a n) := hw _ hfa (by omega)
  have hwl : 0 < W n (l n + 1) := hw _ (hfa.trans (by omega)) hl
  exact Real.exp_log (div_pos hwa hwl)

/-- The energy criterion for a factor-two width loss in both coordinate systems. -/
theorem width_halving_iff :
  ∀ (F : Filter ℕ) (relative : Bool) (c : ℕ → ℂ) (Γ : ℕ → Set ℂ) (x : ℕ → ℂ)
    (q m a l : ℕ → ℕ),
    (∀ᶠ n in F, PuzzleBoundary (c n) (Γ n) ∧ PuzzleAdmissible (c n) (Γ n) (x n) (q n) (m n) ∧
      (relative = true → 0 ∈ lagPiece (c n) (Γ n) (x n) (q n) (m n) 0 ∧
        lagPoint (c n) (x n) (q n) 0 ≠ 0) ∧ 1 ≤ a n ∧ a n ≤ l n ∧ l n < q n) →
    let u := fun n i => (lagHeight (c n) (Γ n) (x n) (q n) (m n) i).toReal
    let W := fun n => if relative then relativeWidth (c n) (Γ n) (x n) (q n) (m n)
      else additiveWidth (c n) (Γ n) (x n) (q n) (m n)
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in F, ∀ i ∈ Finset.Icc (a n) (l n), u n i ≤ ε) →
    (Tendsto (fun n => W n (a n) / W n (l n + 1)) F (𝓝 2) ↔
      Tendsto (fun n => ∑ i ∈ Finset.Icc (a n) (l n), u n i ^ 2) F (𝓝 (6 * Real.log 2))) := by
  intro F relative c Γ x q m a l hvalid u W hsmall
  exact ⟨YeChenExp.width_halving_energy F relative c Γ x q m a l hvalid hsmall,
    width_halving_of_energy F relative c Γ x q m a l hvalid hsmall⟩

#print axioms width_halving_of_energy
#print axioms width_halving_iff

end PartIWidth

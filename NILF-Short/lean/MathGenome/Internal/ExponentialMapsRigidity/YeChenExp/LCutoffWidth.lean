import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LCutoffWidth
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LEntrySupport
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.M151
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Ultra
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

open Filter Set
open scoped Topology

namespace YeChenExp

open Specs.YeChenExp
open Specs.YeChenExp.CPuzzleDef (PuzzleAdmissible lagPoint)
open Specs.YeChenExp.LEntries (entryFixedPoints)
open Specs.YeChenExp.Limits (freeFilter)

open private relativeWidth_nonneg from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CLocalWidth

open private effectiveTime_of_eventually_le from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.M151

open Metric in
private theorem entry_fixed_of_regular_inverse
    {c : ℂ} {U : Limits.FreeUltrafilter} {r : ℕ → ℝ} {T : ℕ → ℕ} {w : ℂ}
    {J : ℕ → ℂ → ℂ} {a b : ℕ → ℂ} {R : ℝ}
    (he : T ∈ Scales.effectiveTimes c U r) (hp : ∀ᶠ n in freeFilter U, 1 ≤ T n)
    (hR : 0 < R) (ha : Tendsto a (freeFilter U) (𝓝 w)) (hb : Tendsto b (freeFilter U) (𝓝 w))
    (hd : Tendsto (fun n => deriv (Scales.rescaledIterate c r T n) (b n))
      (freeFilter U) (𝓝 1))
    (hj : ∀ᶠ n in freeFilter U,
      Differentiable ℂ (Scales.rescaledIterate c r T n) ∧
      Base.UnivalentOn (ball (a n) R) (J n) ∧
      Set.RightInvOn (J n) (Scales.rescaledIterate c r T n) (ball (a n) R) ∧
      J n (a n) = b n) :
    w ∈ entryFixedPoints c U r := by
  obtain ⟨η, G, hη, _, hG, hU, hfix, _⟩ :=
    germ_of_uniform_inverse U (Scales.rescaledIterate c r T) J a b w R hR ha hb hd hj
  exact ⟨T, he, hp, η, hη, G, hU, hfix,
    fun K hK hsub => ⟨Eventually.of_forall fun _ => subset_univ _, (hG.2.2 hK hsub).2⟩⟩

private theorem cutoff_of_fixed_point_obstruction
    (fixed : ∀ c μ Γ U r m x q w, MVanishingData.VanishingWidthHistory c μ Γ U r m x q w →
      w ∈ entryFixedPoints c U r) :
    LCutoffWidth.cutoffWidth_spec := by
  classical
  intro c μ Γ E U r α ν hreg hΓ hr hE hα hν w hw m a δ ha hδ
  have hwNorm : ‖w‖ = α := (entrySupportCircle hΓ.1 hE hr hα hν).2.2.2 hw
  have hwNe : w ≠ 0 := by
    intro h
    exact (not_lt_of_ge zero_le_one) (by simpa [h, ← hwNorm] using hα.1.1)
  have hwNotFixed : w ∉ entryFixedPoints c U r := fun h =>
    hα.2 ⟨w, Or.inl h, hwNorm⟩
  by_contra hwidth
  let ρ (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  have hρ (k : ℕ) : 0 < ρ k := by dsimp [ρ]; positivity
  let A (k : ℕ) : Set ℕ := {n | ∃ (x : ℂ) (j : ℕ),
    1 ≤ j ∧ PuzzleAdmissible c Γ x j m ∧
    ‖lagPoint c x j 0 / (r n : ℂ) - w‖ < ρ k ∧
    (∀ i : ℕ, 1 ≤ i → i < j → a * r n ≤ ‖lagPoint c x j i‖) ∧
    ENNReal.ofReal (δ * r n) ≤ Exp.b c j ∧
    Specs.YeChenExp.CWidthDef.relativeWidth c Γ x j m j < ρ k}
  have hA (k : ℕ) : A k ∈ freeFilter U := by
    have hbad : ¬∀ᶠ n in U.1.toFilter,
        ∀ (x : ℂ) (j : ℕ), 1 ≤ j → PuzzleAdmissible c Γ x j m →
          ‖lagPoint c x j 0 / (r n : ℂ) - w‖ < ρ k →
          (∀ i : ℕ, 1 ≤ i → i < j → a * r n ≤ ‖lagPoint c x j i‖) →
          ENNReal.ofReal (δ * r n) ≤ Exp.b c j →
          ρ k ≤ Specs.YeChenExp.CWidthDef.relativeWidth c Γ x j m j :=
      fun h => hwidth ⟨ρ k, hρ k, h⟩
    change ∀ᶠ n in U.1.toFilter, n ∈ A k
    simpa only [A, Set.mem_ofPred_eq, not_forall, not_imp, not_le, exists_prop] using
      (Ultrafilter.eventually_not.mpr hbad)
  let k := diagonalIndex A
  have hk : Tendsto k (freeFilter U) atTop := tendsto_diagonalIndex U A (fun l _ => hA l)
  have hρlim : Tendsto (fun n => ρ (k n)) (freeFilter U) (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hk
  let history (n : ℕ) : ℂ × ℕ :=
    if h : n ∈ A (k n) then ⟨Classical.choose h, Classical.choose (Classical.choose_spec h)⟩
    else (0, 0)
  let x (n : ℕ) := (history n).1
  let q (n : ℕ) := (history n).2
  have hselected : ∀ᶠ n in freeFilter U,
      1 ≤ q n ∧ PuzzleAdmissible c Γ (x n) (q n) m ∧
      ‖lagPoint c (x n) (q n) 0 / (r n : ℂ) - w‖ < ρ (k n) ∧
      (∀ i : ℕ, 1 ≤ i → i < q n → a * r n ≤ ‖lagPoint c (x n) (q n) i‖) ∧
      ENNReal.ofReal (δ * r n) ≤ Exp.b c (q n) ∧
      Specs.YeChenExp.CWidthDef.relativeWidth c Γ (x n) (q n) m (q n) < ρ (k n) := by
    filter_upwards [(tendsto_atTop.mp hk) 1] with n hn
    have h : n ∈ A (k n) := (diagonalIndex_greatest A n).1.2 _ hn le_rfl
    simpa only [x, q, history, dite_eq_left h] using
      (Classical.choose_spec (Classical.choose_spec h))
  have hend : Tendsto (fun n => lagPoint c (x n) (q n) 0 / (r n : ℂ))
      (freeFilter U) (𝓝 w) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hselected, hρlim.eventually (gt_mem_nhds hε)] with n hn hsmall
    rw [dist_eq_norm]
    exact hn.2.2.1.trans hsmall
  have hvanish : MVanishingData.VanishingWidthHistory c μ Γ U r m x q w := by
    refine ⟨⟨hreg, hΓ, hr, hwNe, hselected.mono (fun _ h => h.1), hend,
      ⟨a, ha, hselected.mono (fun _ h => h.2.2.2.1)⟩,
      ⟨δ, hδ, hselected.mono (fun _ h => h.2.2.2.2.1)⟩⟩, ?_⟩
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hselected, hρlim.eventually (gt_mem_nhds hε)] with n hn hsmall
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (show 0 ≤ CWidthDef.relativeWidth c Γ (x n) (q n) m (q n) from
        relativeWidth_nonneg c Γ (x n) (q n) m (q n))]
    exact hn.2.2.2.2.2.trans hsmall
  exact hwNotFixed (fixed c μ Γ U r m x q w hvanish)

/-- Derive the fixed-cutoff width estimate from the parabolic-germ theorem. -/
theorem cutoffWidth_conditional
    (parabolicGerm : M151.parabolic_germ_at_vanishing_width_type) :
    LCutoffWidth.cutoffWidth_spec := by
  apply cutoff_of_fixed_point_obstruction
  intro c μ Γ U r m x q w hvanish
  obtain ⟨T, width, η, G, _, hη, htime, hEff, _, _, hconv, hUniv, hFixed, _, _⟩ :=
    (parabolicGerm c U r hvanish.1.2.2.1).1 μ Γ m x q w hvanish
  refine ⟨T, hEff, htime.mono (fun _ h => h.1), η, hη, G, hUniv, hFixed, ?_⟩
  intro K hK hsub
  exact ⟨Eventually.of_forall fun _ => subset_univ K, (hconv.2.2 hK hsub).2⟩

theorem _root_.«YeChenExp».«cutoffWidth» : _root_.«Specs».«YeChenExp».«LCutoffWidth».«cutoffWidth_spec» :=
  cutoff_of_fixed_point_obstruction fun c μ Γ U r m x q w hvanish => by
    obtain ⟨T, _, R, J, _, hR, htime, ha, hb, hd, hj⟩ :=
      vanishing_width_marked_inverse c μ Γ U r m x q w hvanish
    obtain ⟨_, _, _, _, _, _, _, hq⟩ := hvanish.1
    have he := effectiveTime_of_eventually_le (i := T) hq (htime.mono fun _ h => h.2.1.le)
    exact entry_fixed_of_regular_inverse (J := J) he (htime.mono fun _ h => h.1)
      hR ha hb hd hj

end YeChenExp

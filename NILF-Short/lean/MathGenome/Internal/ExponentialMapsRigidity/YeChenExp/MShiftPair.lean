import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MShiftPair
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CMass
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CHeightDef
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CPuzzle
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MVanishingData
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Topology.Algebra.Order.Field

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MShiftProximity
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MShiftRadii
noncomputable section

open Filter Set
open scoped Topology ENNReal BigOperators

namespace YeChenExp

open Specs.YeChenExp.MShiftPair
open Specs.YeChenExp.MShiftProximity (ThirdsSelection vanishing_width_shift_proximity_type)
open Specs.YeChenExp.MShiftRadii (shifted_radius_estimate_type)

private theorem sum_shifted_Icc (f : ℕ → ℝ) {l h T : ℕ} (hT : T ≤ h) :
    ∑ j ∈ Finset.Icc (l + T) h, f (j - T) = ∑ j ∈ Finset.Icc l (h - T), f j := by
  have hs := Finset.sum_Ico_add' (fun j => f (j - T)) l (h - T + 1) T
  rw [show h - T + 1 + T = h + 1 by omega] at hs
  simpa only [Nat.add_sub_cancel, Finset.Ico_add_one_right_eq_Icc] using hs.symm

-- The common middle interval cancels, leaving one bounded end block on each side.
private theorem middle_sum_difference (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j)
    {l h T : ℕ} {C : ℝ} (hT : 1 ≤ T) (hm : l + T ≤ h - T)
    (hl : (∑ j ∈ Finset.Icc l (l + T - 1), f j) ≤ C)
    (hr : (∑ j ∈ Finset.Icc (h - T + 1) h, f j) ≤ C) :
    |(∑ j ∈ Finset.Icc l (h - T), f j) - ∑ j ∈ Finset.Icc (l + T) h, f j| ≤ C := by
  have hsplit (i j k : ℕ) (hij : 1 ≤ j) (hij' : i ≤ j) (hjk : j ≤ k + 1) :
      (∑ n ∈ Finset.Icc i (j - 1), f n) + (∑ n ∈ Finset.Icc j k, f n) =
        ∑ n ∈ Finset.Icc i k, f n := by
    simp only [← Finset.Ico_add_one_right_eq_Icc, Nat.sub_add_cancel hij]
    exact Finset.sum_Ico_consecutive f hij' hjk
  have h₁ := hsplit l (l + T) (h - T) (by omega) (by omega) (by omega)
  have h₂ := hsplit (l + T) (h - T + 1) h (by omega) (by omega) (by omega)
  rw [Nat.add_sub_cancel] at h₂
  have hn₁ : 0 ≤ ∑ j ∈ Finset.Icc l (l + T - 1), f j := Finset.sum_nonneg fun j _ => hf j
  have hn₂ : 0 ≤ ∑ j ∈ Finset.Icc (h - T + 1) h, f j := Finset.sum_nonneg fun j _ => hf j
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem exists_height_le_average (I : Finset ℕ) (u v : ℕ → ℝ)
    (hu : ∀ j, 0 ≤ u j) (hD : 0 < ∑ j ∈ I, u j ^ 2) :
    ∃ j ∈ I, 0 < u j ∧
      v j ≤ (1 + |(∑ i ∈ I, v i ^ 2) / (∑ i ∈ I, u i ^ 2) - 1|) * u j := by
  let Q := (∑ i ∈ I, v i ^ 2) / (∑ i ∈ I, u i ^ 2)
  let A := 1 + |Q - 1|
  have hA : 1 ≤ A := by dsimp [A]; linarith [abs_nonneg (Q - 1)]
  have hQA : Q ≤ A := by dsimp [A]; linarith [le_abs_self (Q - 1)]
  have hQA₂ : Q ≤ A ^ 2 := by nlinarith
  -- A positive denominator supplies a strict term. Zero weights only give nonnegative terms.
  by_contra! hn
  obtain ⟨j, hj, hjpos⟩ := (Finset.sum_pos_iff_of_nonneg (fun i _ => sq_nonneg (u i))).mp hD
  have hstrict (i : ℕ) (hi : i ∈ I) (h : 0 < u i) : Q * u i ^ 2 < v i ^ 2 := by
    refine (mul_le_mul_of_nonneg_right hQA₂ (sq_nonneg (u i))).trans_lt ?_
    rw [← mul_pow]
    exact pow_lt_pow_left₀ (hn i hi h) (mul_nonneg (zero_le_one.trans hA) h.le) (by decide)
  have hlt : ∑ i ∈ I, Q * u i ^ 2 < ∑ i ∈ I, v i ^ 2 := by
    refine Finset.sum_lt_sum ?_ ⟨j, hj, hstrict j hj (lt_of_le_of_ne (hu j)
      (fun he => by simp [← he] at hjpos))⟩
    intro i hi
    rcases (hu i).eq_or_lt with he | hp
    · simpa only [← he, zero_pow (by decide : 2 ≠ 0), mul_zero] using sq_nonneg (v i)
    · exact (hstrict i hi hp).le
  rw [← Finset.mul_sum, div_mul_cancel₀ _ hD.ne'] at hlt
  exact lt_irrefl _ hlt

private theorem tendsto_energy_quotient {F : Filter ℕ} {A D : ℕ → ℝ} {C : ℝ}
    (hD : Tendsto D F atTop) (hAD : ∀ᶠ n in F, |A n - D n| ≤ C) :
    Tendsto (fun n => A n / D n) F (𝓝 1) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ (hD.const_div_atTop C)
  filter_upwards [hAD, hD.eventually_ge_atTop 1] with n hn hd
  have hpos : 0 < D n := by linarith
  rw [Real.dist_eq, div_sub_one hpos.ne', abs_div, abs_of_pos hpos]
  exact div_le_div_of_nonneg_right hn hpos.le

open private ell_formula hyperbolic_of_proper_simplyConnected from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CMass
open private unitDisk_hyperbolic disk_distance_zero_value from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Hyperbolic
open private green_lt_top_of_ne from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CHeightDef

private theorem tendsto_ell_atTop : Tendsto ell atTop (𝓝 0) := by
  have he := Real.tendsto_exp_neg_atTop_nhds_zero
  have hr : Tendsto (fun h : ℝ => (1 + Real.exp (-h)) / (1 - Real.exp (-h))) atTop (𝓝 1) := by
    simpa only [add_zero, sub_zero, div_one, Pi.div_def] using
      ((tendsto_const_nhds (x := (1 : ℝ))).add he).div
        ((tendsto_const_nhds (x := (1 : ℝ))).sub he) (by norm_num)
  have hl := (Real.continuousAt_log (show (1 : ℝ) ≠ 0 by norm_num)).tendsto.comp hr
  rw [Real.log_one] at hl
  exact hl.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun h hh => (ell_formula hh).symm)

private theorem distance_same {V : Set ℂ} {z : ℂ}
    (ho : IsOpen V) (hs : IsSimplyConnected V) (hp : V ≠ univ)
    (hz : z ∈ V) : hyperbolicDistance V z z = 0 := by
  obtain ⟨_, hab, h0, _⟩ := normalized_riemann_pair (isRiemannComponent_of_domain ho hs hp hz)
  rw [hs.isPathConnected.isConnected.2.connectedComponentIn hz] at hab
  have hle := hyperbolicDistance_contract hab.1 hab.2.2.1 unitDisk_hyperbolic
    (fun _ => hyperbolic_of_proper_simplyConnected ho hs hp) (x := 0) (y := 0)
  rw [h0] at hle
  change hyperbolicDistance V z z ≤ hyperbolicDistance unitDisk 0 0 at hle
  rw [disk_distance_zero_value (Metric.mem_ball_self zero_lt_one)] at hle
  exact le_antisymm (by simpa using hle) bot_le

private theorem distance_tendsto_zero_of_green {F : Filter ℕ} {V : ℕ → Set ℂ} {z w : ℕ → ℂ}
    (hV : ∀ᶠ n in F, IsOpen (V n) ∧ IsSimplyConnected (V n) ∧ V n ≠ univ ∧
      z n ∈ V n ∧ w n ∈ V n)
    (hg : ∀ L : ℝ, ∀ᶠ n in F, ENNReal.ofReal L ≤ green (V n) (z n) (w n)) :
    Tendsto (fun n => hyperbolicDistance (V n) (z n) (w n)) F (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
  have hl : Tendsto (fun h => ENNReal.ofReal (ell h)) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal tendsto_ell_atTop
  obtain ⟨L, hL⟩ := eventually_atTop.mp (ENNReal.tendsto_nhds_zero.mp hl ε hε)
  filter_upwards [hV, hg (max L 1)] with n hn hgn
  obtain ⟨ho, hs, hp, hz, hw⟩ := hn
  by_cases heq : w n = z n
  · rw [heq, distance_same ho hs hp hz]
    exact bot_le
  · change Specs.YeChenExp.Geometry.hyperbolicDistance (V n) (z n) (w n) ≤ ε
    rw [hyperbolicDistance_eq_ell_green ho hs hp hz hw heq]
    apply hL
    have hreal := ENNReal.toReal_mono (green_lt_top_of_ne (V n) heq).ne hgn
    rw [ENNReal.toReal_ofReal (le_trans zero_le_one (le_max_right _ _))] at hreal
    exact (le_max_left _ _).trans hreal

private theorem middle_shift_geometry
    (radii : shifted_radius_estimate_type) {c μ Γ U r m x q ζ ε w C a b T l h}
    (hist : Specs.YeChenExp.MVanishingData.VanishingWidthHistory c μ Γ U r m x q ζ)
    (thirds : ThirdsSelection c Γ U m x q ε w C a b T l h)
    (hg : ∀ L : ℝ, ∀ᶠ n in freeFilter U, ∀ j, l n ≤ j → j ≤ h n →
      ENNReal.ofReal L ≤ green (lagPiece c Γ (x n) (q n) m j)
        (lagPoint c (x n) (q n) j) (lagPoint c (x n) (q n) (j + T n)))
    (s : ℕ → ℕ)
    (hs : ∀ᶠ n in freeFilter U, l n + T n ≤ s n ∧ s n ≤ h n ∧
      0 < (lagHeight c Γ (x n) (q n) m (s n)).toReal ^ 2) :
    let F := freeFilter U
    let t := fun n => s n - T n
    let y := fun n => lagPoint c (x n) (q n)
    let P := fun n => lagPiece c Γ (x n) (q n) m
    (∀ᶠ n in F, PuzzleActive c Γ (x n) (q n) m (s n) ∧
      PuzzleActive c Γ (x n) (q n) m (t n) ∧
      puzzlePiece c Γ (m + t n) (y n (s n)) = P n (t n)) ∧
    Tendsto (fun n => hyperbolicDistance (P n (t n)) (y n (t n)) (y n (s n))) F (𝓝 0) ∧
    Tendsto (fun n => lagRadius c Γ (x n) (q n) m (s n) /
      conformalRadius (P n (t n)) (y n (s n))) F (𝓝 1) := by
  intro F t y P
  have hadm := eventually_central_admissible c μ Γ U r m x q ζ hist.1
  have hmem : ∀ᶠ n in F, PuzzleActive c Γ (x n) (q n) m (s n) ∧
      PuzzleActive c Γ (x n) (q n) m (t n) ∧ y n (s n) ∈ P n (t n) := by
    filter_upwards [hs, thirds.1, hadm] with n hn ht hd
    obtain ⟨hls, hsh, hp⟩ := hn
    obtain ⟨_, hal, _, hhb, hbq, _, _, _, _, _, _, _, _, shift⟩ := ht
    have hact : PuzzleActive c Γ (x n) (q n) m (s n) := by
      refine ⟨by omega, ?_⟩
      by_contra hz
      simp [lagHeight_of_zero_not_mem c Γ (x n) (q n) m (s n) hz] at hp
    obtain ⟨ha, hsub⟩ := shift (s n) (by omega) (by omega) hact
    exact ⟨hact, ha, hsub (mem_connectedComponentIn (hd.2 _ (by omega)))⟩
  refine ⟨hmem.mono fun _ hn => ⟨hn.1, hn.2.1, (connectedComponentIn_eq hn.2.2).symm⟩, ?_, ?_⟩
  · apply distance_tendsto_zero_of_green
    · filter_upwards [hmem, hadm] with n hn hd
      have htdef := hd.2 (t n) hn.2.1.1
      obtain ⟨hdom, hsc, hp⟩ := puzzlePiece_domain hist.1.2.1 htdef
      exact ⟨hdom.2.1, hsc, hp, mem_connectedComponentIn htdef, hn.2.2⟩
    · intro L
      filter_upwards [hg L, hs] with n hgn hn
      have he : t n + T n = s n := by dsimp [t]; omega
      simpa only [he] using hgn (t n) (by dsimp [t]; omega) ((Nat.sub_le _ _).trans hn.2.1)
  · have hrange : ∀ᶠ n in F, 1 ≤ a n ∧ 1 ≤ T n ∧ a n + T n ≤ l n ∧
        l n ≤ h n ∧ h n ≤ b n ∧ b n < q n ∧ relativeWidth c Γ (x n) (q n) m (a n) ≤ 1 := by
      filter_upwards [thirds.1, thirds.2.1.eventually_ge_atTop 1] with n hn he
      obtain ⟨ha, _, hlh, hhb, hbq, hT, _, hW, _⟩ := hn
      refine ⟨ha, hT, ?_, hlh, hhb.le, hbq, hW⟩
      by_contra! hbad
      change 1 ≤ ∑ j ∈ Finset.Icc (a n + T n) (l n - 1 - T n),
        (lagHeight c Γ (x n) (q n) m j).toReal ^ 2 at he
      rw [Finset.Icc_eq_empty_of_lt (by omega : l n - 1 - T n < a n + T n),
        Finset.sum_empty] at he
      norm_num at he
    obtain ⟨_, _, _, _, hradius, hδ⟩ :=
      radii c μ Γ U r m x q ζ a b T l h hist hrange thirds.2.1
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hδ
    filter_upwards [hradius, hs, hmem] with n hr hn hm
    obtain ⟨hpos, hle⟩ := hr.2 (s n) (by omega) hn.2.1
    have he : puzzlePiece c Γ (m + t n) (y n (s n)) = P n (t n) :=
      (connectedComponentIn_eq hm.2.2).symm
    change 0 ≤ 1 - lagRadius c Γ (x n) (q n) m (s n) /
      conformalRadius (puzzlePiece c Γ (m + t n) (y n (s n))) (y n (s n)) at hpos
    change dist (lagRadius c Γ (x n) (q n) m (s n) /
      conformalRadius (P n (t n)) (y n (s n))) 1 ≤ _
    rw [← he, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (sub_nonneg.mp hpos)), neg_sub]
    exact hle

theorem vanishing_width_shift_pair_conditional :
    vanishing_width_shift_proximity_type → shifted_radius_estimate_type →
      vanishing_width_shift_pair_type := by
  classical
  intro proximity radii c μ Γ U r m x q ζ hist
  obtain ⟨ε, w, C, _, hε, hw, hC, _, a, b, T, l, h, _, thirds, _, hgreen⟩ :=
    proximity c μ Γ U r m x q ζ hist
  let F := Specs.YeChenExp.Limits.freeFilter U
  let u := fun n j => (lagHeight c Γ (x n) (q n) m j).toReal
  let E := fun n i j => Specs.YeChenExp.CEnergyDef.intervalEnergy c Γ (x n) (q n) m i j
  let A := fun n => ∑ j ∈ Finset.Icc (l n + T n) (h n), u n (j - T n) ^ 2
  let D := fun n => E n (l n + T n) (h n)
  have energy_sum (n i j : ℕ) : E n i j = ∑ k ∈ Finset.Icc i j, u n k ^ 2 := rfl
  have hblocks := thirds.1
  have hmiddle := thirds.2.2.1
  have hFmid : ∀ᶠ n in F, l n + T n ≤ h n - T n := by
    filter_upwards [hmiddle.eventually_ge_atTop 1] with n hn
    by_contra! ht
    change 1 ≤ E n (l n + T n) (h n - T n) at hn
    rw [energy_sum, Finset.Icc_eq_empty_of_lt ht, Finset.sum_empty] at hn
    norm_num at hn
  have hD : Tendsto D F atTop := by
    refine tendsto_atTop_mono (fun n => ?_) hmiddle
    simp only [D, energy_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Icc_subset_Icc_right (Nat.sub_le _ _)) (fun j _ _ => sq_nonneg _)
  have hAD : ∀ᶠ n in F, |A n - D n| ≤ C := by
    filter_upwards [hblocks, hFmid] with n hn hm
    obtain ⟨ha, hal, hlh, hhb, hbq, hT, hab, hW, _, _, _, _, hbound, hshift⟩ := hn
    have hhT : T n ≤ h n := by omega
    have hleft := hbound (l n) (l n + T n - 1) (by omega) (by omega) (by omega) (by omega)
    have hright := hbound (h n - T n + 1) (h n) (by omega) (by omega) (by omega) (by omega)
    change E n _ _ ≤ C at hleft hright
    rw [energy_sum] at hleft hright
    simpa only [A, D, energy_sum, sum_shifted_Icc (fun j => u n j ^ 2) hhT] using
      middle_sum_difference (fun j => u n j ^ 2) (fun j => sq_nonneg _) hT hm hleft hright
  have hratio := tendsto_energy_quotient hD hAD
  let η := fun n => |A n / D n - 1|
  have hη : Tendsto η F (𝓝 0) := by
    simpa only [η, Real.dist_eq] using tendsto_iff_dist_tendsto_zero.mp hratio
  let Good := fun n j => j ∈ Finset.Icc (l n + T n) (h n) ∧ 0 < u n j ∧
    u n (j - T n) ≤ (1 + η n) * u n j
  have hGood : ∀ᶠ n in F, ∃ j, Good n j := by
    filter_upwards [hD.eventually_ge_atTop 1] with n hn
    change 1 ≤ E n (l n + T n) (h n) at hn
    rw [energy_sum] at hn
    exact exists_height_le_average _ (u n) (fun j => u n (j - T n))
      (fun _ => ENNReal.toReal_nonneg) (by linarith)
  let s := fun n => Classical.epsilon (Good n)
  have hs : ∀ᶠ n in F, Good n (s n) :=
    hGood.mono fun _ hn => Classical.epsilon_spec hn
  obtain ⟨hact, hdist, hrad⟩ := middle_shift_geometry radii hist thirds hgreen s
    (hs.mono fun _ hn => ⟨(Finset.mem_Icc.mp hn.1).1, (Finset.mem_Icc.mp hn.1).2,
      pow_pos hn.2.1 2⟩)
  refine ⟨ε, w, C, hε, hw, hC, a, b, T, l, h, s, η, thirds, hratio, hη, ?_, hdist, hrad⟩
  filter_upwards [hs, hact] with n hn ha
  obtain ⟨hls, hsh⟩ := Finset.mem_Icc.mp hn.1
  exact ⟨hls, hsh, ha.1, ha.2.1, hn.2.1, abs_nonneg _, hn.2.2, ha.2.2⟩

end YeChenExp

theorem _root_.«YeChenExp».«vanishing_width_shift_pair» : _root_.«Specs».«YeChenExp».«MShiftPair».«vanishing_width_shift_pair_type» :=
  @_root_.«YeChenExp».«vanishing_width_shift_pair_conditional» (@_root_.«YeChenExp».«vanishing_width_shift_proximity») (@_root_.«YeChenExp».«shifted_radius_estimate»)

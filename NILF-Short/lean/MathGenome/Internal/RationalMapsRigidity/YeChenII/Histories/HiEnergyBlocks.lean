import MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.EnergyTest
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiEnergyBlocks
import Batteries.Tactic.OpenPrivate

open scoped BigOperators
open Finset

noncomputable section

namespace YeChenII

open HiEnergyBlocksSpec (positiveEnergyGaps)

open private dirichletPairing_self_nonneg dirichlet_quad chartRegion_univ from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.EnergyTest

private abbrev energy (u : S → ℝ) : ℝ := EnergySpec.dirichletPairing u u

private theorem finiteEnergy_zero : HasFiniteDirichletEnergy (0 : S → ℝ) := by
  refine ⟨continuous_const, 0, 0, ?_, MeasureTheory.MemLp.zero, MeasureTheory.MemLp.zero⟩
  intro c
  rw [chartRegion_univ]
  refine ⟨fun _ _ => by simp, fun _ _ => by simp, fun _ _ => by simp, ?_, ?_⟩ <;>
    exact ⟨isOpen_univ, MeasureTheory.locallyIntegrableOn_zero,
      MeasureTheory.locallyIntegrableOn_zero, fun _ _ => by simp [QcSpec.planeTestPairing]⟩

private theorem finiteEnergy_sum {ι : Type*} {s : Finset ι} {u : ι → S → ℝ}
    (hu : ∀ i ∈ s, HasFiniteDirichletEnergy (u i)) :
    HasFiniteDirichletEnergy (∑ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using finiteEnergy_zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact finiteEnergy_add (hu i (mem_insert_self i s))
      (ih fun j hj => hu j (mem_insert_of_mem hj))

private theorem finiteEnergy_sub {u v : S → ℝ} (hu : HasFiniteDirichletEnergy u)
    (hv : HasFiniteDirichletEnergy v) : HasFiniteDirichletEnergy (u - v) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ v]
  exact finiteEnergy_add hu (finiteEnergy_smul (-1) hv)

private theorem pairing_sum_left {ι : Type*} {s : Finset ι} {u : ι → S → ℝ} {w : S → ℝ}
    (hu : ∀ i ∈ s, HasFiniteDirichletEnergy (u i)) (hw : HasFiniteDirichletEnergy w) :
    EnergySpec.dirichletPairing (∑ i ∈ s, u i) w = ∑ i ∈ s, EnergySpec.dirichletPairing (u i) w := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (dirichletPairing_smul_left 0 hw hw)
  | @insert i s hi ih =>
    have hs : ∀ j ∈ s, HasFiniteDirichletEnergy (u j) :=
      fun j hj => hu j (mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      dirichletPairing_add_left (hu i (mem_insert_self i s)) (finiteEnergy_sum hs) hw, ih hs]

private theorem pairing_sum_both {ι κ : Type*} {s : Finset ι} {t : Finset κ}
    {u : ι → S → ℝ} {w : κ → S → ℝ}
    (hu : ∀ i ∈ s, HasFiniteDirichletEnergy (u i))
    (hw : ∀ j ∈ t, HasFiniteDirichletEnergy (w j)) :
    EnergySpec.dirichletPairing (∑ i ∈ s, u i) (∑ j ∈ t, w j) =
      ∑ i ∈ s, ∑ j ∈ t, EnergySpec.dirichletPairing (u i) (w j) := by
  rw [pairing_sum_left hu (finiteEnergy_sum hw)]
  refine sum_congr rfl fun i hi => ?_
  rw [dirichletPairing_comm, pairing_sum_left hw (hu i hi)]
  exact sum_congr rfl fun j _ => dirichletPairing_comm _ _

private theorem pairing_smul_both {u w : S → ℝ} (hu : HasFiniteDirichletEnergy u)
    (hw : HasFiniteDirichletEnergy w) (a b : ℝ) :
    EnergySpec.dirichletPairing (a • u) (b • w) = (a * b) * EnergySpec.dirichletPairing u w := by
  rw [dirichletPairing_smul_left a hu (finiteEnergy_smul b hw),
    dirichletPairing_comm u, dirichletPairing_smul_left b hw hu,
    dirichletPairing_comm w u, mul_assoc]

private theorem pairing_le_energy_average {u w : S → ℝ} (hu : HasFiniteDirichletEnergy u)
    (hw : HasFiniteDirichletEnergy w) :
    EnergySpec.dirichletPairing u w ≤ (energy u + energy w) / 2 := by
  have h := (dirichletPairing_self_nonneg _).trans_eq (dirichlet_quad hu hw (-1))
  linarith only [h]

private theorem energy_sub_le {u w : S → ℝ} (hu : HasFiniteDirichletEnergy u)
    (hw : HasFiniteDirichletEnergy w) :
    energy (u - w) ≤ 2 * (energy u + energy w) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ w]
  unfold energy
  rw [dirichlet_quad hu hw]
  have h := (dirichletPairing_self_nonneg _).trans_eq (dirichlet_quad hu hw 1)
  linarith only [h]

/-- A positive entry costs the average of the two diagonal bounds. By symmetry
each bound is charged once per positive entry in its row. -/
private theorem energy_sum_le_of_positive_count {ι : Type*} (s : Finset ι)
    (u : ι → S → ℝ) (d : ι → ℝ) (N : ℕ)
    (hu : ∀ i ∈ s, HasFiniteDirichletEnergy (u i))
    (hd : ∀ i ∈ s, energy (u i) ≤ d i)
    (hcount : ∀ i ∈ s,
      (s.filter (fun j => 0 < EnergySpec.dirichletPairing (u i) (u j))).card ≤ N) :
    energy (∑ i ∈ s, u i) ≤ (N : ℝ) * ∑ i ∈ s, d i := by
  classical
  let mask (i j : ι) (r : ℝ) := if 0 < EnergySpec.dirichletPairing (u i) (u j) then r else 0
  have hsymm (i j : ι) (r : ℝ) : mask j i r = mask i j r := by
    simp only [mask, dirichletPairing_comm (u j) (u i)]
  have hswap :
      (∑ i ∈ s, ∑ j ∈ s, mask i j (d j / 2)) =
        ∑ i ∈ s, ∑ j ∈ s, mask i j (d i / 2) := by
    rw [Finset.sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => hsymm i j _
  change EnergySpec.dirichletPairing (∑ i ∈ s, u i) (∑ i ∈ s, u i) ≤ _
  rw [pairing_sum_both hu hu]
  calc
    _ ≤ ∑ i ∈ s, ∑ j ∈ s, (mask i j (d i / 2) + mask i j (d j / 2)) := by
      refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
      by_cases hp : 0 < EnergySpec.dirichletPairing (u i) (u j)
      · simp only [mask, hp, ite_true]
        linarith only [pairing_le_energy_average (hu i hi) (hu j hj), hd i hi, hd j hj]
      · simpa [mask, hp] using le_of_not_gt hp
    _ = 2 * ∑ i ∈ s, ∑ j ∈ s, mask i j (d i / 2) := by
      simp only [sum_add_distrib, hswap, two_mul]
    _ ≤ _ := by
      rw [mul_sum, mul_sum]
      refine sum_le_sum fun i hi => ?_
      have hc := hcount i hi
      have hdi : 0 ≤ d i / 2 :=
        div_nonneg ((dirichletPairing_self_nonneg _).trans (hd i hi)) (by norm_num)
      simp only [mask, ← sum_filter, sum_const, nsmul_eq_mul]
      calc
        _ ≤ 2 * ((N : ℝ) * (d i / 2)) := by
          gcongr
        _ = _ := by ring

private theorem weighted_pairing_le_zero {v : ℤ → ℝ} {u : ℤ → S → ℝ} {i j : ℤ}
    (hi : HasFiniteDirichletEnergy (u i)) (hj : HasFiniteDirichletEnergy (u j))
    (hvi : 0 ≤ v i) (hvj : 0 ≤ v j) (hij : EnergySpec.dirichletPairing (u i) (u j) ≤ 0) :
    EnergySpec.dirichletPairing (v i • u i) (v j • u j) ≤ 0 := by
  rw [pairing_smul_both hi hj]
  exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hvi hvj) hij

/-- In a single block, a positive partner is determined by its signed difference
from the given index. The diagonal uses difference zero. -/
private theorem energy_block_family {s gaps : Finset ℤ} {q : ℤ} {P : ℕ} {H : ℝ}
    {v : ℤ → ℝ} {u : ℤ → S → ℝ}
    (hq : ∀ i ∈ s, ∀ j ∈ s, j - i < q)
    (hv : ∀ i ∈ s, 0 ≤ v i) (hu : ∀ i ∈ s, HasFiniteDirichletEnergy (u i))
    (hH : ∀ i ∈ s, energy (u i) ≤ H) (hP : gaps.card ≤ P)
    (hgap : ∀ i ∈ s, ∀ j ∈ s, i < j → j - i < q →
      0 < EnergySpec.dirichletPairing (u i) (u j) → j - i ∈ gaps) :
    energy (∑ i ∈ s, v i • u i) ≤ H * (1 + 2 * (P : ℝ)) * ∑ i ∈ s, v i ^ 2 := by
  classical
  let w : ℤ → S → ℝ := fun i => v i • u i
  have hc (i : ℤ) (hi : i ∈ s) :
      (s.filter (fun j => 0 < EnergySpec.dirichletPairing (w i) (w j))).card ≤ 1 + 2 * P := by
    let signedGaps := insert 0 (gaps ∪ gaps.image (fun k => -k))
    have hcard : signedGaps.card ≤ 1 + 2 * P := by
      have hneg : (gaps.image (fun k => -k)).card ≤ gaps.card := card_image_le
      have hunion := card_union_le gaps (gaps.image (fun k => -k))
      have hins := card_insert_le 0 (gaps ∪ gaps.image (fun k => -k))
      dsimp [signedGaps]
      omega
    refine (card_le_card_of_injOn (fun j => j - i) ?_ ?_).trans hcard
    · intro j hj
      obtain ⟨hjs, hp⟩ := mem_filter.mp (Finset.mem_coe.mp hj)
      have hpos : 0 < EnergySpec.dirichletPairing (u i) (u j) := by
        by_contra! hn
        exact (not_lt_of_ge (weighted_pairing_le_zero (hu i hi) (hu j hjs)
          (hv i hi) (hv j hjs) hn)) hp
      change j - i ∈ insert 0 (gaps ∪ gaps.image (fun k => -k))
      rcases lt_trichotomy j i with hji | rfl | hij
      · have hrev : 0 < EnergySpec.dirichletPairing (u j) (u i) := by
          rwa [dirichletPairing_comm]
        exact mem_insert_of_mem (mem_union_right _ (mem_image.mpr
          ⟨i - j, hgap j hjs i hi hji (hq j hjs i hi) hrev, by omega⟩))
      · simp
      · exact mem_insert_of_mem (mem_union_left _ (hgap i hi j hjs hij (hq i hi j hjs) hpos))
    · intro j _ k _ h
      change j - i = k - i at h
      omega
  have hcap (i : ℤ) (hi : i ∈ s) : energy (w i) ≤ H * v i ^ 2 := by
    change EnergySpec.dirichletPairing (v i • u i) (v i • u i) ≤ _
    rw [pairing_smul_both (hu i hi) (hu i hi) (v i) (v i), ← pow_two, mul_comm H]
    exact mul_le_mul_of_nonneg_left (hH i hi) (sq_nonneg _)
  have h := energy_sum_le_of_positive_count s w (fun i => H * v i ^ 2) (1 + 2 * P)
    (fun i hi => finiteEnergy_smul (v i) (hu i hi)) hcap hc
  push_cast at h
  rw [← mul_sum] at h
  exact h.trans_eq (by ring)

private theorem block_index_bounds (a q i : ℤ) (hq : 0 < q) :
    (i - a) / q * q ≤ i - a ∧ i - a < (i - a) / q * q + q := by
  refine ⟨Int.ediv_mul_le _ hq.ne', ?_⟩
  have h := Int.lt_mul_of_ediv_lt (a := i - a) hq (lt_add_one ((i - a) / q))
  simpa only [add_mul, one_mul] using h

/-- Alternating the signs cancels all adjacent cross terms. All remaining
off-diagonal terms are nonpositive, so the factor is two, even for a short last block. -/
private theorem parity_bound (s : Finset ℤ) (u : ℤ → S → ℝ)
    (hu : ∀ i ∈ s, HasFiniteDirichletEnergy (u i))
    (hfar : ∀ k ∈ s, ∀ l ∈ s, k + 1 < l → EnergySpec.dirichletPairing (u k) (u l) ≤ 0) :
    energy (∑ i ∈ s, u i) ≤ 2 * ∑ i ∈ s, energy (u i) := by
  let a (i : ℤ) : ℝ := if i % 2 = 0 then 1 else -1
  let v i := a i • u i
  have hv i hi : HasFiniteDirichletEnergy (v i) := finiteEnergy_smul (a i) (hu i hi)
  refine (le_add_of_nonneg_right (dirichletPairing_self_nonneg (∑ i ∈ s, v i))).trans ?_
  unfold energy
  rw [pairing_sum_both hu hu, pairing_sum_both (s := s) hv hv, ← sum_add_distrib, mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [← sum_add_distrib]
  apply le_trans (sum_le_sum_of_subset_of_nonpos (singleton_subset_iff.mpr hi) ?_)
  · rw [sum_singleton]
    unfold v
    rw [pairing_smul_both (hu i hi) (hu i hi), show a i * a i = 1 by unfold a; split <;> norm_num,
      one_mul, two_mul]
  · intro j hj hjnot
    have hne : j ≠ i := fun h => hjnot (mem_singleton.mpr h)
    unfold v
    rw [pairing_smul_both (hu i hi) (hu j hj)]
    have hsame (h : i % 2 = j % 2) : EnergySpec.dirichletPairing (u i) (u j) ≤ 0 := by
      rcases lt_or_gt_of_ne hne with hji | hij
      · rw [dirichletPairing_comm]
        exact hfar j hj i hi (by omega)
      · exact hfar i hi j hj (by omega)
    unfold a
    split_ifs <;> norm_num <;> linarith only [hsame (by omega)]

theorem historyEnergyBlocks : HiEnergyBlocksSpec.historyEnergyBlocks_type := by
  classical
  intro a b q P H v hD hY hq hv hfin hH hP hlong
  let s := Icc a b
  let blockIndex (i : ℤ) := (i - a) / q
  let keys := s.image blockIndex
  let block (k : ℤ) := s.filter fun i => blockIndex i = k
  let p (i : ℤ) := hD i - hY i
  let w (i : ℤ) := v i • p i
  let W (k : ℤ) := ∑ i ∈ block k, w i
  let gaps := positiveEnergyGaps a b q hD hY
  have hqpos : 0 < q := by omega
  have hmem {i k : ℤ} (hi : i ∈ block k) : i ∈ s ∧ blockIndex i = k :=
    mem_filter.mp hi
  have hbounds {i k : ℤ} (hi : i ∈ block k) : k * q ≤ i - a ∧ i - a < k * q + q := by
    have h := block_index_bounds a q i hqpos
    change blockIndex i * q ≤ i - a ∧ i - a < blockIndex i * q + q at h
    rwa [(hmem hi).2] at h
  have hw (i : ℤ) (hi : i ∈ s) : HasFiniteDirichletEnergy (w i) :=
    finiteEnergy_smul (v i) (finiteEnergy_sub (hfin i hi).1 (hfin i hi).2)
  have hW (k : ℤ) : HasFiniteDirichletEnergy (W k) :=
    finiteEnergy_sum fun i hi => hw i (hmem hi).1
  have hfar (k : ℤ) (_ : k ∈ keys) (l : ℤ) (_ : l ∈ keys) (hkl : k + 1 < l) :
      EnergySpec.dirichletPairing (W k) (W l) ≤ 0 := by
    change EnergySpec.dirichletPairing (∑ i ∈ block k, w i) (∑ j ∈ block l, w j) ≤ 0
    rw [pairing_sum_both (fun i hi => hw i (hmem hi).1) (fun j hj => hw j (hmem hj).1)]
    refine sum_nonpos fun i hi => sum_nonpos fun j hj => ?_
    have his := (hmem hi).1
    have hjs := (hmem hj).1
    have hki := (hbounds hi).2
    have hlj := (hbounds hj).1
    have hmul := mul_le_mul_of_nonneg_right (show k + 2 ≤ l by omega) hqpos.le
    rw [add_mul] at hmul
    have hgap : q ≤ j - i := by linarith only [hki, hlj, hmul]
    exact weighted_pairing_le_zero
      (finiteEnergy_sub (hfin i his).1 (hfin i his).2)
      (finiteEnergy_sub (hfin j hjs).1 (hfin j hjs).2)
      (hv i his) (hv j hjs) (hlong i his j hjs hgap)
  have hblock (k : ℤ) :
      energy (W k) ≤ 4 * H * (1 + 2 * (P : ℝ)) * ∑ i ∈ block k, v i ^ 2 := by
    have hshort (i : ℤ) (hi : i ∈ block k) (j : ℤ) (hj : j ∈ block k) : j - i < q := by
      have hki := (hbounds hi).1
      have hkj := (hbounds hj).2
      omega
    have hgap (i : ℤ) (hi : i ∈ block k) (j : ℤ) (hj : j ∈ block k)
        (hij : i < j) (hnear : j - i < q)
        (hp : 0 < EnergySpec.dirichletPairing (hD i) (hD j) ∨
          0 < EnergySpec.dirichletPairing (hY i) (hY j)) : j - i ∈ gaps := by
      change j - i ∈ positiveEnergyGaps a b q hD hY
      unfold positiveEnergyGaps
      exact mem_filter.mpr
        ⟨mem_Ioo.mpr ⟨by omega, hnear⟩, i, (hmem hi).1, j, (hmem hj).1, rfl, hp⟩
    have hDblock := energy_block_family hshort (fun i hi => hv i (hmem hi).1)
      (fun i hi => (hfin i (hmem hi).1).1) (fun i hi => (hH i (hmem hi).1).1) hP
      (fun i hi j hj hij hn hp => hgap i hi j hj hij hn (Or.inl hp))
    have hYblock := energy_block_family hshort (fun i hi => hv i (hmem hi).1)
      (fun i hi => (hfin i (hmem hi).1).2) (fun i hi => (hH i (hmem hi).1).2) hP
      (fun i hi j hj hij hn hp => hgap i hi j hj hij hn (Or.inr hp))
    have hW_eq : W k = (∑ i ∈ block k, v i • hD i) - (∑ i ∈ block k, v i • hY i) := by
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun i _ => smul_sub (v i) (hD i) (hY i)
    rw [hW_eq]
    have hsub := energy_sub_le
      (finiteEnergy_sum (s := block k) fun i hi => finiteEnergy_smul (v i) (hfin i (hmem hi).1).1)
      (finiteEnergy_sum (s := block k) fun i hi => finiteEnergy_smul (v i) (hfin i (hmem hi).1).2)
    linarith only [hsub, hDblock, hYblock]
  have hmaps : ∀ i ∈ s, blockIndex i ∈ keys := fun i hi => mem_image_of_mem _ hi
  have hgroup : (∑ k ∈ keys, W k) = ∑ i ∈ s, w i :=
    sum_fiberwise_of_maps_to hmaps w
  have hgroup_sq : (∑ k ∈ keys, ∑ i ∈ block k, v i ^ 2) = ∑ i ∈ s, v i ^ 2 :=
    sum_fiberwise_of_maps_to hmaps (fun i => v i ^ 2)
  change energy (∑ i ∈ s, w i) ≤ 12 * H * (1 + 2 * (P : ℝ)) * ∑ i ∈ s, v i ^ 2
  rw [← hgroup]
  calc
    _ ≤ 3 * ∑ k ∈ keys, energy (W k) := by
      -- Keep the published interface, which allows the weaker factor three.
      exact (parity_bound keys W (fun k _ => hW k) hfar).trans
        (mul_le_mul_of_nonneg_right (by norm_num) (sum_nonneg fun _ _ => dirichletPairing_self_nonneg _))
    _ ≤ 3 * ∑ k ∈ keys, (4 * H * (1 + 2 * (P : ℝ)) * ∑ i ∈ block k, v i ^ 2) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => hblock k) (by norm_num)
    _ = _ := by
      rw [← mul_sum, hgroup_sq]
      ring

end YeChenII

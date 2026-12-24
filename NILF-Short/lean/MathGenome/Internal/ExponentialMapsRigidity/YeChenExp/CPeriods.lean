import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CPeriods
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CPeriodLift
import Batteries.Tactic.OpenPrivate

open Function Set

namespace YeChenExp

open Specs.YeChenExp.CPeriods
open private lift_previous_block orbit_add from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CPeriodLift

theorem leastPeriods_nested : leastPeriods_nested_type := by
  intro c Γ n hΓ hn hprefix
  exact ⟨fun _ hk hkn => leastPeriod_mono hΓ hk hkn hprefix,
    leastPeriod_eq_depth_of_mem_boundary hΓ hn hprefix⟩

private theorem period_remainder {c : ℂ} {Γ : Set ℂ} {N d s k u : ℕ}
    (hΓ : PuzzleBoundary c Γ) (hd : PuzzlePeriod c Γ N d)
    (hs : PuzzlePeriod c Γ N s) (hk : 0 < k) (hu : 0 < u)
    (heq : s = k * d + u) :
    PuzzlePeriod c Γ (N - k * d) u := by
  have hsN := hs.2.1
  have hmem := PuzzlePeriod.orbit_mul_mem hΓ hd hk (show k * d < N by omega)
  have hprefix := PuzzlePeriod.centralPrefix hΓ hd
  have hdepth : N - k * d - u + u = N - k * d := by omega
  have hdef : PuzzlePieceDefined c Γ (N - k * d - u + u) 0 :=
    hprefix _ (by omega)
  have hmap := puzzlePiece_mapsTo hdef
  change MapsTo ((f c)^[u]) (centralPiece c Γ (N - k * d - u + u))
    (puzzlePiece c Γ (N - k * d - u) (a c u)) at hmap
  rw [hdepth] at hmap
  have ha : (f c)^[u] (a c (k * d)) ∈ puzzlePiece c Γ (N - k * d - u) (a c u) :=
    hmap hmem
  rw [orbit_add, show u + k * d = s by omega, show N - k * d - u = N - s by omega] at ha
  refine ⟨hu, by omega, ?_⟩
  change a c u ∈ centralPiece c Γ (N - k * d - u)
  rw [show N - k * d - u = N - s by omega]
  have heq : puzzlePiece c Γ (N - s) (a c u) = centralPiece c Γ (N - s) :=
    (connectedComponentIn_eq ha).trans (connectedComponentIn_eq hs.2.2).symm
  rw [← heq]
  exact mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp ⟨_, ha⟩)

/-- A first jump above `u` in this interval would have sum at most its depth. -/
private theorem leastPeriod_le_of_jump_bound {c : ℂ} {Γ : Set ℂ} {L M u d : ℕ}
    (hΓ : PuzzleBoundary c Γ) (hLM : L ≤ M)
    (hprefix : CentralPrefix c Γ (M - 1))
    (hstart : leastPeriod c Γ L ≤ u) (hend : leastPeriod c Γ M ≤ d)
    (hsum : u + d ≤ L + 1)
    (hjump : ∀ j, L < j → j ≤ M →
      leastPeriod c Γ (j - 1) < leastPeriod c Γ j →
      j < leastPeriod c Γ (j - 1) + leastPeriod c Γ j) :
    leastPeriod c Γ M ≤ u := by
  suffices ∀ j, L ≤ j → j ≤ M → leastPeriod c Γ j ≤ u from this M hLM le_rfl
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => exact fun _ => hstart
  | succ j hj ih =>
    intro hjM
    have hprev := ih (by omega)
    have hcur : leastPeriod c Γ (j + 1) ≤ d :=
      (leastPeriod_mono hΓ (Nat.succ_pos j) hjM hprefix).trans hend
    by_contra! hlt
    have hlt' := hjump (j + 1) (by omega) hjM (by simpa using hprev.trans_lt hlt)
    simp only [Nat.add_sub_cancel] at hlt'
    omega

private theorem period_dvd_of_jumps {c : ℂ} {Γ : Set ℂ} {n s : ℕ}
    (hΓ : PuzzleBoundary c Γ) (hn : 1 ≤ n) (hprefix : CentralPrefix c Γ (n - 1))
    (hperiodS : PuzzlePeriod c Γ n s) (hsum : s + leastPeriod c Γ n ≤ n + 1)
    (hjump : ∀ j, 2 ≤ j → j ≤ n → leastPeriod c Γ (j - 1) < leastPeriod c Γ j →
      j < leastPeriod c Γ (j - 1) + leastPeriod c Γ j) :
    leastPeriod c Γ n ∣ s := by
  let d := leastPeriod c Γ n
  change d ∣ s
  change s + d ≤ n + 1 at hsum
  have hsN := hperiodS.2.1
  have hmin : d ≤ s := (leastPeriod_spec c Γ n hn hprefix).2.2 s hperiodS
  have hperiodD : PuzzlePeriod c Γ n d :=
    (leastPeriod_spec c Γ n hn hprefix).1.resolve_left (show d ≠ n by omega)
  have hd := hperiodD.1
  let k := s / d
  let u := s % d
  have heq : k * d + u = s := Nat.div_add_mod' s d
  have hk : 0 < k := Nat.div_pos hmin hd
  have hu : u < d := Nat.mod_lt s hd
  apply Nat.dvd_of_mod_eq_zero
  change u = 0
  by_contra! hu0
  let L := n - k * d
  have hL : u < L := by dsimp [L]; omega
  have hrem : PuzzlePeriod c Γ L u :=
    period_remainder hΓ hperiodD hperiodS hk (by omega) heq.symm
  have hminL := (leastPeriod_spec c Γ L (by omega)
    (fun j hj => hprefix j (by dsimp [L] at *; omega))).2.2 u hrem
  have hdle := leastPeriod_le_of_jump_bound hΓ
    (Nat.sub_le n (k * d)) hprefix hminL (le_refl d)
    (show u + d ≤ L + 1 by dsimp [L]; omega)
    (fun j hLj hj => hjump j (by omega) hj)
  change d ≤ u at hdle
  omega

theorem leastPeriod_jump : leastPeriod_jump_type := by
  intro c Γ n
  change PuzzleBoundary c Γ → 2 ≤ n → CentralPrefix c Γ (n - 1) →
    leastPeriod c Γ (n - 1) < leastPeriod c Γ n →
    n < leastPeriod c Γ (n - 1) + leastPeriod c Γ n
  intro hΓ
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn hprefix hlt
    let d := leastPeriod c Γ (n - 1)
    let s := leastPeriod c Γ n
    change d < s at hlt
    change n < d + s
    by_contra! hsum
    have hprefix' : CentralPrefix c Γ (n - 1 - 1) :=
      fun j hj => hprefix j (by omega)
    have hperiodD : PuzzlePeriod c Γ (n - 1) d :=
      (leastPeriod_spec c Γ (n - 1) (by omega) hprefix').1.resolve_left
        (show d ≠ n - 1 by omega)
    have hd := hperiodD.1
    have hperiodS : PuzzlePeriod c Γ n s :=
      (leastPeriod_spec c Γ n (by omega) hprefix).1.resolve_left
        (show s ≠ n by omega)
    have hjump (j : ℕ) (hj : 2 ≤ j) (hjn : j ≤ n - 1) :
        leastPeriod c Γ (j - 1) < leastPeriod c Γ j →
        j < leastPeriod c Γ (j - 1) + leastPeriod c Γ j :=
      ih j (by omega) hj (fun i hi => hprefix i (by omega))
    have hdvd : d ∣ s := by
      by_cases hd1 : d = 1
      · exact hd1.symm ▸ one_dvd s
      have hs' := PuzzlePeriod.persist hΓ hperiodS (show s < n - 1 by omega) (by omega)
      exact period_dvd_of_jumps hΓ (by omega) hprefix' hs' (show s + d ≤ n - 1 + 1 by omega) hjump
    obtain ⟨k, hk⟩ := hdvd
    rw [Nat.mul_comm] at hk
    cases k with
    | zero => simp at hk; omega
    | succ k =>
      have hmul : k * d + d = s := by rw [hk, Nat.succ_mul]
      have hkpos : 1 ≤ k := Nat.pos_of_ne_zero (by intro h; rw [h, zero_mul] at hmul; omega)
      let L := n - 1 - k * d
      have hL : 2 * d - 1 ≤ L := by dsimp [L]; omega
      have hLpos : 1 ≤ L := by omega
      have hLM : L ≤ n - 1 := Nat.sub_le _ _
      have hp : leastPeriod c Γ L = d := by
        have hle : leastPeriod c Γ L ≤ d := leastPeriod_mono hΓ hLpos hLM hprefix'
        exact le_antisymm hle (leastPeriod_le_of_jump_bound hΓ hLM hprefix' le_rfl (le_refl d)
          (by omega) (fun j hLj hjn => hjump j (by omega) hjn))
      -- Lifting just the preceding multiple contradicts minimality at depth n.
      have hret := lift_previous_block hΓ hprefix hperiodD hkpos (by omega) hp
        (by rw [← hk]; exact hperiodS.2.2)
      have hper : PuzzlePeriod c Γ n (k * d) := ⟨Nat.mul_pos hkpos hd, by omega, hret⟩
      have hmin : s ≤ k * d := (leastPeriod_spec c Γ n (by omega) hprefix).2.2 _ hper
      omega

theorem leastPeriod_dvd : leastPeriod_dvd_type := by
  intro c Γ n s hΓ hn hprefix hperiodS hsum
  exact period_dvd_of_jumps hΓ hn hprefix hperiodS hsum
    (fun j hj hjn => leastPeriod_jump hΓ hj (fun i hi => hprefix i (by omega)))

end YeChenExp

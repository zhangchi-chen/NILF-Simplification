import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CPuzzle
open Function Set YeChenExp

namespace PartIFixedDepth

/-- At any preassigned depth the extra condition of Corollary 13.4 follows
from recurrence. The radius here can depend on the cut and the depth. -/
theorem recurrent_cut {c : ℂ} {Γ : Set ℂ} (hΓ : PuzzleBoundary c Γ)
    (hr : Recurs c) (m : ℕ) :
    0 ∉ puzzleBoundaryAt c Γ m ∧
    ∃ ε : ℝ, 0 < ε ∧ ∀ (x : ℂ) (q : ℕ),
      ‖lagPoint c x q 0‖ < ε → PuzzleAdmissible c Γ x q m := by
  have hz : 0 ∉ puzzleBoundaryAt c Γ m := recurs_centralOrbitAvoids hΓ hr m
  have hf : Continuous (f c) := continuous_const.mul Complex.continuous_exp
  have ho : IsOpen (puzzleBoundaryAt c Γ m)ᶜ :=
    (hΓ.2.2.1.preimage (hf.iterate m)).isOpen_compl
  obtain ⟨ε, he, hsub⟩ := Metric.isOpen_iff.mp ho (0 : ℂ) hz
  refine ⟨hz, ε, he, ?_⟩
  intro x q hx
  have hoff : lagPoint c x q 0 ∉ puzzleBoundaryAt c Γ m :=
    hsub (show lagPoint c x q 0 ∈ Metric.ball (0 : ℂ) ε from
      by simpa only [Metric.mem_ball, dist_zero_right] using hx)
  exact (puzzleAdmissible_iff (c := c) (Γ := Γ) (x := x) (q := q) (m := m)).mpr hoff

#print axioms recurrent_cut
end PartIFixedDepth

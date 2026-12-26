import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.DenseHyperbolic
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LContradiction
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LocalEquivalence

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LContradiction
open Metric Set

namespace YeChenExp

/-- The standing-hypothesis contradiction yields density in the parameter space. -/
theorem dense_hyperbolic_conditional
    (hStanding : Specs.YeChenExp.LContradiction.no_standing_type) :
    Specs.YeChenExp.DenseHyperbolic.dense_hyperbolic_type := by
  change Dense {c : Specs.YeChenExp.Exp.Parameter | Specs.YeChenExp.Exp.Hyperbolic c}
  rw [← interior_compl_eq_empty_iff_dense, Set.eq_empty_iff_forall_notMem]
  intro c hc
  obtain ⟨μ, hμ⟩ := standing_of_interior_nonhyperbolic c hc
  exact hStanding c μ hμ

end YeChenExp

theorem _root_.«YeChenExp».«dense_hyperbolic» : _root_.«Specs».«YeChenExp».«DenseHyperbolic».«dense_hyperbolic_type» :=
  @_root_.«YeChenExp».«dense_hyperbolic_conditional» (@_root_.«YeChenExp».«no_standing»)

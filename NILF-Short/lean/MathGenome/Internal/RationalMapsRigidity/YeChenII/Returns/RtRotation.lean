import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtRotation
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.LatNearest

open Filter

namespace YeChenII

open RtIsometriesSpec RtRotationSpec RtIsometriesProof
open RtTwoSpec (fixedReturnFilter)
open private pointwise from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtIsometries

/-- The earlier rotation analysis is now a corollary of the collision proof.
    At 1 the two putative limits would give 1 + κ = 1 + 1. -/
theorem rtRotation : rtRotation_type := by
  intro A u r H κ hκ K
  let : NeBot (fixedReturnFilter u) := by
    cases u with
    | none => exact atTop_neBot
    | some v => exact v.val.neBot
  have h := (latNearest A u r H).2.2.2
  have he := tendsto_nhds_unique (pointwise K 1) (pointwise h 1)
  exact (hκ (by simpa using add_left_cancel he)).elim

/-- Retain the original conditional interface for callers. -/
theorem rtRotation_conditional (scale : rtDisplacementScale_type)
    (iso : rtPrefixIsometries_type) : rtRotation_type :=
  (fun _ _ => rtRotation) scale iso

end YeChenII

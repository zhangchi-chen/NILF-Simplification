import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MNoTriple
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.M121
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MEntrySet
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.M136

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.M121
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.NoTrapping
open Filter MeasureTheory Set

namespace YeChenExp

open Specs.YeChenExp.Base (planeArea)
open private positive_support_of_ae compact_or_support
  from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MCompactWitness
open private compact_witness_impossible
  from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.M121

private theorem no_three_on_support {c : ℂ} {μ : ℂ → ℂ}
    (hc : Specs.YeChenExp.MRegime.MRegime c μ)
    {S : Set ℂ} (hS : NullMeasurableSet S planeArea) (hpos : 0 < planeArea S)
    (hgood : ∀ᵐ x ∂planeArea.restrict S, ‖μ x‖ = 1 ∧
      MapClusterPt (0 : ℂ) atTop (fun n : ℕ => (Specs.YeChenExp.Exp.f c)^[n] x)) :
    ¬ ∃ s : ℕ → Specs.YeChenExp.MThreeData.ThreeMarkedOrbitData,
      Specs.YeChenExp.MThreeData.Admissible ⟨c, hc.1.1⟩ atTop s := by
  let param : Specs.YeChenExp.Exp.Parameter := ⟨c, hc.1.1⟩
  have hmarks : ∀ᵐ x ∂planeArea.restrict S, x ∈ Specs.YeChenExp.Julia.J c ∧
      ‖μ x‖ = 1 ∧ MapClusterPt (0 : ℂ) atTop (fun n : ℕ => (Specs.YeChenExp.Exp.f c)^[n] x) :=
    hgood.mono fun x hx => ⟨hc.1.2.1.symm ▸ mem_univ x, hx⟩
  have hfield := hc.1.2.2.2
  obtain ⟨E, C, ε, _, hE, hb, ha, hε, hp, hfirst⟩ :=
    exists_first_entry_set param μ S (not_hyperbolic_of_all_repelling hc.1.2.2.1)
      hfield hS hpos hmarks
  refine threeMarked_obstruction param μ E C hfield hE.nullMeasurableSet
    (fun x hx => (hp x hx).1) hb ha
    (fun x hx => ⟨(hp x hx).2.2.1, (hp x hx).2.1⟩)
    ⟨ε, hε, fun x hx => (hp x hx).2.2.2.2.1⟩ ⟨ε, hε, ?_⟩
  intro r hr x hx
  obtain ⟨n, _, hprior, hlow, hhigh⟩ := hfirst r hr.1 hr.2 x hx
  exact ⟨n, hhigh, hprior, hlow⟩

theorem no_three_marked_orbits_conditional
    (accumulation : Specs.YeChenExp.M121.accumulation_at_zero_type) :
    Specs.YeChenExp.MNoTriple.no_three_marked_orbits_type := by
  intro c μ hregime
  obtain ⟨S, hS, hpos, hgood⟩ :=
    positive_support_of_ae hregime.1 (accumulation c μ hregime.1).1
  exact no_three_on_support hregime hS hpos hgood

theorem _root_.«YeChenExp».«no_three_marked_orbits» : _root_.«Specs».«YeChenExp».«MNoTriple».«no_three_marked_orbits_type» := by
  intro c μ hc
  rcases compact_or_support hc.1 with ⟨⟨d⟩⟩ | ⟨S, hS, hpos, hgood⟩
  · exact (compact_witness_impossible d).elim
  · exact no_three_on_support hc hS hpos hgood

end YeChenExp

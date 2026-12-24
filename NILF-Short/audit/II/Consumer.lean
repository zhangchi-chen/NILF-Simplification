import MathGenome.RationalMapsRigidity

open MeasureTheory Set Filter
open scoped Topology
open YeChenII.RatdefsSpec (Rat representedRat)
open YeChenII.DiskSpec (S sphericalArea sphericalDist planeArea)
open YeChenII.DynSpec (juliaSet)
open YeChenII.ClLattesSpec (FlexibleLattes FlexiblePresentation)
open YeChenII.FieldSpec (juliaFieldSubspace BoundedSphereCoefficients)
open YeChenII.CoefficientSpec (sphereBeltramiPull planeSphereBeltramiPull)
open YeChenII.ClFlatSpec (flatProjection)
open YeChenII.ClHyperSpec (Hyperbolic)
open YeChenII.CyclesSpec (Cycle IsAttractingCycle TendsToCycle)
open YeChenII.DegreeDefsSpec (criticalSet)

noncomputable section
namespace IndependentAudit

theorem membership {d : ℕ} (hd : 2 ≤ d) (f : Rat d) (v : BoundedSphereCoefficients) :
    v ∈ juliaFieldSubspace hd f ↔
    (∃ M : ℝ, ∀ᵐ z ∂sphericalArea, ‖v.val z‖ ≤ M) ∧
    sphereBeltramiPull f.val v.val =ᵐ[sphericalArea] v.val ∧
    (∀ᵐ z ∂sphericalArea.restrict (juliaSet f)ᶜ, v.val z = 0) := by
  rw [YeChenII.mem_juliaFieldSubspace hd f v]
  unfold YeChenII.FieldsSpec.JuliaField YeChenII.CoefficientSpec.sphereCoefficientInvariant
  have h (a b : S → ℂ) :
      (a =ᵐ[sphericalArea.restrict univ] b) ↔ a =ᵐ[sphericalArea] b := by
    rw [Measure.restrict_univ]
  rw [h, YeChenII.DynSpec.juliaSet, compl_compl]

#print axioms membership


theorem everyDegree {d : ℕ} (hd : 2 ≤ d) : Nonempty (Rat d) :=
  ⟨representedRat (by omega : 1 ≤ d)
    ⟨YeChenII.ClDivisorSpec.powerMapPair d, YeChenII.powerMapPair_admissible hd⟩⟩

theorem rigidity {d : ℕ} (hd : 2 ≤ d) (f : Rat d) :
    (¬ FlexibleLattes f → juliaFieldSubspace hd f = ⊥) ∧
    (FlexibleLattes f → juliaSet f = univ ∧
      Module.finrank ℂ (juliaFieldSubspace hd f) = 1) ∧
    (∀ p : FlexiblePresentation f,
      ∃ e : ℂ ≃ₗ[ℂ] juliaFieldSubspace hd f,
        ∀ (c : ℂ) (v : BoundedSphereCoefficients),
          (planeSphereBeltramiPull (p.projection ∘ flatProjection p.lattice) v
            =ᵐ[planeArea] fun _ => c) ↔ (e c : BoundedSphereCoefficients) = v) := by
  obtain ⟨h0, h1, hp⟩ := YeChenII.main_rigidity hd f
  exact ⟨h0, h1, fun p => (hp p).2.2⟩

theorem lineField {d : ℕ} (hd : 2 ≤ d) (f : Rat d) :
    (∃ (A : Set S) (θ : S → ℝ), MeasurableSet A ∧ Measurable θ ∧
      A ⊆ juliaSet f ∧ 0 < sphericalArea A ∧
      let μ := A.indicator (fun z => (Circle.exp (2 * θ z) : ℂ))
      sphereBeltramiPull f.val μ =ᵐ[sphericalArea] μ) ↔ FlexibleLattes f :=
  YeChenII.hasInvariantJuliaLineField_iff_flexibleLattes hd f

local instance (d : ℕ) : TopologicalSpace (Rat d) := YeChenII.RatdefsSpec.ratTopology d

def attracted {d : ℕ} (f : Rat d) : Prop :=
  ∀ c ∈ criticalSet univ f.val,
    ∃ C : Cycle f, IsAttractingCycle C ∧ TendsToCycle c C

theorem openDense {d : ℕ} (hd : 2 ≤ d) :
    IsOpen {f : Rat d | attracted f} ∧ Dense {f : Rat d | attracted f} :=
  YeChenII.hyperbolic_open_and_dense d hd

theorem approximation {d : ℕ} (hd : 2 ≤ d) (f : Rat d) (ε : ℝ) (hε : 0 < ε) :
    ∃ g : Rat d, attracted g ∧ ∀ z : S, sphericalDist (g.val z) (f.val z) < ε := by
  let U := {g : Rat d | attracted g}
  have hc : f ∈ closure U := (openDense hd).2 f
  have : NeBot (𝓝[U] f) := mem_closure_iff_nhdsWithin_neBot.mp hc
  have ht : Tendsto (fun g : Rat d => g) (𝓝[U] f) (𝓝 f) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h := (YeChenII.rat_tendsto_iff (𝓝[U] f) (fun g : Rat d => g) f).mp ht ε hε
  have hs : ∀ᶠ g in 𝓝[U] f, g ∈ U := self_mem_nhdsWithin
  exact (hs.and h).exists

#print axioms everyDegree
#print axioms rigidity
#print axioms lineField
#print axioms openDense
#print axioms approximation
#print axioms YeChenII.main_rigidity
#print axioms YeChenII.hyperbolic_open_and_dense
end IndependentAudit




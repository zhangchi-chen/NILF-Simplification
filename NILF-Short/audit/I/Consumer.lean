import MathGenome.ExponentialMapsRigidity

/- Additional client-side tests of the public import. None of the four
   public theorem statements is assumed as a hypothesis. -/
noncomputable section
open Function MeasureTheory Set Filter D12Complex
open scoped Topology
open Specs.YeChenExp.Field (LineDirection lineDirection)
open Specs.YeChenExp.Base (T)

namespace PartIConsumer

abbrev P := {c : ℂ // c ≠ 0}
def F (c z : ℂ) := c * Complex.exp z
def A (c z : ℂ) := Complex.exp z + c
def H : Set P :=
  {c | ∃ p : ℕ, ∃ z : ℂ,
    (0 < p ∧ (F c.val)^[p] z = z) ∧ ‖deriv ((F c.val)^[p]) z‖ < 1}

-- A concrete parameter, with attracting fixed point 1/2. No density input.
theorem explicitExample :
    ∃ c : P, c.val = (1 / 2 : ℂ) / Complex.exp (1 / 2) ∧
      F c.val (1 / 2) = 1 / 2 ∧ deriv (F c.val) (1 / 2) = 1 / 2 ∧ c ∈ H := by
  let w : ℂ := 1 / 2
  have hw : w ≠ 0 := by norm_num [w]
  let c : P := ⟨w / Complex.exp w, div_ne_zero hw (Complex.exp_ne_zero _)⟩
  have hf : F c.val w = w := div_mul_cancel₀ w (Complex.exp_ne_zero _)
  have hd : deriv (F c.val) w = w :=
    ((Complex.hasDerivAt_exp w).const_mul c.val).deriv.trans hf
  have hn : ‖w‖ < 1 := by
    rw [show w = (1 : ℂ) / 2 from rfl, norm_div, norm_one, Complex.norm_ofNat]
    norm_num
  refine ⟨c, rfl, hf, hd, 1, w, ⟨Nat.one_pos, ?_⟩, ?_⟩
  · simpa only [Function.iterate_one] using hf
  · simpa only [Function.iterate_one, hd] using hn

-- Openness in the punctured plane tested on ordinary complex distances.
theorem persistence (c : P) (hc : c ∈ H) :
    ∃ r : ℝ, 0 < r ∧ ∀ d : P, dist d.val c.val < r → d ∈ H := by
  have ho : IsOpen H := YeChenExp.isOpen_dense_hyperbolic.1
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp ho c hc
  exact ⟨r, hr, fun _ hd => hsub hd⟩

-- The approximant has a positive return time. The omitted value converges
-- in distance to the *finite cycle*, without requiring convergence to z.
theorem approximation (c : ℂ) (hc : c ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ d : ℂ, d ≠ 0 ∧ dist d c < ε ∧ ∃ p : ℕ, ∃ z : ℂ,
      (0 < p ∧ (F d)^[p] z = z) ∧ ‖deriv ((F d)^[p]) z‖ < 1 ∧
      Tendsto (fun n : ℕ => Metric.infDist ((F d)^[n] 0)
        (range fun j : Fin p => (F d)^[j.val] z)) atTop (𝓝 0) := by
  have hD : Dense H := YeChenExp.isOpen_dense_hyperbolic.2
  obtain ⟨d, hdist, hd⟩ := Metric.dense_iff.mp hD ⟨c,hc⟩ ε hε
  obtain ⟨p, z, hz, hzero⟩ := (YeChenExp.hyperbolic_iff_omittedValue_attracted d).mp hd
  exact ⟨d.val, d.property, hdist, p, z, hz.1, hz.2, hzero.2⟩

-- The parameter change must preserve both the cycle and its multiplier.
theorem translate (c z : ℂ) (p : ℕ) :
    ((0 < p ∧ (F (Complex.exp c))^[p] z = z) ↔
      (0 < p ∧ (A c)^[p] (z+c) = z+c)) ∧
    deriv ((A c)^[p]) (z+c) = deriv ((F (Complex.exp c))^[p]) z := by
  have h := YeChenExp.additiveExp_cycles ⟨Complex.exp c, Complex.exp_ne_zero c⟩ c rfl p z
  exact ⟨h.1, h.2.1⟩

-- This version approximates arbitrary additive parameters, including 0.
theorem additiveApproximation (c : ℂ) (ε : ℝ) (hε : 0 < ε) :
    ∃ d : ℂ, dist d c < ε ∧ ∃ p : ℕ, ∃ z : ℂ,
      (0 < p ∧ (A d)^[p] z = z) ∧ ‖deriv ((A d)^[p]) z‖ < 1 := by
  have hD := YeChenExp.dense_additiveHyperbolic_iff.mpr YeChenExp.isOpen_dense_hyperbolic.2
  obtain ⟨d, hdist, hd⟩ := Metric.dense_iff.mp hD c ε hε
  exact ⟨d, hdist, hd⟩

def J (f : ℂ → ℂ) : Set ℂ :=
  {z | ∃ w : ℂ, ∃ r : ℝ, z ∈ Metric.ball w r ∧
    SphericalCompleteness.SphericallyNormal (Metric.ball w r)
      (range fun n : ℕ => sphereFinite ∘ f^[n])}ᶜ

-- Geometric formulation, with complete invariance only modulo null sets.
-- Unit vectors represent unoriented directions, so r may be negative.
theorem geometric (c : ℂ) (hc : c ≠ 0) (E : Set ℂ) (L : ℂ → LineDirection)
    (hj : E ⊆ J (F c)) (hm : NullMeasurableSet E volume) (ha : 0 < volume E)
    (hl : AEMeasurable L (volume.restrict E))
    (hs : ∀ᵐ z ∂volume, F c z ∈ E ↔ z ∈ E)
    (ht : ∀ᵐ z ∂volume.restrict E, F c z ∈ E ∧
      ∃ u v : T, lineDirection u = L z ∧ lineDirection v = L (F c z) ∧
        ∃ r : ℝ, r ≠ 0 ∧ (fderiv ℝ (F c) z) (u : ℂ) = r • (v : ℂ)) :
    False :=
  YeChenExp.no_invariant_geometric_line_fields c hc E L ⟨⟨hj,hm,ha,hl⟩,hs,ht⟩

-- A common least period exists and is unique. This combines the exported
-- component theorem with disjointness of the exact-period loci.
def S : Set ℂ := Specs.YeChenExp.JuliaStability.additiveStabilityLocus
def exactAttractor (p : ℕ) (c : ℂ) : Prop :=
  ∃ z : ℂ, (A c)^[p] z = z ∧
    (∀ j : ℕ, 0 < j → j < p → (A c)^[j] z ≠ z) ∧ ‖deriv ((A c)^[p]) z‖ < 1

theorem uniqueComponentPeriod (c : ℂ) (hc : c ∈ S) :
    ∃! p : ℕ, 0 < p ∧ ∀ d ∈ connectedComponentIn S c, exactAttractor p d := by
  obtain ⟨p, hp, h⟩ := YeChenExp.stability_components_hyperbolic c hc
  refine ⟨p, ⟨hp, h⟩, ?_⟩
  intro q hq
  have hc' : c ∈ connectedComponentIn S c := mem_connectedComponentIn hc
  obtain ⟨z, hzp, hzl, hza⟩ := h c hc'
  obtain ⟨w, hwq, hwl, hwa⟩ := hq.2 c hc'
  have hcp : c ∈ YeChenExp.additivePeriodLocus p := ⟨z, ⟨⟨hp,hzp⟩,hza⟩,hzl⟩
  have hcq : c ∈ YeChenExp.additivePeriodLocus q := ⟨w, ⟨⟨hq.1,hwq⟩,hwa⟩,hwl⟩
  by_contra hne
  have hd : Disjoint (YeChenExp.additivePeriodLocus q) (YeChenExp.additivePeriodLocus p) :=
    YeChenExp.pairwiseDisjoint_additivePeriodLocus (mem_univ q) (mem_univ p) hne
  exact Set.disjoint_left.mp hd hcq hcp

#print axioms explicitExample
#print axioms persistence
#print axioms approximation
#print axioms translate
#print axioms additiveApproximation
#print axioms geometric
#print axioms uniqueComponentPeriod
end PartIConsumer


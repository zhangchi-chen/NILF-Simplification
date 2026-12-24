import MathGenome.ExponentialMapsRigidity

open MeasureTheory Function Set D12Complex
noncomputable section
namespace IndependentEM

def F (c : ℂ) (z : ℂ) := c * Complex.exp z
def A (c : ℂ) (z : ℂ) := Complex.exp z + c
def J (f : ℂ → ℂ) : Set ℂ :=
  {z | ∃ w : ℂ, ∃ r : ℝ, z ∈ Metric.ball w r ∧
    SphericalCompleteness.SphericallyNormal (Metric.ball w r)
      (range fun n : ℕ => sphereFinite ∘ f^[n])}ᶜ

theorem noField (c : ℂ) (hc : c ≠ 0) (μ : ℂ → ℂ)
    (E : Set ℂ) (hE : E ⊆ J (F c)) (me : NullMeasurableSet E volume)
    (pos : 0 < volume E) (hm : AEMeasurable μ volume)
    (hn : ∀ᵐ z ∂volume, ‖μ z‖ = E.indicator (fun _ => (1 : ℝ)) z)
    (hi : ∀ᵐ z ∂volume, μ (F c z) * (starRingEnd ℂ (deriv (F c) z) / deriv (F c) z) = μ z) :
    False :=
  YeChenExp.no_invariant_line_fields c hc μ ⟨⟨hm,E,hE,me,pos,hn⟩,hi⟩

def H : Set {c : ℂ // c ≠ 0} :=
  {c | ∃ p : ℕ, ∃ z : ℂ, (0 < p ∧ (F c.val)^[p] z = z) ∧ ‖deriv ((F c.val)^[p]) z‖ < 1}

theorem density : IsOpen H ∧ Dense H := YeChenExp.isOpen_dense_hyperbolic

def R : Set ℂ :=
  {c | ∃ U : Set ℂ, IsOpen U ∧ c ∈ U ∧
    ∃ h : (d : U) → J (A c) ≃ₜ J (A d.val),
      Continuous (fun q : U × J (A c) => (h q.1 q.2 : ℂ)) ∧
      ∀ (d : U) (z : J (A c)), ∃ w : J (A c),
        (w : ℂ) = A c z ∧ (h d w : ℂ) = A d.val (h d z)}

theorem uniformPeriod :
    ∀ c₀ ∈ R, ∃ p : ℕ, 0 < p ∧ ∀ c ∈ connectedComponentIn R c₀, ∃ z : ℂ,
      (A c)^[p] z = z ∧ (∀ j : ℕ, 0 < j → j < p → (A c)^[j] z ≠ z) ∧
      ‖deriv ((A c)^[p]) z‖ < 1 :=
  YeChenExp.stability_components_hyperbolic

#print axioms noField
#print axioms density
#print axioms uniformPeriod
end IndependentEM


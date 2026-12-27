import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.M164
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.M164TailDerivative
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MRadialDecay
import Batteries.Tactic.OpenPrivate
open Filter Set
open scoped Topology

namespace YeChenExp

open private first_cutoff_blocks_late_derivatives from
  MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.M164TailDerivative
open private disks_and_late_of_radial_decay from
  MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MFiniteDisks

/-- At one point the first cutoff forces every later cutoff away from one. -/
theorem source_no_forbidden_cap : Specs.YeChenExp.M164.source_no_forbidden_cap_type := by
  intro c μ Γ U r m H G₀ hCap
  obtain ⟨ξ₀, hξ₀, s, hs, hs₁, hG₀, hUnivalent, hDisjoint⟩ := hCap.2.2
  obtain ⟨I, ρ₀, hI, hSector, ξ, hξ, hBound, _, _, _, _, hDecayAt, hq⟩ :=
    source_cap_radial_decay c μ Γ U r m H G₀ hCap ξ₀ hξ₀ s hs hs₁ hUnivalent hDisjoint
  obtain ⟨hdisks, hlate⟩ := disks_and_late_of_radial_decay source_cap_radial_decay
  obtain ⟨δ, _, ρ₁, hρ₁, hEffective, hLag, hblock⟩ :=
    first_cutoff_blocks_late_derivatives cutoff_bound hdisks
      c μ Γ U r m H G₀ hCap ξ₀ hξ₀ s hs hs₁ hG₀ hUnivalent hDisjoint
      I ρ₀ hI hSector ξ hξ hBound hq
  let a := Specs.YeChenExp.MRescale.cutoffTime c r (δ : ℝ)
  obtain ⟨_, _, _, _, _, _, _, hLimit, _⟩ := hDecayAt a hEffective hLag
  have hNear : ∀ᶠ ρ : ℝ in 𝓝[<] 1, ρ ∈ Ico ρ₁ 1 := Ico_mem_nhdsLT hρ₁.2
  obtain ⟨ρ, hρ, hsmall⟩ :=
    (hNear.and (hLimit.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2))).exists
  have hz := (hSector.2.2.2 ξ hξ ρ ⟨hρ₁.1.trans hρ.1, hρ.2⟩).1
  have ht := (hlate c μ Γ U r m H G₀ hCap).2.tendsto_at hz
  have hbad : (1 : ℝ) ≤ 3 / 4 := le_of_tendsto ht (hblock ρ hρ hsmall)
  norm_num at hbad

end YeChenExp

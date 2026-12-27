import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.M164TailDerivative
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MCutoffBound
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MFiniteDisks
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MLateDerivatives
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.M164FiniteDerivative
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MImages
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MRescale
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MCutoffBound
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MFiniteDisks
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MLateDerivatives
open Filter Set
open scoped ENNReal Topology

namespace YeChenExp

open Specs.YeChenExp.M164TailDerivative (source_cap_tail_derivative_type)
open Specs.YeChenExp.MCutoffBound (cutoff_bound_type)
open Specs.YeChenExp.MFiniteDisks (source_cap_finite_disks_type)
open Specs.YeChenExp.MLateDerivatives (source_cap_late_derivatives_type)

open private cutoff_before_source cutoffTime_antitone_threshold from
  MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MLateDerivatives
open Specs.YeChenExp
open Base MCap MCapEnergy MImages MRadiusChoice MRescale in
private theorem first_cutoff_blocks_late_derivatives
    (hcutoff : cutoff_bound_type)
    (hdisks : source_cap_finite_disks_type) :
  ∀ c μ Γ U r m H G₀, HasForbiddenCap c μ Γ U r m H G₀ →
    ∀ ξ₀ ∈ T, ∀ s : ℝ, 0 < s → s < 1 →
      let E := unitDisk ∩ disk ξ₀ s
      UnivalentOn E G₀ →
      (∀ i G, IsNonconstantEffectiveSourceImageLimit c U r H i G → UnivalentOn E G) →
      (∀ i j G J, IsNonconstantEffectiveSourceImageLimit c U r H i G →
        IsNonconstantEffectiveSourceImageLimit c U r H j J →
        ¬ (i =ᶠ[Limits.freeFilter U] j) → Disjoint (G '' E) (J '' E)) →
      ∀ I ρ₀, I ⊆ T ∩ disk ξ₀ s → IsRadialSector E I ρ₀ →
        ∀ ξ ∈ I, HasCommonRadialBound c U r H ρ₀ ξ →
          H.q ∉ Scales.effectiveTimes c U r →
          ∃ δ : ℚ, 0 < δ ∧ ∃ ρ₁ ∈ Ico ρ₀ 1,
            let a := cutoffTime c r (δ : ℝ)
            a ∈ Scales.effectiveTimes c U r ∧
            (∀ᶠ n in Limits.freeFilter U, 1 ≤ a n ∧ a n ≤ H.q n) ∧
            ∀ ρ ∈ Ico ρ₁ 1,
              let z := (ρ : ℂ) * ξ
              sourceHyperbolicDerivLimit c U H a z < 1 / 2 →
              ∀ᶠ b : ℚ in 𝓝[>] 0,
                sourceHyperbolicDerivLimit c U H (cutoffTime c r (b : ℝ)) z ≤ 3 / 4 := by
  intro c μ Γ U r m H G₀ hcap ξ₀ hξ₀ s hs hs' E hG₀ huni hdis I ρ₀ hI hsec ξ hξ hmod hq
  have hhist := hcap.1
  have hΓ := hhist.2.1
  have hscale := hhist.2.2.1
  have hrec := hhist.1.2
  obtain ⟨κ, hκ, hdisks⟩ := hdisks
  obtain ⟨ρ₁, hρ₁, cStar, hcStar, d, hd, _, hfinite⟩ :=
    hdisks c μ Γ U r m H G₀ hcap ξ₀ hξ₀ s hs hs' hG₀ huni hdis
      ξ (hI hξ) ρ₀ hsec.2.1 hsec.2.2.1 hmod hq
  obtain ⟨A, C, hA, hC, hbound⟩ := hcutoff c μ Γ hhist.1 hΓ
  obtain ⟨θ, hθ, hsmall⟩ := source_derivative_ge_half_of_finite_disks (κ d) (hκ d hd)

  -- Choose the first cutoff from the uniform radius bound, before fixing a point.
  have hthreshold : 0 < θ * cStar / (A * C) := by positivity
  obtain ⟨δ, hδreal, hδsmall⟩ := exists_rat_btwn hthreshold
  have hδ : (0 : ℚ) < δ := by exact_mod_cast hδreal
  let a := Specs.YeChenExp.MRescale.cutoffTime c r (δ : ℝ)
  let L := Specs.YeChenExp.Limits.freeFilter U
  let : NeBot L := U.1.neBot
  have ha :
      ∀ᶠ n in L, 1 ≤ a n ∧
        Specs.YeChenExp.CPuzzleDef.centralRadius c Γ (m + a n) / (cStar * r n) ≤ θ := by
    filter_upwards [hbound U r hscale (δ : ℝ) hδreal] with n hn
    obtain ⟨h1, hR, hb⟩ := hn
    refine ⟨h1, (div_le_iff₀ (mul_pos hcStar (hscale.1 n))).2 ?_⟩
    calc
      _ ≤ A * (Specs.YeChenExp.Exp.b c (a n)).toReal := hR m
      _ ≤ A * (C * (δ : ℝ) * r n) := mul_le_mul_of_nonneg_left hb hA.le
      _ = ((δ : ℝ) * (A * C)) * r n := by ring
      _ ≤ (θ * cStar) * r n :=
        mul_le_mul_of_nonneg_right ((lt_div_iff₀ (mul_pos hA hC)).mp hδsmall).le
          (hscale.1 n).le
      _ = _ := by ring
  have heff (b : ℝ) (hb : 0 < b) :
      Specs.YeChenExp.MRescale.cutoffTime c r b ∈
        Specs.YeChenExp.Scales.effectiveTimes c U r :=
    ⟨b, hb, Eventually.of_forall fun n =>
      (cutoffTime_isGreatest c r b n hrec (hscale.1 n) hb).1⟩
  have haq : ∀ᶠ n in L, 1 ≤ a n ∧ a n ≤ H.q n := by
    filter_upwards [ha, cutoff_before_source hrec hscale hq hδreal] with n hn hlt
      using ⟨hn.1, hlt.le⟩

  refine ⟨δ, hδ, ρ₁, hρ₁, heff (δ : ℝ) hδreal, haq, ?_⟩
  intro ρ hρ z hsmallAt
  have hz : z ∈ Specs.YeChenExp.Base.unitDisk :=
    (hsec.2.2.2 ξ hξ ρ ⟨hρ₁.1.trans hρ.1, hρ.2⟩).1
  filter_upwards [Ioo_mem_nhdsGT hδ] with δ' hδ'mem
  apply le_of_not_gt
  intro hδ'close
  apply hsmallAt.not_ge
  have hδ'pos : (0 : ℝ) < (δ' : ℝ) := by exact_mod_cast hδ'mem.1
  have hδ'le : (δ' : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hδ'mem.2.le
  let l := Specs.YeChenExp.MRescale.cutoffTime c r (δ' : ℝ)
  have hal (n : ℕ) : a n ≤ l n :=
    cutoffTime_antitone_threshold (r := r) (n := n) hrec (hscale.1 n) hδ'pos hδ'le
  have hlq := cutoff_before_source hrec hscale hq hδ'pos
  have hlpos : ∀ᶠ n in L, 1 ≤ l n ∧ l n ≤ H.q n := by
    filter_upwards [ha, hlq] with n h₁ h₂ using ⟨h₁.1.trans (hal n), h₂.le⟩
  have hlt := (tendsto_sourceHyperbolicDeriv c μ Γ U r m H hhist l hlpos z hz).eventually
    (eventually_gt_nhds hδ'close)
  apply ge_of_tendsto (tendsto_sourceHyperbolicDeriv c μ Γ U r m H hhist a haq z hz)
  obtain ⟨_, _, hdisksAtPoint⟩ := hfinite ρ hρ
  filter_upwards [hhist.2.2.2.1, ha, hlq, hlt, hdisksAtPoint l (heff (δ' : ℝ) hδ'pos)]
    with n hn ha' hlq' hlt' hdisk
  obtain ⟨hmod', hdis', hball⟩ := hdisk
  exact hsmall c Γ r H n m (a n) (l n) cStar z
    (Specs.YeChenExp.Geometry.hyperbolicBall Specs.YeChenExp.Base.unitDisk z (ENNReal.ofReal d))
    hΓ hrec hn.2.1 hn.2.2 hz (hscale.1 n) hcStar ha'.1 (hal n) hlq'.le
    ha'.2 hmod' hdis' hball hlt'

/-- The first cutoff works along the entire shortened tail of the supplied ray. -/
theorem source_cap_tail_derivative_conditional
    (hcutoff : cutoff_bound_type)
    (hdisks : source_cap_finite_disks_type)
    (hlate : source_cap_late_derivatives_type) :
    source_cap_tail_derivative_type := by
  intro c μ Γ U r m H G₀ hcap ξ₀ hξ₀ s hs hs' E hG₀ huni hdis I ρ₀ hI hsec ξ hξ hmod hq
  obtain ⟨δ, hδ, ρ₁, hρ₁, heff, ha, hblock⟩ :=
    first_cutoff_blocks_late_derivatives hcutoff hdisks c μ Γ U r m H G₀ hcap
      ξ₀ hξ₀ s hs hs' hG₀ huni hdis I ρ₀ hI hsec ξ hξ hmod hq
  refine ⟨δ, hδ, ρ₁, hρ₁, heff, ha, ?_⟩
  intro ρ hρ
  apply le_of_not_gt
  intro hsmall
  have hz := (hsec.2.2.2 ξ hξ ρ ⟨hρ₁.1.trans hρ.1, hρ.2⟩).1
  have ht := (hlate c μ Γ U r m H G₀ hcap).2.tendsto_at hz
  have hbad : (1 : ℝ) ≤ 3 / 4 := le_of_tendsto ht (hblock ρ hρ hsmall)
  norm_num at hbad

end YeChenExp

theorem _root_.«YeChenExp».«source_cap_tail_derivative» : _root_.«Specs».«YeChenExp».«M164TailDerivative».«source_cap_tail_derivative_type» :=
  @_root_.«YeChenExp».«source_cap_tail_derivative_conditional» (@_root_.«YeChenExp».«cutoff_bound») (@_root_.«YeChenExp».«source_cap_finite_disks») (@_root_.«YeChenExp».«source_cap_late_derivatives»)

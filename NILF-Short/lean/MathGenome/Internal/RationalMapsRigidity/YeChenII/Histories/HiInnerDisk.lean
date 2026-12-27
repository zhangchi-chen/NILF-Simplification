import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiInnerDisk
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiRadialMean
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch06.DiskAutomorphisms
import Mathlib.Analysis.Complex.MeanValue
import Batteries.Tactic.OpenPrivate

noncomputable section

namespace YeChenII

open Set Filter MeasureTheory
open scoped Topology
open DiskSpec (unitDisk)
open D12Complex (DiskPhi DiskPhiInv)
open private norm_difference_identity from
  MathGenome.Internal.ComplexAnalysis.D12Complex.Ch06.DiskAutomorphisms

abbrev HasInnerBoundaryValues := HiInnerDiskSpec.HasInnerBoundaryValues

private lemma norm_lt_one_of_mem {z : ℂ} (hz : z ∈ unitDisk) : ‖z‖ < 1 :=
  mem_ball_zero_iff.mp hz

private lemma eventually_positive_lt_one :
    ∀ᶠ r : ℝ in 𝓝[<] 1, 0 < r ∧ r < 1 := by
  have h : ∀ᶠ r : ℝ in 𝓝[<] 1, 0 < r :=
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))
  exact h.and eventually_mem_nhdsWithin

private lemma circleMap_mem_disk {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (θ : ℝ) :
    circleMap 0 r θ ∈ unitDisk := by
  apply mem_ball_zero_iff.mpr
  rwa [norm_circleMap_zero, abs_of_nonneg hr]

private lemma radial_tendsto_stolz (θ : ℝ) :
    Tendsto (fun r : ℝ => circleMap 0 r θ) (𝓝[<] 1)
      (𝓝[{z ∈ unitDisk | dist z (circleMap 0 1 θ) ≤ 2 * (1 - ‖z‖)}]
        (circleMap 0 1 θ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · exact ((show Continuous (fun r : ℝ => circleMap 0 r θ) by
              unfold circleMap
              fun_prop).tendsto 1).mono_left nhdsWithin_le_nhds
  · filter_upwards [eventually_positive_lt_one] with r hr
    refine ⟨circleMap_mem_disk hr.1.le hr.2 θ, ?_⟩
    have hdist : dist (circleMap 0 r θ) (circleMap 0 1 θ) = 1 - r := by
      rw [dist_comm, dist_eq_norm]
      simp only [circleMap_zero, ← sub_mul, ← Complex.ofReal_sub, norm_mul,
        Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_nonneg (by linarith : 0 ≤ 1 - r)]
      simp
    rw [hdist, norm_circleMap_zero, abs_of_pos hr.1]
    linarith

private lemma diskPhi_boundary {a w : ℂ} (ha : a ∈ unitDisk) (hw : ‖w‖ = 1) :
    ContinuousAt (DiskPhi a) w ∧ ‖DiskPhi a w‖ = 1 := by
  have he := norm_difference_identity a w
  rw [hw] at he
  have hn : ‖w - a‖ = ‖1 - star a * w‖ := by
    nlinarith [norm_nonneg (w - a), norm_nonneg (1 - star a * w)]
  have hne : ‖1 - star a * w‖ ≠ 0 := by
    rw [← hn, norm_ne_zero_iff, sub_ne_zero]
    exact fun h => (norm_lt_one_of_mem ha).ne (h ▸ hw)
  refine ⟨?_, ?_⟩
  · unfold DiskPhi
    exact ContinuousAt.div (by fun_prop) (by fun_prop) (norm_ne_zero_iff.mp hne)
  · rw [DiskPhi, norm_div, hn, div_self hne]

private def RadialNorm (f : ℂ → ℂ) : Prop :=
  ∀ᵐ θ ∂(volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))),
    Tendsto (fun t => ‖f (circleMap 0 t θ)‖) (𝓝[<] (1 : ℝ)) (𝓝 1)

private lemma radial_boundary_values {f : ℂ → ℂ} (hf : HasInnerBoundaryValues f)
    (a : ℂ) (ha : a ∈ unitDisk) : RadialNorm (DiskPhi a ∘ f) := by
  filter_upwards [hf] with θ hθ
  obtain ⟨w, hw, hlim⟩ := hθ
  obtain ⟨hc, hn⟩ := diskPhi_boundary ha hw
  have h := (hc.tendsto.comp (hlim 2 (by norm_num))).comp (radial_tendsto_stolz θ)
  simpa only [hn, Function.comp_apply] using h.norm

private lemma diskPhi_comp_holomorphic {a : ℂ} {f : ℂ → ℂ}
    (ha : a ∈ unitDisk) (hf : DiskSpec.HolomorphicOn unitDisk f)
    (hm : MapsTo f unitDisk unitDisk) :
    DiskSpec.HolomorphicOn unitDisk (DiskPhi a ∘ f) := by
  have hp := D12Complex.DiskAutomorphisms.phi_biholomorphicPair a ha
  exact ⟨hf.1, fun z hz => (hp.1.2 _ (hm hz)).comp z (hf.2 z hz)⟩

/-- Dominated convergence for a continuous scalar function of the modulus,
bounded on the range inside the disk. -/
private lemma inner_circleAverage {f : ℂ → ℂ} {u : ℝ → ℝ} {B : ℝ}
    (hf : DiskSpec.HolomorphicOn unitDisk f) (hb : RadialNorm f)
    (hu : Continuous u)
    (hbound : ∀ z ∈ unitDisk, ‖u ‖f z‖‖ ≤ B) :
    Tendsto (fun r => Real.circleAverage (fun z => u ‖f z‖) 0 r)
      (𝓝[<] (1 : ℝ)) (𝓝 (u 1)) := by
  let T : ℝ := 2 * Real.pi
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hne : T ≠ 0 := by dsimp [T]; positivity
  have hdct : Tendsto (fun r : ℝ => ∫ θ in Ioc (0 : ℝ) T, u ‖f (circleMap 0 r θ)‖)
      (𝓝[<] 1) (𝓝 (∫ _ in Ioc (0 : ℝ) T, u 1)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => B)
    · filter_upwards [eventually_positive_lt_one] with r hr
      have hc : Continuous (fun θ => f (circleMap 0 r θ)) := by
        apply continuous_iff_continuousAt.mpr
        intro θ
        exact (hf.2 _ (circleMap_mem_disk hr.1.le hr.2 θ)).continuousAt.comp
          ((continuous_circleMap 0 r).continuousAt)
      exact (hu.comp hc.norm).aestronglyMeasurable
    · filter_upwards [eventually_positive_lt_one] with r hr
      exact Eventually.of_forall fun θ => hbound _ (circleMap_mem_disk hr.1.le hr.2 θ)
    · exact integrable_const B
    · filter_upwards [hb] with θ hθ
      exact (hu.tendsto 1).comp hθ
  have hv : (∫ _ in Ioc (0 : ℝ) T, u 1) = T * u 1 := by
    rw [setIntegral_const, Real.volume_real_Ioc_of_le hT, sub_zero, smul_eq_mul]
  rw [hv] at hdct
  have h := hdct.const_mul T⁻¹
  rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul] at h
  simpa only [T, Real.circleAverage, smul_eq_mul, intervalIntegral.integral_of_le hT] using h

open private unit_domain from
  MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiRadialMean

private theorem radial_disk_range (f : ℂ → ℂ) (hf : DiskSpec.HolomorphicOn unitDisk f)
    (hm : MapsTo f unitDisk unitDisk) (hb : ∀ a ∈ unitDisk, RadialNorm (DiskPhi a ∘ f)) :
    unitDisk ⊆ closure (f '' unitDisk) ∧
      (InjOn f unitDisk → D12Complex.IsBiholomorphism unitDisk unitDisk f) := by
  have hit (a : ℂ) (ha : a ∈ unitDisk)
      (hh : InjOn f unitDisk ∨ a ∉ closure (f '' unitDisk)) : a ∈ f '' unitDisk := by
    by_contra hmiss
    let g := DiskPhi a ∘ f
    have hp := D12Complex.DiskAutomorphisms.phi_biholomorphicPair a ha
    have hg := diskPhi_comp_holomorphic ha hf hm
    have hgb : RadialNorm g := hb a ha
    have hgm : MapsTo g unitDisk unitDisk := hp.2.2.1.comp hm
    have h0 : (0 : ℂ) ∈ unitDisk := Metric.mem_ball_self zero_lt_one
    have hzero (z : ℂ) (hz : z ∈ unitDisk) : g z ≠ 0 := by
      intro he
      have hi : DiskPhiInv a (g z) = f z := hp.2.2.2.2.1 (hm hz)
      rw [he] at hi
      exact hmiss ⟨z, hz, by simpa [DiskPhiInv] using hi.symm⟩
    rcases hh with hi | hclosed
    · have hgi : InjOn g unitDisk := hp.2.2.2.2.1.injOn.comp hi hm
      obtain ⟨w, hw, hmean⟩ := univalentRadialMean g ⟨hg, hgi⟩
      have hmiss0 : (0 : ℂ) ∉ g '' unitDisk := by
        rintro ⟨z, hz, e⟩
        exact hzero z hz e
      obtain ⟨_, _, he⟩ := hmean 0 hmiss0
      have heq : (fun θ => Real.log ‖w θ - 0‖) =ᵐ[volume.restrict (Ioc 0 (2 * Real.pi))]
          (fun _ => (0 : ℝ)) := by
        filter_upwards [ae_restrict_of_ae (s := Ioc (0 : ℝ) (2 * Real.pi)) hw, hgb]
          with θ ht hu
        have hwθ : Tendsto (fun t => ‖g (circleMap 0 t θ)‖)
            (𝓝[<] (1 : ℝ)) (𝓝 ‖w θ‖) := by
          simpa [HiRadialWeightSpec.radialPoint, circleMap, mul_comm] using ht.2.norm
        have hnorm : ‖w θ‖ = 1 := tendsto_nhds_unique hwθ hu
        simp only [sub_zero, hnorm, Real.log_one]
      rw [integral_congr_ae heq, integral_zero, mul_zero, sub_zero] at he
      exact (Real.log_neg (norm_pos_iff.mpr (hzero 0 h0))
        (norm_lt_one_of_mem (hgm h0))).ne he.symm
    have hmiss' : DiskPhiInv a 0 ∈ (closure (f '' unitDisk))ᶜ := by
      simpa [DiskPhiInv] using hclosed
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
      ((hp.2.1.2 _ h0).continuousAt.preimage_mem_nhds
        (isClosed_closure.isOpen_compl.mem_nhds hmiss'))
    have hlow (z : ℂ) (hz : z ∈ unitDisk) : ε ≤ ‖g z‖ := by
      refine le_of_not_gt fun h => ?_
      have hn : DiskPhiInv a (g z) ∉ closure (f '' unitDisk) :=
        hball (mem_ball_zero_iff.mpr h)
      exact hn (subset_closure ⟨z, hz, (hp.2.2.2.2.1 (hm hz)).symm⟩)
    let k := fun z => (g z)⁻¹
    have hk : DiskSpec.HolomorphicOn unitDisk k :=
      ⟨hg.1, fun z hz => (hg.2 z hz).inv (hzero z hz)⟩
    have hkb : RadialNorm k := by
      filter_upwards [hgb] with θ ht
      simpa only [k, norm_inv, inv_one] using ht.inv₀ one_ne_zero
    have havg := inner_circleAverage hk hkb (u := id) (B := ε⁻¹) continuous_id (by
      intro z hz
      change ‖‖(g z)⁻¹‖‖ ≤ ε⁻¹
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), norm_inv]
      exact inv_anti₀ hε (hlow z hz))
    have hle : ‖k 0‖ ≤ 1 := by
      apply ge_of_tendsto havg
      filter_upwards [eventually_positive_lt_one] with r hr
      have hs : Metric.closedBall (0 : ℂ) |r| ⊆ unitDisk :=
        fun _ hz => mem_ball_zero_iff.mpr
          ((mem_closedBall_zero_iff.mp hz).trans_lt (by simpa only [abs_of_pos hr.1] using hr.2))
      have he : Real.circleAverage k 0 r = k 0 := by
        apply circleAverage_of_differentiable_on_off_countable Set.countable_empty
        · exact fun z hz => (hk.2 _ (hs hz)).continuousAt.continuousWithinAt
        · exact fun z hz => hk.2 z (hs (Metric.ball_subset_closedBall hz.1))
      have hn := Real.norm_circleAverage_le_circleAverage_norm (f := k) (c := 0) (R := r)
      rw [he] at hn
      exact hn
    rw [show k 0 = (g 0)⁻¹ from rfl, norm_inv] at hle
    exact (not_lt_of_ge hle) ((one_lt_inv₀ (norm_pos_iff.mpr (hzero 0 h0))).mpr
      (norm_lt_one_of_mem (hgm h0)))
  refine ⟨?_, fun hi => ?_⟩
  · intro a ha
    by_contra hn
    exact hn (subset_closure (hit a ha (Or.inr hn)))
  · have him : f '' unitDisk = unitDisk := Subset.antisymm (image_subset_iff.mpr hm)
      (fun a ha => hit a ha (Or.inl hi))
    obtain ⟨g, hp, _⟩ :=
      D12Complex.UnivalentHolomorphicInverse.injective_holomorphic_inverse unitDisk f
        unit_domain hf hi
    rw [him] at hp
    exact ⟨g, hp⟩

theorem innerDisk_dense : HiInnerDiskSpec.innerDisk_dense_type :=
  fun f hf hm hb => (radial_disk_range f hf hm (radial_boundary_values hb)).1

theorem innerDisk_automorphism : HiInnerDiskSpec.innerDisk_automorphism_type :=
  fun f hf hm hb => (radial_disk_range f hf.1 hm (radial_boundary_values hb)).2 hf.2

end YeChenII

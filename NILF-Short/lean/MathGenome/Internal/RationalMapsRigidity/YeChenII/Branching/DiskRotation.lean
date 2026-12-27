import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Branching.DiskRotation
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiInnerDisk
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Batteries.Tactic.OpenPrivate

open Filter Metric Set MeasureTheory
open scoped Topology ENNReal

namespace YeChenII

open private radial_disk_range RadialNorm diskPhi_boundary circleMap_mem_disk from
  MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiInnerDisk

private lemma trace_norm_of_log_mean {r : ℕ → ℝ} {X : ℕ → ℝ → ℂ} {M : ℝ}
    (hr : ∀ n, r n ∈ Ioo (0 : ℝ) 1) (ht : Tendsto r atTop (𝓝 1))
    (hc : ∀ n, Continuous (X n)) (hx : ∀ n θ, ‖X n θ‖ ≤ r n)
    (hb : ∀ n, (∫ θ in Ioc 0 (2 * Real.pi),
      Real.log ((1 - ‖X n θ‖ ^ 2) / (1 - r n ^ 2))) ≤ 2 * Real.pi * M) :
    ∀ᵐ θ ∂volume.restrict (Ioc 0 (2 * Real.pi)), ∀ w : ℂ,
      Tendsto (fun n => X n θ) atTop (𝓝 w) → ‖w‖ = 1 := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 (2 * Real.pi))
  let A := fun n θ => Real.log ((1 - ‖X n θ‖ ^ 2) / (1 - r n ^ 2))
  let G := fun n θ => ENNReal.ofReal (A n θ)
  have hd (n : ℕ) : 0 < 1 - r n ^ 2 := by nlinarith [(hr n).1, (hr n).2]
  have hone (n : ℕ) (θ : ℝ) : 1 ≤ (1 - ‖X n θ‖ ^ 2) / (1 - r n ^ 2) := by
    rw [le_div_iff₀ (hd n), one_mul]
    nlinarith [norm_nonneg (X n θ), hx n θ]
  have hi (n : ℕ) : Integrable (A n) μ := by
    have h : Continuous (A n) := by
      apply ((continuous_const.sub ((hc n).norm.pow 2)).div_const _).log
      exact fun θ => (zero_lt_one.trans_le (hone n θ)).ne'
    exact h.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hg (n : ℕ) : AEMeasurable (G n) μ := (hi n).aemeasurable.ennreal_ofReal
  have hB : ∀ᶠ n in atTop, (∫⁻ θ, G n θ ∂μ) ≤ ENNReal.ofReal (2 * Real.pi * M) := by
    refine Eventually.of_forall fun n => ?_
    have hp : 0 ≤ᵐ[μ] A n := Eventually.of_forall fun θ => Real.log_nonneg (hone n θ)
    exact (ofReal_integral_eq_lintegral_ofReal (hi n) hp).symm.trans_le
      (ENNReal.ofReal_le_ofReal (hb n))
  have hfin : (∫⁻ θ, liminf (fun n => G n θ) atTop ∂μ) ≠ ⊤ :=
    ne_of_lt (((lintegral_liminf_le' hg).trans
      (liminf_le_of_frequently_le' hB.frequently)).trans_lt ENNReal.ofReal_lt_top)
  filter_upwards [ae_lt_top' (AEMeasurable.liminf hg) hfin] with θ hθ
  intro w hw
  refine le_antisymm (le_of_tendsto_of_tendsto hw.norm ht
    (Eventually.of_forall fun n => hx n θ)) (le_of_not_gt fun hw' => ?_)
  have hwpos : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  have ha : Tendsto (fun n => A n θ) atTop atTop := by
    refine tendsto_atTop.mpr fun b => ?_
    have hdlim := (tendsto_const_nhds (x := (1 : ℝ))).sub (ht.pow 2)
    have hnlim := (tendsto_const_nhds (x := (1 : ℝ))).sub (hw.norm.pow 2)
    filter_upwards [(hdlim.const_mul (Real.exp b)).eventually_lt hnlim
      (by simpa using hwpos)] with n hn
    exact (Real.le_log_iff_exp_le (zero_lt_one.trans_le (hone n θ))).mpr
      ((le_div_iff₀ (hd n)).mpr hn.le)
  exact hθ.ne (ENNReal.tendsto_ofReal_atTop.comp ha).liminf_eq

theorem diskRotation : DiskRotationSpec.diskRotation_type := by
  intro ι l hl L L₀ M hL hm h0 hB hc hu
  have hzlim (z : ℂ) (hz : z ∈ DiskSpec.unitDisk) :
      Tendsto (fun n => L n z) l (𝓝 (L₀ z)) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    exact (hc.2 {z} isCompact_singleton (singleton_subset_iff.mpr hz) ε hε).mono
      fun n hn => hn z (mem_singleton z)
  have hfn (z : ℂ) (hz : z ∈ DiskSpec.unitDisk) : ‖L₀ z‖ ≤ ‖z‖ :=
    le_of_tendsto (hzlim z hz).norm <| Eventually.of_forall
      (fun n => D12Complex.Schwarz.norm_le_norm _ (hL n) (hm n) (h0 n) z hz)
  have hm₀ : MapsTo L₀ DiskSpec.unitDisk DiskSpec.unitDisk :=
    fun z hz => mem_ball_zero_iff.mpr ((hfn z hz).trans_lt (mem_ball_zero_iff.mp hz))
  have hzero : L₀ 0 = 0 := by
    have h := hfn 0 (mem_ball_self (by norm_num : (0 : ℝ) < 1))
    exact norm_le_zero_iff.mp (by simpa using h)
  obtain ⟨r, _, hr, ht⟩ := exists_seq_strictMono_tendsto' (zero_lt_one : (0 : ℝ) < 1)
  have hr' : Tendsto r atTop (𝓝[<] 1) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht, Eventually.of_forall fun n => (hr n).2⟩
  have pick (n : ℕ) : ∃ i, ∀ z ∈ sphere (0 : ℂ) (r n),
      dist (L i z) (L₀ z) < 1 - r n :=
    (hc.2 _ (isCompact_sphere _ _) (fun z hz =>
      mem_ball_zero_iff.mpr ((mem_sphere_zero_iff_norm.mp hz).trans_lt (hr n).2))
      _ (sub_pos.mpr (hr n).2)).exists
  choose i hi using pick
  let X := fun n θ => L (i n) (circleMap 0 (r n) θ)
  have hX (n : ℕ) : Continuous (X n) := by
    apply continuous_iff_continuousAt.mpr
    intro θ
    exact ((hL (i n)).2 _ (circleMap_mem_disk (hr n).1.le (hr n).2 θ)).continuousAt.comp
      (continuous_circleMap 0 (r n)).continuousAt
  have hx (n : ℕ) (θ : ℝ) : ‖X n θ‖ ≤ r n := by
    have hz := circleMap_mem_disk (hr n).1.le (hr n).2 θ
    exact (D12Complex.Schwarz.norm_le_norm _ (hL (i n)) (hm _) (h0 _) _ hz).trans_eq
      (mem_sphere_zero_iff_norm.mp (circleMap_mem_sphere 0 (hr n).1.le θ))
  have htrace := trace_norm_of_log_mean (M := M) hr ht hX hx (by
    intro n
    have hb := hB (i n) (r n) (hr n).1 (hr n).2
    rw [Real.circleAverage_def, intervalIntegral.integral_of_le Real.two_pi_pos.le,
      smul_eq_mul] at hb
    exact (inv_mul_le_iff₀ Real.two_pi_pos).mp hb)
  obtain ⟨w, hw, _⟩ := univalentRadialMean L₀ hu
  have hrad (a : ℂ) (ha : a ∈ DiskSpec.unitDisk) : RadialNorm (D12Complex.DiskPhi a ∘ L₀) := by
    unfold RadialNorm
    filter_upwards [htrace, ae_restrict_of_ae (s := Ioc (0 : ℝ) (2 * Real.pi)) hw] with θ hθ hwθ
    have hv : Tendsto (fun t => L₀ (circleMap 0 t θ)) (𝓝[<] (1 : ℝ)) (𝓝 (w θ)) := by
      simpa [HiRadialWeightSpec.radialPoint, circleMap, mul_comm] using hwθ.2
    have hy := hv.comp hr'
    have hw1 := hθ (w θ) (by
      apply tendsto_iff_dist_tendsto_zero.mpr
      have herr : Tendsto (fun n => 1 - r n) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub ht
      have hd : Tendsto (fun n => (1 - r n) + dist (L₀ (circleMap 0 (r n) θ)) (w θ))
          atTop (𝓝 0) := by
        simpa only [zero_add, Function.comp_apply] using herr.add (tendsto_iff_dist_tendsto_zero.mp hy)
      refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_) hd
      exact (dist_triangle _ (L₀ (circleMap 0 (r n) θ)) _).trans
        (add_le_add (hi n _ (circleMap_mem_sphere 0 (hr n).1.le θ)).le le_rfl))
    obtain ⟨hc', hn⟩ := diskPhi_boundary ha hw1
    simpa only [hn, Function.comp_apply] using (hc'.tendsto.comp hv).norm
  obtain ⟨g, hg⟩ := (radial_disk_range L₀ hu.1 hm₀ hrad).2 hu.2
  exact D12Complex.DiskAutomorphisms.rotation_of_pair_fix_zero hg hzero

end YeChenII

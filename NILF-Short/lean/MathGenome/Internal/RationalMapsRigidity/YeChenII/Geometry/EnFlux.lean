import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Geometry.EnFlux
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.ChargeLimit
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Jensen
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.EnGreen
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Potential
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.BoundaryExtension
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.MeasureLaplacian
import Batteries.Tactic.OpenPrivate

open Set Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal ContDiff

noncomputable section

namespace YeChenII

open D12Complex (SphereCoordinate sphereCoordinate)
open GermSpec (Holomorphic degree)
open MeasureLaplacianSpec (HasSpherePositiveLaplacianOn IsCountingPullback)
open private continuous_chartTest greenCharge_exists_and_converges from
  MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.ChargeLimit
open private green_nonnegative green_at_continuum omitted_by_continuum
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Potential
open private coordinateLaplacian_eq_zero_off_support from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.MeasureLaplacian

/-- Away from the pole, the extended Green function has the boundary probability
as its positive Laplacian divided by `2π`. -/
private theorem boundary_measure_laplacian {W : Set S} {c : S}
    (hW : HasBoundaryVanishingGreen W c) :
    ∃ ν : Measure S, IsProbabilityMeasure ν ∧
      HasSpherePositiveLaplacianOn ({c}ᶜ) (sphereGreen W c) ν := by
  let ν := greenHarmonicMeasure W c 0
  obtain ⟨hprob, _, hcharge⟩ :=
    (greenCharge_exists_and_converges (M := 0) hW le_rfl).1
  have : IsProbabilityMeasure ν := hprob
  refine ⟨ν, hprob, isClosed_singleton.isOpen_compl, fun K _ _ => measure_lt_top ν K, ?_⟩
  intro d ψ hψ hk hs
  have hF := continuous_chartTest d hψ.continuous hk
  have jint (μ : Measure S) [IsFiniteMeasure μ] :
      μ.toSignedMeasure.Integrable (sphereChartTest d ψ) := by
    change Integrable _ μ.toSignedMeasure.variation
    rw [Measure.variation_toSignedMeasure]
    exact hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hzero : sphereChartTest d ψ c = 0 := by
    by_cases hc : c ∈ (sphereCoordinate d).source
    · change (sphereCoordinate d).source.indicator (ψ ∘ sphereCoordinate d) c = 0
      rw [indicator_of_mem hc, Function.comp_apply]
      apply image_eq_zero_of_notMem_tsupport
      intro h
      have hmem := (hs h).2
      change (sphereCoordinate d).symm (sphereCoordinate d c) ∈ ({c}ᶜ : Set S) at hmem
      rw [(sphereCoordinate d).left_inv hc] at hmem
      exact hmem (mem_singleton c)
    · exact indicator_of_notMem hc _
  have h := (hcharge.2 d).2 ψ hψ hk
    (hs.trans (fun _ hz => ⟨hz.1, mem_univ _⟩))
  rw [VectorMeasure.integral_sub_vectorMeasure (jint (Measure.dirac c)) (jint ν),
    VectorMeasure.integral_toSignedMeasure, VectorMeasure.integral_toSignedMeasure,
    integral_dirac, hzero, zero_sub, neg_div] at h
  have he := neg_inj.mp h
  rw [← he]
  congr 1
  rw [← integral_indicator (Harmonic.chartRegionOpen _ isClosed_singleton.isOpen_compl _).measurableSet,
    ← integral_indicator (Harmonic.chartRegionOpen _ isOpen_univ _).measurableSet]
  apply integral_congr_ae
  filter_upwards [] with z
  by_cases hz : z ∈ sphereChartRegion d ({c}ᶜ)
  · rw [indicator_of_mem hz, indicator_of_mem (show z ∈ sphereChartRegion d univ from
      ⟨hz.1, mem_univ _⟩)]
    simp only [Function.comp_apply, greenAboveHeight_zero W c hW.1 hz.2]
  · rw [indicator_of_notMem hz]
    by_cases hzu : z ∈ sphereChartRegion d univ
    · rw [indicator_of_mem hzu]
      have hnot : z ∉ tsupport ψ := fun hmem => hz (hs hmem)
      rw [coordinateLaplacian_eq_zero_off_support hnot, mul_zero]
    · rw [indicator_of_notMem hzu]

private theorem green_sum_of_boundary_vanishing {ι : Type} [Fintype ι]
    (W : Set S) (c : S) (y : ι → S) (φ : ι → ℂ → S) (M : ℝ≥0) (ρ r : ℝ)
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) (hr : 0 < r) (hr₁ : r < 1)
    (hW : HasBoundaryVanishingGreen W c)
    (hφ : ∀ i, Holomorphic (M := .plane) (N := .sphere) unitDisk (φ i))
    (havoid : ∀ i, MapsTo (φ i) unitDisk ({c}ᶜ))
    (hdeg : ∀ i, ∀ z ∈ unitDisk, degree (M := .plane) (N := .sphere) (φ i) z = 1)
    (hmult : ∀ p : S, ∑ i, ChangeSpec.fiberMultiplicity unitDisk (φ i) p ≤ (M : ℝ≥0∞))
    (hy : ∀ i, y i ∈ φ i '' disk 0 r)
    (hdisj : ∀ i, Disjoint (φ i '' disk 0 ρ) W) :
    let t := (1 + r) / 2
    ∑ i, sphereGreen W c (y i) ≤
      ((t + r) / (t - r) * Real.log (1 / ρ)) * (M : ℝ) := by
  classical
  obtain ⟨ν, hν, hΔ⟩ := boundary_measure_laplacian hW
  have : IsProbabilityMeasure ν := hν
  choose μ hcount hplane hsub using fun i => pullback_positiveLaplacian
    _ _ ν (φ i) hW.2 hΔ (hφ i) (havoid i) (hdeg i)
  have hDisk : IsOpen unitDisk := isOpen_ball
  have hmass (i : ι) : μ i unitDisk = ∫⁻ p, ChangeSpec.fiberMultiplicity unitDisk (φ i) p ∂ν := by
    simpa only [inter_self] using (hcount i unitDisk hDisk.measurableSet).2
  have hmeas (i : ι) : Measurable (ChangeSpec.fiberMultiplicity unitDisk (φ i)) := by
    simpa only [inter_self] using (hcount i unitDisk hDisk.measurableSet).1
  have htotal : ∑ i, μ i unitDisk ≤ (M : ℝ≥0∞) := by
    simp_rw [hmass]
    rw [← lintegral_finsetSum _ (fun i _ => hmeas i)]
    simpa using (lintegral_mono (μ := ν) hmult)
  have hfin (i : ι) : μ i unitDisk ≠ ⊤ := ne_of_lt
    ((Finset.single_le_sum (f := fun i => μ i unitDisk) (fun _ _ => bot_le)
      (Finset.mem_univ i)).trans_lt (htotal.trans_lt ENNReal.coe_lt_top))
  have hJ (i : ι) : JensenSpec.HasDiskLaplacian (sphereGreen W c ∘ φ i) (μ i) := by
    intro ψ hψ hk hs
    have h := (hplane i).2.2 ψ hψ hk hs
    have hψeq : (DiskSpec.unitDisk.indicator ψ) = ψ := indicator_eq_self.mpr
      ((subset_tsupport ψ).trans hs)
    have hIntegral : (∫ z in DiskSpec.unitDisk, ψ z ∂μ i) = ∫ z, ψ z ∂μ i := by
      rw [← integral_indicator hDisk.measurableSet, hψeq]
    rw [hIntegral]
    exact (div_eq_iff (by positivity : (2 * Real.pi) ≠ 0)).mp h |>.trans (mul_comm _ _)
  let t := (1 + r) / 2
  let C := (t + r) / (t - r) * Real.log (1 / ρ)
  have hC : 0 ≤ C := by
    have ht : 0 < t - r := by dsimp [t]; linarith
    exact mul_nonneg (div_nonneg (by dsimp [t]; linarith) ht.le)
      (Real.log_nonneg ((le_div_iff₀ hρ).mpr (by linarith)))
  have hi (i : ι) : sphereGreen W c (y i) ≤ C * (μ i unitDisk).toReal := by
    have : IsFiniteMeasure ((μ i).restrict unitDisk) :=
      ⟨by simpa using lt_top_iff_ne_top.mpr (hfin i)⟩
    obtain ⟨z, hz, he⟩ := hy i
    rw [← he]
    apply diskJensenBound _ (μ i) ρ r hρ hρ₁ hr hr₁ (hsub i)
      (fun z _ => green_nonnegative _ _ _) _ (hJ i) z hz
    intro w hw
    change sphereGreen W c (φ i w) = 0
    exact sphereGreen_eq_zero (fun hp =>
      disjoint_left.mp (hdisj i) (mem_image_of_mem _ hw)
        (connectedComponentIn_subset _ _ hp.1))
  change ∑ i, sphereGreen W c (y i) ≤ C * (M : ℝ)
  calc
    _ ≤ ∑ i, C * (μ i unitDisk).toReal := Finset.sum_le_sum fun i _ => hi i
    _ = C * (∑ i, μ i unitDisk).toReal := by
      rw [ENNReal.toReal_sum (fun i _ => hfin i), Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by
      simpa using ENNReal.toReal_mono ENNReal.coe_ne_top htotal) hC


open private sphere_locallyConnected open_component_compl from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Harmonic

private theorem cutoff_boundary_vanishing {W : Set S} {c : S}
    (hW : HasSphereGreen W c)
    (hball : ∀ b ∈ frontier W, ∃ k : S, 0 < DiskSpec.sphericalDist b k ∧
      ∀ z, DiskSpec.sphericalDist z k ≤ DiskSpec.sphericalDist b k → z ∈ Wᶜ) :
    HasBoundaryVanishingGreen W c := by
  have : LocallyConnectedSpace S := sphere_locallyConnected
  apply hasBoundaryVanishingGreen_of_tendsto_zero W c hW
  intro b hb
  have hb' : b ∈ frontier W := by
    have hba := (frontier_subset_closure hb)
    refine ⟨closure_mono (connectedComponentIn_subset _ _) hba, ?_⟩
    rw [hW.1.interior_eq]
    intro hbW
    have hbC : b ∈ connectedComponentIn W c := by
      by_contra hnot
      have ho := open_component_compl hW.1 (a := c)
      have hm := mem_closure_iff.mp hba _ ho ⟨hbW, hnot⟩
      obtain ⟨x, hx, hx'⟩ := hm
      exact hx.2 hx'
    exact hb.2 (hW.1.connectedComponentIn.interior_eq.symm ▸ hbC)
  obtain ⟨k, hk, hsub⟩ := hball b hb'
  let L := DiskSpec.sphericalDist b k
  let T := Icc 0 L
  have h0 : (0 : ℝ) ∈ T := ⟨le_rfl, hk.le⟩
  have hL : L ∈ T := ⟨hk.le, le_rfl⟩
  obtain ⟨γ, hγ0, hγL, hγ⟩ := sphericalGeodesic b k
  change γ L = k at hγL
  obtain ⟨m, ht, hd, _⟩ := sphericalMetric
  let : MetricSpace S := m.replaceTopology ht.symm
  have hc : ContinuousOn γ T :=
    (LipschitzOnWith.of_dist_le_mul (K := 1) (fun s hs t ht' => by
      rw [hd, hγ s hs t ht', Real.dist_eq]
      simp)).continuousOn
  have hbC : b ∈ γ '' T := ⟨0, h0, hγ0⟩
  have hkC : k ∈ γ '' T := ⟨L, hL, hγL⟩
  have hne : b ≠ k := by
    intro e
    rw [e, ← hd, dist_self] at hk
    exact (lt_irrefl _) hk
  have hout : γ '' T ⊆ Wᶜ := by
    rintro _ ⟨t, ht', rfl⟩
    apply hsub
    change DiskSpec.sphericalDist (γ t) k ≤ L
    have he : DiskSpec.sphericalDist (γ t) k = |t - L| := by
      simpa only [hγL] using hγ t ht' L hL
    rw [he, abs_of_nonpos (sub_nonpos.mpr ht'.2)]
    linarith [ht'.1]
  have hcl := (isCompact_Icc.image_of_continuousOn hc).isClosed
  have hco : IsConnected (γ '' T) := ⟨⟨b, hbC⟩, isPreconnected_Icc.image γ hc⟩
  exact ((green_at_continuum hW.1 hW.2.1 hcl hco
    ⟨b, hbC, k, hkC, hne⟩ hout).2 b hbC).mono_left nhdsWithin_le_nhds

/-- The common-pole Green sum of Section 4.3: the total multiplicity of the parameter maps bounds the Green
sum at their marked points for a common pole. -/
theorem commonPoleGreenSum : EnFluxSpec.commonPoleGreenSum_type := by
  classical
  intro ι inst V c y φ M ρ r hρ hρ₁ hr hr₁ hdom hc hy hφ havoid hdeg hmult him hdisj
  let t := (1 + r) / 2
  let C := (t + r) / (t - r) * Real.log (1 / ρ)
  by_cases hι : Nonempty ι
  swap
  · let : IsEmpty ι := not_nonempty_iff.mp hι
    refine ⟨isEmptyElim, ?_⟩
    change ∑ i, sphereGreen (V i) c (y i) ≤ C * (M : ℝ)
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    have ht : 0 < t - r := by dsimp [t]; linarith
    exact mul_nonneg (mul_nonneg (div_nonneg (by dsimp [t]; linarith) ht.le)
      (Real.log_nonneg ((le_div_iff₀ hρ).mpr (by linarith)))) M.coe_nonneg
  have : Nonempty ι := hι
  let i₀ := Classical.choice hι
  let U : Set S := ⋃ i, V i
  have hU : IsOpen U := isOpen_iUnion fun i => (hdom i).1
  have hcU : c ∈ U := mem_iUnion.mpr ⟨i₀, hc i₀⟩
  have hconn : IsPreconnected U := isPreconnected_iUnion
    ⟨c, mem_iInter.mpr hc⟩ fun i => (hdom i).2.2
  have hyU (i : ι) : y i ∈ U := mem_iUnion.mpr ⟨i, hy i⟩
  have hyc (i : ι) : y i ≠ c := by
    obtain ⟨z, hz, he⟩ := him i
    rw [← he]
    exact havoid i (show z ∈ unitDisk from (ball_subset_ball hr₁.le) hz)
  have h₀ : (0 : ℂ) ∈ unitDisk := mem_ball_self zero_lt_one
  obtain ⟨W₀, _, _, h₀W, _, _, hhol, _, _, _, hleft, _⟩ :=
    Germs.local_inverse (hφ i₀) h₀ (hdeg i₀ 0 h₀)
  have hloc := (Germs.holomorphic_iff (M := .plane) (N := .sphere) W₀ (φ i₀)).mp hhol
  obtain ⟨δ, hδ, hδW⟩ := Metric.isOpen_iff.mp
    (hloc.1.inter (show IsOpen (disk 0 ρ) from isOpen_ball)) 0 ⟨h₀W, mem_ball_self hρ⟩
  let T := closedBall (0 : ℂ) (δ / 2)
  have hT : T ⊆ W₀ ∩ disk 0 ρ := (closedBall_subset_ball (half_lt_self hδ)).trans hδW
  have hz : (0 : ℂ) ∈ T := mem_closedBall_self (half_pos hδ).le
  have hw : ((δ / 2 : ℝ) : ℂ) ∈ T := by
    simp [T, abs_of_pos hδ]
  have hi : φ i₀ 0 ≠ φ i₀ ((δ / 2 : ℝ) : ℂ) := fun e =>
    (Complex.ofReal_ne_zero.mpr (half_pos hδ).ne') (hleft.injOn h₀W (hT hw).1 e).symm
  let C₀ := φ i₀ '' T
  have hct : ContinuousOn (φ i₀) T := fun z h => (hloc.2 z (hT h).1).1.continuousWithinAt
  have hcl : IsClosed C₀ := ((isCompact_closedBall _ _).image_of_continuousOn hct).isClosed
  have hco : IsConnected C₀ := ((convex_closedBall (0 : ℂ) (δ / 2)).isConnected ⟨_, hz⟩).image _ hct
  have hpair : ∃ x ∈ C₀, ∃ y ∈ C₀, x ≠ y :=
    ⟨_, mem_image_of_mem _ hz, _, mem_image_of_mem _ hw, hi⟩
  have hout : C₀ ⊆ Uᶜ := fun _ h => disjoint_left.mp (hdisj i₀)
    (image_mono (hT.trans inter_subset_right) h)
  have hhyper := isHyperbolic_of_omitsThree U hU (omitted_by_continuum hco hpair hout)
  have hGU := (green_at_continuum hU hcU hcl hco hpair hout).1
  obtain ⟨m, ht, hd, hcompact⟩ := sphericalMetric
  let : MetricSpace S := m.replaceTopology ht.symm
  have : CompactSpace S := Eq.mp (congrArg (@CompactSpace S) ht) hcompact
  let a := φ i₀ 0
  have haU : a ∈ Uᶜ := hout (mem_image_of_mem _ hz)
  have hmono (i : ι) := sphereGreenMonotoneOfAmbient (hdom i).1 hhyper
    (fun z hz => mem_iUnion.mpr ⟨i, hz⟩) (hc i) hGU
  refine ⟨fun i => (hmono i).1, ?_⟩
  change ∑ i, sphereGreen (V i) c (y i) ≤ C * (M : ℝ)
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hεanti : Antitone ε := fun i j hij => by
    dsimp [ε]
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hij)
  have hεlim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let W (n : ℕ) : Set S := {z | ε n < infDist z Uᶜ}
  have hWo (n : ℕ) : IsOpen (W n) := isOpen_lt continuous_const (continuous_infDist_pt _)
  have hWU (n : ℕ) : W n ⊆ U := by
    intro z hz
    by_contra hz'
    have hzero := infDist_zero_of_mem (show z ∈ Uᶜ from hz')
    exact (not_lt_of_ge (hε n).le) (hzero ▸ hz)
  have hWmono : Monotone W := fun i j hij z hz => (hεanti hij).trans_lt hz
  have hClosed : IsClosed Uᶜ := hU.isClosed_compl
  have hδpos (z : S) (hz : z ∈ U) : 0 < infDist z Uᶜ :=
    (hClosed.notMem_iff_infDist_pos ⟨a, haU⟩).mp (by simpa using hz)
  have hWex : (⋃ n, W n) = U := by
    refine subset_antisymm (iUnion_subset hWU) ?_
    intro z hz
    have hev : ∀ᶠ n in atTop, ε n < infDist z Uᶜ := hεlim (gt_mem_nhds (hδpos z hz))
    obtain ⟨n, hn⟩ := hev.exists
    exact mem_iUnion.mpr ⟨n, hn⟩
  have hcut (n : ℕ) (hn : c ∈ W n) : HasBoundaryVanishingGreen (W n) c := by
    apply cutoff_boundary_vanishing (sphereGreenMonotoneOfAmbient (hWo n) hhyper (hWU n) hn hGU).1
    intro z hz
    obtain ⟨k, hk, he⟩ := hClosed.isCompact.exists_infDist_eq_dist ⟨a, haU⟩ z
    have hle : ε n ≤ infDist z Uᶜ := closure_minimal
      (show W n ⊆ {w | ε n ≤ infDist w Uᶜ} from fun w hw => (show ε n < infDist w Uᶜ from hw).le)
      (isClosed_le continuous_const (continuous_infDist_pt _)) (frontier_subset_closure hz)
    have hge : infDist z Uᶜ ≤ ε n := le_of_not_gt fun h =>
      hz.2 ((hWo n).interior_eq.symm ▸ (show z ∈ W n from h))
    rw [hd] at he
    refine ⟨k, (hε n).trans_le (hle.trans he.le), ?_⟩
    intro w hw hwW
    have hdist := infDist_le_dist_of_mem hk (x := w)
    rw [hd] at hdist
    exact not_lt_of_ge (hdist.trans (hw.trans (he.ge.trans hge))) hwW
  have hex := (sphereGreenExhaustion (U := W) c hWmono hWo
    (hWex.symm ▸ hhyper) (hWex.symm ▸ hGU)).2.2
  rw [hWex, hconn.connectedComponentIn hcU] at hex
  have hsum := tendsto_finsetSum Finset.univ (fun i (_ : i ∈ Finset.univ) =>
    hex.tendsto_at (show y i ∈ U \ {c} from ⟨hyU i, hyc i⟩))
  have hbound : ∀ᶠ n in atTop, ∑ i, sphereGreen (W n) c (y i) ≤ C * (M : ℝ) := by
    filter_upwards [hεlim (gt_mem_nhds (hδpos c hcU))] with n hn
    exact green_sum_of_boundary_vanishing (W n) c y φ M ρ r hρ hρ₁ hr hr₁
      (hcut n hn) hφ havoid hdeg hmult him
      (fun i => (hdisj i).mono_right (hWU n))
  exact (Finset.sum_le_sum fun i _ => (hmono i).2 (y i)).trans (le_of_tendsto hsum hbound)

end YeChenII

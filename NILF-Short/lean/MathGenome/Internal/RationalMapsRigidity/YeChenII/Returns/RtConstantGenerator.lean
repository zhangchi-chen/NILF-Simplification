import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtConstantGenerator
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.GenCompact
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Iterate
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.BaseTransport
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Fields
import Batteries.Tactic.OpenPrivate

noncomputable section

open Set Filter Metric Function MeasureTheory
open scoped Topology

namespace YeChenII

open RtConstantGeneratorSpec GermSpec LimitSpec GenCompactSpec RtLagChangeSpec
open Specs.YeChenII.FlowExist Specs.YeChenII.Iterate
open private returnRepresentative returnDomain returnRepresentative_on
  returnRepresentative_holomorphic from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.GenCompact
open private affineFinite affineFinite_holomorphic iterateComponentwiseNonconstant
  iterateHolomorphic from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtCriticalTargets
open private componentwiseNonconstant_of_injOn degree_one_of_injOn pointwise_tendsto
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.CompactConvergence

private theorem tendsto_value {l : Filter ℕ} {U : ℕ → Set ℂ} {F : ℕ → ℂ → ℂ} {V : ℂ → ℂ}
    (h : TendstoLocallyUniformlyOn l dist U F univ V) (z : ℂ) :
    Tendsto (fun n => F n z) l (𝓝 (V z)) :=
  pointwise_tendsto (M := .plane) (N := .plane) h (mem_univ z)

private theorem norm_one_of_normalization {l : Filter ℕ} [l.NeBot]
    {U : ℕ → Set ℂ} {W : ℕ → ℂ → ℂ} {θ : ℕ → ℝ} {V : ℂ → ℂ}
    (h : TendstoLocallyUniformlyOn l dist U
      (fun n z => W n z / (θ n : ℂ)) univ V)
    (hθ : ∀ n, 0 < θ n)
    (hatt : ∀ᶠ n in l, θ n ∈ (fun z => ‖W n z‖) '' closedBall (0 : ℂ) 1)
    (hc : ∀ z, V z = V 0) : ‖V 0‖ = 1 := by
  by_contra hne
  have he : 0 < |1 - ‖V 0‖| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))
  obtain ⟨n, ⟨z, hz, hmax⟩, hnear⟩ := (hatt.and
    (h.2 _ (isCompact_closedBall (0 : ℂ) 1) (subset_univ _) _ he)).exists
  have hn : ‖W n z / (θ n : ℂ)‖ = 1 := by
    change ‖W n z‖ = θ n at hmax
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hθ n).le, hmax, div_self (hθ n).ne']
  have hlt := hnear z hz
  rw [dist_eq_norm, hc z] at hlt
  have hb := abs_norm_sub_norm_le (W n z / (θ n : ℂ)) (V 0)
  rw [hn] at hb
  exact hlt.not_ge hb

private def entireField (V : ℂ → ℂ) (hV : Continuous V) : Field where
  domain := univ
  isOpen_domain := isOpen_univ
  field := V ∘ Subtype.val
  continuous_field := hV.comp continuous_subtype_val

private theorem entireField_velocity (V : ℂ → ℂ) (hV : Continuous V) :
    velocity (entireField V hV) = V := by
  funext z
  simp [Specs.D13Unified.Ch01.AutonomousParameters.autonomousEvalValue, entireField]

private theorem flow_generator_affine {V : ℂ → ℂ} (hV : HolomorphicOn univ V)
    (hper : V 1 = V 0)
    (hflow : ∀ (X : Field), X.domain = univ → velocity X = V →
      ∀ (T r : ℝ), 0 < T → 0 < r →
      TimeFamily X 1 T (closedBall 0 r) →
      ∀ t ∈ Icc 0 T, ∃ a b : ℂ, EqOn (flow X t) (fun z => a * z + b) (ball 0 r)) :
    ∀ z, V z = V 0 := by
  have hvd : Differentiable ℂ V := fun z => hV.2 z trivial
  let X := entireField V hvd.continuous
  have hXu : X.domain = univ := rfl
  have hvel : velocity X = V := entireField_velocity V hvd.continuous
  have hXd : DifferentiableOn ℂ (velocity X) X.domain := hvel ▸ hvd.differentiableOn
  have hC : C1 X := (hXd.contDiffOn X.isOpen_domain).restrict_scalars ℝ
  intro z
  let r := ‖z‖ + 2
  have hr : 0 < r := by unfold r; positivity
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ y ∈ closedBall (0 : ℂ) r,
      t ∈ (timeInterval X y).carrier := by
    apply (isCompact_closedBall (0 : ℂ) r).eventually_forall_of_forall_eventually
    intro y _
    obtain ⟨s, h, hs, hh, _, hbox⟩ :=
      YeChenII.FlowExist.localExistence X hC y (by simp [hXu])
    have h₁ : Tendsto Prod.fst (𝓝 ((0 : ℝ), y)) (𝓝 0) := continuous_fst.continuousAt
    have h₂ : Tendsto Prod.snd (𝓝 ((0 : ℝ), y)) (𝓝 y) := continuous_snd.continuousAt
    filter_upwards [h₁.eventually (Icc_mem_nhds (neg_lt_zero.mpr hh) hh),
      h₂.eventually (closedBall_mem_nhds y (half_pos hs))] with q ht hy
    exact (hbox _ hy).1 ht
  obtain ⟨T, hT, htime⟩ := nhds_basis_closedBall.mem_iff.mp hnear
  have hfamily : TimeFamily X 1 T (closedBall 0 r) := by
    refine ⟨isCompact_closedBall _ _, by simp [hXu], hT.le, ?_⟩
    intro y hy t ht
    rw [one_mul]
    have hmem : t ∈ closedBall (0 : ℝ) T :=
      mem_closedBall_zero_iff.mpr (by rw [Real.norm_of_nonneg ht.1]; exact ht.2)
    exact htime hmem y hy
  have hcurve (w : ℂ) : HasDerivAt (fun t : ℝ => flow X t w) (V w) 0 := by
    obtain ⟨hs, h0, hi, _⟩ := YeChenII.FlowExist.maximalTrajectory X hC w (by simp [hXu])
    simpa only [hi, hvel] using hs.2.2 0 h0
  have he : EqOn (fun t : ℝ => flow X t z)
      (fun t => z * (flow X t 1 - flow X t 0) + flow X t 0) (Icc 0 T) := by
    intro t ht
    obtain ⟨a, b, hab⟩ := hflow X hXu hvel T r hT hr hfamily t ht
    have hz : z ∈ ball (0 : ℂ) r := mem_ball_zero_iff.mpr (by dsimp [r]; linarith)
    have h1 : (1 : ℂ) ∈ ball 0 r := mem_ball_zero_iff.mpr (by
      rw [norm_one]; dsimp [r]; linarith [norm_nonneg z])
    change flow X t z = z * (flow X t 1 - flow X t 0) + flow X t 0
    rw [hab hz, hab h1, hab (mem_ball_self hr)]
    ring
  have hd := (((hcurve 1).sub (hcurve 0)).const_smul z).add (hcurve 0)
  rw [hper, sub_self, smul_zero, zero_add] at hd
  have hw : HasDerivWithinAt (fun t : ℝ => flow X t z) (V 0) (Icc 0 T) 0 :=
    hd.hasDerivWithinAt.congr (fun t ht => he ht) (he ⟨le_rfl, hT.le⟩)
  have hud : UniqueDiffWithinAt ℝ (Icc 0 T) 0 := uniqueDiffOn_Icc hT _ ⟨le_rfl, hT.le⟩
  exact (((hcurve z).hasDerivWithinAt : HasDerivWithinAt _ _ (Icc 0 T) 0).derivWithin hud).symm.trans
    (hw.derivWithin hud)


open BaseTransportSpec CompactConvergenceSpec
open CoefficientSpec (SphereCoefficient PlaneCoefficient planeSphereBeltramiPull)
open DiskSpec (S planeArea)
open ChangeSpec (area)
open private coefficientPull_comp_of_ae_chart from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.CoefficientLaws

private theorem pull_congr_finite {D : Set ℂ} {Y G : ℂ → S}
    (hD : IsOpen D) (h : EqOn Y G D) (μ : S → ℂ) :
    EqOn (coefficientPull (M := .plane) (N := .sphere) Y μ)
      (coefficientPull (M := .plane) (N := .sphere) G μ) D := by
  classical
  change EqOn (CoefficientLawsSpec.coefficientPull (M := .plane) (N := .sphere) Y μ)
    (CoefficientLawsSpec.coefficientPull (M := .plane) (N := .sphere) G μ) D
  simp only [coefficientPull_coordinates.2.1]
  intro z hz
  have he : Y =ᶠ[𝓝 z] G := Filter.mem_of_superset (hD.mem_nhds hz) fun _ hx => h hx
  have hd : deriv (DiskSpec.finiteChart ∘ Y) z = deriv (DiskSpec.finiteChart ∘ G) z :=
    (he.fun_comp DiskSpec.finiteChart).deriv_eq
  simp only [CoefficientSpec.planeSphereBeltramiPull, CoefficientSpec.planeSphereBeltramiFactor,
    h hz, hd]

private theorem chart_iterate_preserves {d : ℕ} {f : Rat d} {hd : 2 ≤ d}
    {μ : SphereCoefficient univ} (hμ : NormalizedJuliaField hd f μ)
    {U D : Set ℂ} {Y : ℂ → S} {G : ℂ → ℂ} (k : ℕ)
    (hY : Holomorphic (M := .plane) (N := .sphere) U Y) (hYi : InjOn Y U)
    (hG : Holomorphic (M := .plane) (N := .plane) D G)
    (hDU : D ⊆ U) (hGU : MapsTo G D U)
    (he : EqOn (f.val^[k] ∘ Y) (Y ∘ G) D) :
    planeSphereBeltramiPull Y μ =ᵐ[planeArea.restrict D]
      coefficientPull (M := .plane) (N := .plane) G (planeSphereBeltramiPull Y μ) := by
  have hD : IsOpen D := hG.1
  have hYD : Holomorphic (M := .plane) (N := .sphere) D Y :=
    (Germs.holomorphic_iff (M := .plane) (N := .sphere) D Y).mpr
      ⟨hD, fun z hz => ((Germs.holomorphic_iff (M := .plane) (N := .sphere) U Y).mp hY).2 z (hDU hz)⟩
  have hn := componentwiseNonconstant_of_injOn (M := .plane) (N := .sphere) hD (hYi.mono hDU)
  have hinv := (normalizedJuliaField_iff hd f μ).mp hμ |>.2.1
  change CoefficientSpec.sphereBeltramiPull f.val μ =ᵐ[_] (μ : S → ℂ) at hinv
  rw [← coefficientPull_coordinates.2.2] at hinv
  have hnf : ComponentwiseNonconstant (univ : Set S) f.val := by
    simpa only [iterate_one] using iterateComponentwiseNonconstant f 1
  have hiter := coefficientPull_iterate (M := .sphere) (rat_holomorphic f) hnf
    (mapsTo_univ _ _) hinv k
  have hleft := (coefficientPull_comp (M := .plane) (N := .sphere) (P := .sphere) μ
    hYD hn (iterateHolomorphic f k) (mapsTo_univ _ _)).trans
      (coefficientPull_ae hYD hn isOpen_univ (mapsTo_univ _ _) hiter)
  have hright := coefficientPull_comp_of_ae_chart (M := .plane) (N := .plane) (P := .sphere)
    μ hG hY hGU (Eventually.of_forall fun _ => trivial)
  have hmid : coefficientPull (M := .plane) (N := .sphere) (f.val^[k] ∘ Y) μ =ᵐ[
      planeArea.restrict D] coefficientPull (M := .plane) (N := .sphere) (Y ∘ G) μ :=
    (ae_restrict_mem (μ := planeArea) hD.measurableSet).mono fun _ hz => pull_congr_finite hD he μ hz
  change CoefficientSpec.planeSphereBeltramiPull Y μ =ᵐ[(area .plane).restrict D]
    CoefficientLawsSpec.coefficientPull (M := .plane) (N := .plane) G
      (CoefficientSpec.planeSphereBeltramiPull Y μ)
  rw [← coefficientPull_coordinates.2.1]
  exact hleft.symm.trans (hmid.trans hright)

private theorem l1_replace {l : Filter ℕ} {A B : ℕ → Set ℂ} {u v : ℕ → ℂ → ℂ} {c e : ℂ → ℂ} {D : Set ℂ}
    (h : ModelCoefficientTendstoLocallyL1 (M := .plane) l A u D c)
    (hB : EventuallyContainsCompacts l B D)
    (hc : c =ᵐ[planeArea] e)
    (he : ∀ᶠ n in l, u n =ᵐ[planeArea.restrict (A n)] v n) :
    ModelCoefficientTendstoLocallyL1 (M := .plane) l B v D e := by
  refine ⟨hB, ?_⟩
  intro K hK hKD
  obtain ⟨hi, hui, hi0⟩ := h.2 K hK hKD
  have hce : c =ᵐ[planeArea.restrict K] e := ae_restrict_of_ae hc
  have huv : ∀ᶠ n in l, u n =ᵐ[planeArea.restrict K] v n :=
    ((h.1 K hK hKD).and he).mono fun _ ⟨hn, hn'⟩ => ae_restrict_of_ae_restrict_of_subset hn hn'
  refine ⟨hi.congr hce, (hui.and huv).mono fun _ ⟨hi', he'⟩ => hi'.congr he', ?_⟩
  refine hi0.congr' (huv.mono fun n hEq => integral_congr_ae ?_)
  filter_upwards [hEq, hce] with x hx hy
  rw [hx, hy]

private theorem normalized_field_bound {d : ℕ} {f : Rat d} {hd : 2 ≤ d}
    {μ : SphereCoefficient univ} (hμ : NormalizedJuliaField hd f μ) :
    ∀ᵐ y ∂DiskSpec.sphericalArea, ‖μ y‖ ≤ 1 := by
  obtain hn := hμ.2
  change ∀ᵐ z ∂DiskSpec.sphericalArea.restrict univ, ‖μ z‖ = 0 ∨ ‖μ z‖ = 1 at hn
  exact ((ae_restrict_iff' MeasurableSet.univ).mp hn).mono fun _ hz => by
    rcases hz (mem_univ _) with h | h <;> norm_num [h]

private theorem fields_from_charts {l : Filter ℕ} {U : ℕ → Set ℂ} {Y : ℕ → ℂ → S}
    (hY : ∀ᶠ n in l, Holomorphic (M := .plane) (N := .sphere) (U n) (Y n) ∧
      InjOn (Y n) (U n))
    {μ : SphereCoefficient univ} {J : ℝ} (hJ : 0 ≤ J)
    (hμ : ∀ᵐ y ∂DiskSpec.sphericalArea.restrict univ, ‖μ y‖ ≤ J) :
    ∃ v : ℕ → PlaneCoefficient univ,
      (∀ᶠ n in l, (v n : ℂ → ℂ) =ᵐ[planeArea.restrict (U n)]
        planeSphereBeltramiPull (Y n) μ) ∧
      (∀ᶠ n in l, ∀ᵐ z ∂planeArea.restrict univ, ‖v n z‖ ≤ J) := by
  classical
  let u := fun n => coefficientPull (M := .plane) (N := .sphere) (Y n) μ
  have hu : ∀ n, Holomorphic (M := .plane) (N := .sphere) (U n) (Y n) →
      AEStronglyMeasurable ((U n).indicator (u n)) (planeArea.restrict univ) := by
    intro n hn
    rw [Measure.restrict_univ, aestronglyMeasurable_indicator_iff hn.1.measurableSet]
    obtain ⟨h1, h2⟩ := coefficientPull_measurable hn
    have he : u n = fun z => μ (Y n z) *
        CoefficientSpec.beltramiPullValue (coefficientDeriv (M := .plane) (N := .sphere) (Y n) z) 1 := by
      funext z
      simp [u, CoefficientLawsSpec.coefficientPull, CoefficientSpec.beltramiPullValue]
    rw [he]
    exact ((μ.measurable.comp_aemeasurable h1).mul h2).aestronglyMeasurable
  let v : ℕ → PlaneCoefficient univ := fun n =>
    if h : Holomorphic (M := .plane) (N := .sphere) (U n) (Y n) then
      AEEqFun.mk ((U n).indicator (u n)) (hu n h)
    else AEEqFun.const ℂ 0
  have hrep : ∀ᶠ n in l, (v n : ℂ → ℂ) =ᵐ[planeArea.restrict univ]
        (U n).indicator (u n) := hY.mono fun n hn => by
    rw [show v n = AEEqFun.mk _ (hu n hn.1) by simp [v, hn.1]]
    exact AEEqFun.coeFn_mk _ _
  refine ⟨v, (hrep.and hY).mono ?_, (hrep.and hY).mono ?_⟩
  · rintro n ⟨hrepn, hy, _⟩
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (subset_univ _) hrepn,
      ae_restrict_mem hy.1.measurableSet] with z hz hzu
    simpa [Set.indicator_of_mem hzu, u, coefficientPull_coordinates.2.1] using hz
  · rintro n ⟨hrepn, hy, hiy⟩
    have hba := (coefficientPull_norm μ hy
      (componentwiseNonconstant_of_injOn (M := .plane) (N := .sphere) hy.1 hiy)
        isOpen_univ (mapsTo_univ _ _)).2 J hμ
    have hrepa : (v n : ℂ → ℂ) =ᵐ[planeArea] (U n).indicator (u n) := by
      simpa only [Measure.restrict_univ] using hrepn
    apply ae_restrict_of_ae
    filter_upwards [hrepa, (ae_restrict_iff' hy.1.measurableSet).mp hba] with z hz hbz
    rw [hz]
    by_cases hm : z ∈ U n
    · simpa [u, Set.indicator_of_mem hm] using hbz hm
    · simpa [Set.indicator_of_notMem hm] using hJ

private theorem transport_chart_limit {l : Filter ℕ} [l.NeBot] {A V D : ℕ → Set ℂ}
    {Q P : ℕ → ℂ → S} {G : ℕ → ℂ → ℂ} {g : ℂ → ℂ} {κ κ' : ℂ}
    {μ : SphereCoefficient univ}
    {J : ℝ} (hJ : 0 ≤ J)
    (hμ : ∀ᵐ y ∂DiskSpec.sphericalArea.restrict univ, ‖μ y‖ ≤ J)
    (hQ : ∀ᶠ n in l, DiskSpec.PlaneSphereUnivalentOn (A n) (Q n))
    (hL1 : CoefficientSpec.CoefficientTendstoLocallyL1 l A (fun n => planeSphereBeltramiPull (Q n) μ)
      univ (fun _ => κ))
    (hG : HolomorphicConvergence (M := .plane) (N := .plane) l V G univ g)
    (hg : ComponentwiseNonconstant (univ : Set ℂ) g)
    (hκ' : CoefficientLawsSpec.coefficientPull (M := .plane) (N := .plane) g (fun _ => κ) =
      fun _ => κ')
    (hGInj : ∀ᶠ n in l, InjOn (G n) (V n))
    (hmaps : ∀ᶠ n in l, MapsTo (G n) (V n) (A n))
    (hlink : ∀ᶠ n in l, EqOn (Q n ∘ G n) (P n) (V n ∩ G n ⁻¹' A n))
    (hD : EventuallyContainsCompacts l D univ) :
    CoefficientSpec.CoefficientTendstoLocallyL1 l D
      (fun n => planeSphereBeltramiPull (P n) μ) univ (fun _ => κ') := by
  obtain ⟨v, hvA, hbound⟩ := fields_from_charts hQ hJ hμ
  let ν : PlaneCoefficient univ := AEEqFun.mk (fun _ => κ) aestronglyMeasurable_const
  have hν : (ν : ℂ → ℂ) =ᵐ[planeArea.restrict univ] fun _ => κ :=
    AEEqFun.coeFn_mk _ _
  have hL1' : ModelCoefficientTendstoLocallyL1 (M := .plane) l (fun _ => univ)
      (fun n z => v n z) univ ν :=
    l1_replace hL1 (fun _ _ _ => Eventually.of_forall fun _ => subset_univ _)
      (by simpa only [Measure.restrict_univ] using hν.symm) (hvA.mono fun _ hn => hn.symm)
  have htransport := baseTransport (M := .plane) (N := .plane) v ν hG hg isOpen_univ
    (mapsTo_univ _ _) ⟨J, hJ, hbound⟩ hL1'
  have hconst : CoefficientLawsSpec.coefficientPull (M := .plane) (N := .plane) g ν
      =ᵐ[planeArea.restrict univ] fun _ => κ' := by
    rw [← hκ']
    exact coefficientPull_ae (holomorphicLimit hG) hg isOpen_univ (mapsTo_univ _ _) hν
  refine l1_replace htransport hD (by simpa only [Measure.restrict_univ] using! hconst) ?_
  filter_upwards [hG.2.1, hQ, hvA, hlink, hmaps, hGInj] with n hgN hqN hv hl hmapsN hinj
  have hgn := componentwiseNonconstant_of_injOn (M := .plane) (N := .plane) hgN.1 hinj
  have ha := coefficientPull_ae (M := .plane) (N := .plane) hgN hgn hqN.1.1 hmapsN hv
  have hb := coefficientPull_comp (M := .plane) (N := .plane) (P := .sphere)
    (μ : S → ℂ) hgN hgn hqN.1 hmapsN
  have hpc : CoefficientLawsSpec.coefficientPull (M := .plane) (N := .sphere) (Q n ∘ G n) μ
      =ᵐ[planeArea.restrict (V n)]
        CoefficientLawsSpec.coefficientPull (M := .plane) (N := .sphere) (P n) μ :=
    (ae_restrict_mem (μ := planeArea) hgN.1.measurableSet).mono fun _ hz =>
      pull_congr_finite hgN.1 (fun z h => hl ⟨h, hmapsN h⟩) μ hz
  simp only [coefficientPull_coordinates.2.1] at hb hpc
  exact ae_restrict_of_ae_restrict_of_subset inter_subset_left (ha.trans (hb.symm.trans hpc))

private theorem return_iterates_on {d : ℕ} {f : Rat d} {U E D : Set ℂ}
    {Y : ℂ → S} {F : ℂ → ℂ} {p k : ℕ}
    (hD : IsOpen D) (hF : HolomorphicOn E F) (hEU : E ⊆ U)
    (hstep : EqOn (f.val^[p] ∘ Y) (Y ∘ F) E)
    (hprefix : ∀ j ≤ k, MapsTo (F^[j]) D E) :
    Holomorphic (M := .plane) (N := .plane) D (F^[k]) ∧
      MapsTo (F^[k]) D U ∧ EqOn (f.val^[p * k] ∘ Y) (Y ∘ F^[k]) D := by
  have hj : ∀ j ≤ k, (∀ z ∈ D, DifferentiableAt ℂ (F^[j]) z) ∧
      EqOn ((f.val^[p])^[j] ∘ Y) (Y ∘ F^[j]) D := by
    intro j
    induction j with
    | zero =>
      intro _
      exact ⟨fun _ _ => differentiableAt_id, fun _ _ => rfl⟩
    | succ j ih =>
      intro h
      obtain ⟨hjd, hje⟩ := ih (Nat.le_of_succ_le h)
      refine ⟨?_, ?_⟩
      · intro z hz
        rw [iterate_succ']
        exact (hF.2 _ (hprefix j (Nat.le_of_succ_le h) hz)).comp z (hjd z hz)
      · intro z hz
        change ((f.val^[p])^[j + 1]) (Y z) = Y ((F^[j + 1]) z)
        rw [iterate_succ_apply', iterate_succ_apply']
        exact ((congrArg (f.val^[p]) (hje hz))).trans (hstep (hprefix j (Nat.le_of_succ_le h) hz))
  refine ⟨⟨hD, (hj k le_rfl).1⟩, (hprefix k le_rfl).mono_right hEU, ?_⟩
  rw [iterate_mul]
  exact (hj k le_rfl).2

private def ExpandsAlong (l : Filter ℕ) (E : ℕ → Set ℂ) (F : ℕ → ℂ → ℂ)
    (s : ℕ → ℝ) (V : ℂ → ℂ) : Prop :=
  ∀ C : Set ℂ, IsCompact C → ∀ ε > 0,
    ∀ᶠ n in l, C ⊆ E n ∧ ∀ z ∈ C, ‖F n z - z - s n • V z‖ ≤ s n * ε

/-- Transfer the ordinary iteration estimate by sampling any frequent failure
together with the expansion bounds on an exhaustion by closed disks. -/
private theorem uniform_iteration_along {l : Filter ℕ}
    (X : Field) (hX : DifferentiableOn ℂ (velocity X) X.domain) (hXu : X.domain = univ)
    (T : ℝ) (K : Set ℂ) (hfamily : TimeFamily X 1 T K)
    {E : ℕ → Set ℂ} {F : ℕ → ℂ → ℂ} {s : ℕ → ℝ}
    (hs : (∀ᶠ n in l, 0 < s n) ∧ Tendsto s l (𝓝 0))
    (hExpansion : ExpandsAlong l E F s (velocity X)) :
    ∀ η > 0, ∀ᶠ n in l, ∀ x ∈ K, ∀ t ∈ Icc 0 T,
      (∀ j ≤ ⌊t / s n⌋₊, (F n)^[j] x ∈ E n) ∧
      ‖(F n)^[⌊t / s n⌋₊] x - flow X (1 * t) x‖ < η := by
  classical
  intro η hη
  by_contra hfail
  let Good (n : ℕ) := ∀ x ∈ K, ∀ t ∈ Icc 0 T,
    (∀ j ≤ ⌊t / s n⌋₊, (F n)^[j] x ∈ E n) ∧
    ‖(F n)^[⌊t / s n⌋₊] x - flow X (1 * t) x‖ < η
  let B (k : ℕ) := closedBall (0 : ℂ) (k : ℝ)
  let e (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  have he (k : ℕ) : 0 < e k := by dsimp [e]; positivity
  have hf : ∃ i : ℕ → ℕ, ∀ k,
      (0 < s (i k) ∧ s (i k) < e k) ∧
      (B k ⊆ E (i k) ∧ ∀ z ∈ B k,
        ‖F (i k) z - z - s (i k) • velocity X z‖ ≤ s (i k) * e k) ∧ ¬ Good (i k) := by
    have hfreq : ∃ᶠ n in l, ¬ Good n := by simpa only [Filter.Frequently, not_not] using hfail
    choose i hi using fun k : ℕ => by
      have hsmall : ∀ᶠ n in l, s n < e k := hs.2.eventually (gt_mem_nhds (he k))
      exact ((hs.1.and hsmall).and
        (hExpansion (B k) (isCompact_closedBall _ _) (e k) (he k))).and_frequently hfreq |>.exists
    exact ⟨i, fun k => ⟨(hi k).1.1, (hi k).1.2, (hi k).2⟩⟩
  obtain ⟨i, hi⟩ := hf
  have he_mono : Antitone e := by
    intro j k hjk
    exact one_div_le_one_div_of_le (by positivity) (add_le_add_left (Nat.cast_le.mpr hjk) 1)
  have hsteps : SmallSteps (s ∘ i) := by
    refine ⟨Eventually.of_forall (fun k => (hi k).1.1), ?_⟩
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    filter_upwards [eventually_ge_atTop N] with k hk
    change dist (s (i k)) 0 < ε
    rw [Real.dist_eq, sub_zero, abs_of_pos (hi k).1.1]
    exact (hi k).1.2.trans_le ((he_mono hk).trans hN.le)
  have hstep : ExpansionOn univ (E ∘ i) (F ∘ i) (s ∘ i)
      (fun z => (1 : ℝ) • velocity X z) := by
    intro C hC _ ε hε
    obtain ⟨r, hr⟩ := hC.isBounded.subset_closedBall (0 : ℂ)
    obtain ⟨M, hM⟩ := exists_nat_ge r
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    filter_upwards [eventually_ge_atTop M, eventually_ge_atTop N] with k hm hn
    have hCB : C ⊆ B k := hr.trans (closedBall_subset_closedBall (hM.trans (by exact_mod_cast hm)))
    refine ⟨hCB.trans (hi k).2.1.1, fun z hz => ?_⟩
    simp only [Function.comp_apply, one_smul]
    exact ((hi k).2.1.2 z (hCB hz)).trans
      (mul_le_mul_of_nonneg_left ((he_mono hn).trans hN.le) (hi k).1.1.le)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hiter⟩ :=
    Iterate.iterationEstimate X hX 1 T K (Or.inl rfl) hfamily univ isOpen_univ
      (subset_univ _) (by rw [hXu]) (E ∘ i) (F ∘ i) (s ∘ i) hsteps hstep
  obtain ⟨k, hk⟩ := (hiter η hη).exists
  exact (hi k).2.2 hk

private theorem flow_maps_are_affine {l : Filter ℕ} [l.NeBot] {d : ℕ} {f : Rat d} {hd : 2 ≤ d}
    {μ : SphereCoefficient univ} (hμ : NormalizedJuliaField hd f μ)
    {U E : ℕ → Set ℂ} {Y : ℕ → ℂ → S} {F : ℕ → ℂ → ℂ}
    {p : ℕ → ℕ} {s : ℕ → ℝ} {ν : ℂ} (hν : ν ≠ 0)
    (hY : ∀ᶠ n in l, Holomorphic (M := .plane) (N := .sphere) (U n) (Y n) ∧
      InjOn (Y n) (U n))
    (hF : ∀ᶠ n in l, HolomorphicOn (E n) (F n) ∧ E n ⊆ U n ∧
      EqOn (f.val^[p n] ∘ Y n) (Y n ∘ F n) (E n))
    (hL : ModelCoefficientTendstoLocallyL1 (M := .plane) l U
      (fun n => planeSphereBeltramiPull (Y n) μ) univ (fun _ => ν))
    (hs : (∀ᶠ n in l, 0 < s n) ∧ Tendsto s l (𝓝 0)) (X : Field) (hXu : X.domain = univ)
    (hX : DifferentiableOn ℂ (velocity X) X.domain)
    (hExpansion : ExpandsAlong l E F s (velocity X))
    (T r : ℝ) (_hT : 0 < T) (hr : 0 < r)
    (hfamily : TimeFamily X 1 T (closedBall 0 r)) :
    ∀ t ∈ Icc 0 T, ∃ a b : ℂ, EqOn (flow X t) (fun z => a * z + b) (ball 0 r) := by
  let D := ball (0 : ℂ) r
  have hD : IsOpen D := isOpen_ball
  have hconn : IsConnected D := (convex_ball _ _).isConnected ⟨0, mem_ball_self hr⟩
  have hsub : D ⊆ closedBall 0 r := ball_subset_closedBall
  have hC : C1 X := (hX.contDiffOn X.isOpen_domain).restrict_scalars ℝ
  have hi := uniform_iteration_along X hX hXu T (closedBall 0 r) hfamily hs hExpansion
  obtain ⟨v, hv, hb⟩ := fields_from_charts hY zero_le_one
    (ae_restrict_of_ae (normalized_field_bound hμ))
  let c : PlaneCoefficient univ := AEEqFun.const ℂ ν
  have hc : (c : ℂ → ℂ) =ᵐ[planeArea] fun _ => ν := by
    have h := AEEqFun.coeFn_const (μ := planeArea.restrict univ) ℂ ν
    have he : (c : ℂ → ℂ) =ᵐ[planeArea.restrict univ] (fun _ => ν) := h
    simpa only [Measure.restrict_univ] using he
  have hvL : ModelCoefficientTendstoLocallyL1 (M := .plane) l (fun _ => univ)
      (fun n z => v n z) univ c :=
    l1_replace hL (fun _ _ _ => Eventually.of_forall fun _ => subset_univ _)
      hc.symm (hv.mono fun _ hn => hn.symm)
  intro t ht
  let k := fun n => ⌊t / s n⌋₊
  let G := fun n => (F n)^[k n]
  let g := flow X t
  have hiterate : ∀ᶠ n in l, Holomorphic (M := .plane) (N := .plane) D (G n) ∧
      D ⊆ U n ∧ MapsTo (G n) D (U n) ∧
        EqOn (f.val^[p n * k n] ∘ Y n) (Y n ∘ G n) D := by
    filter_upwards [hF, hi 1 one_pos] with n hn hin
    have hpref : ∀ j ≤ k n, MapsTo ((F n)^[j]) D (E n) :=
      fun j hj z hz => (hin z (hsub hz) t ht).1 j hj
    have hsrc : D ⊆ E n := by
      intro z hz
      exact hpref 0 (Nat.zero_le _) hz
    obtain ⟨h1, h2, h3⟩ := return_iterates_on hD hn.1 hn.2.1 hn.2.2 hpref
    exact ⟨h1, hsrc.trans hn.2.1, h2, h3⟩
  have hconv : HolomorphicConvergence (M := .plane) (N := .plane) l
      (fun _ => D) G D g := by
    refine ⟨hD, hiterate.mono fun _ hn => hn.1,
      fun _ _ hKD => Eventually.of_forall fun _ => hKD, ?_⟩
    intro K _ hKD ε hε
    filter_upwards [hi ε hε] with n hn
    intro z hz
    change dist (G n z) (g z) < ε
    simpa only [dist_eq_norm, one_mul] using (hn z (hsub (hKD hz)) t ht).2
  have hgh := holomorphicLimit hconv
  have hgI : InjOn g D := by
    intro x hx y hy he
    have htx : t ∈ (timeInterval X x).carrier := by
      simpa only [one_mul] using hfamily.2.2.2 x (hsub hx) t ht
    have hty : t ∈ (timeInterval X y).carrier := by
      simpa only [one_mul] using hfamily.2.2.2 y (hsub hy) t ht
    have hfx := (YeChenII.FlowExist.flowLaw X hC x (by simp [hXu]) t htx).2 (-t)
    have hfy := (YeChenII.FlowExist.flowLaw X hC y (by simp [hXu]) t hty).2 (-t)
    obtain ⟨_, h0x, hix, _⟩ := YeChenII.FlowExist.maximalTrajectory X hC x (by simp [hXu])
    obtain ⟨_, h0y, hiy, _⟩ := YeChenII.FlowExist.maximalTrajectory X hC y (by simp [hXu])
    have hxback := hfx.2 (hfx.1.mpr (by simpa using h0x))
    have hyback := hfy.2 (hfy.1.mpr (by simpa using h0y))
    change flow X 0 x = x at hix
    change flow X 0 y = y at hiy
    rw [add_neg_cancel, hix] at hxback
    rw [add_neg_cancel, hiy] at hyback
    exact hxback.symm.trans ((congrArg (flow X (-t)) he).trans hyback)
  have hnc : ∀ᶠ n in l, ComponentwiseNonconstant D (G n) := by
    have h0 : (0 : ℂ) ∈ D := mem_ball_self hr
    have hneigh : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ∈ D ∧ z ≠ 0 :=
      (show ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ∈ D from
        nhdsWithin_le_nhds (ball_mem_nhds _ hr)).and self_mem_nhdsWithin
    obtain ⟨w, hw, hwn⟩ := hneigh.exists
    have hp (z : ℂ) (hz : z ∈ D) : Tendsto (fun n => G n z) l (𝓝 (g z)) :=
      pointwise_tendsto (M := .plane) (N := .plane) hconv.2.2 hz
    have hne : ∀ᶠ n in l, G n w ≠ G n 0 :=
      ((hp w hw).prodMk_nhds (hp 0 h0)).eventually
        ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds (fun he => hwn (hgI hw h0 he)))
    filter_upwards [hne] with n hn
    intro z hz hconst
    rw [hconn.2.connectedComponentIn hz] at hconst
    exact hn ((hconst hw).trans (hconst h0).symm)
  have hrelation : ∀ᶠ n in l, planeSphereBeltramiPull (Y n) μ =ᵐ[
      (area .plane).restrict (U n ∩ (D ∩ G n ⁻¹' univ))]
      coefficientPull (M := .plane) (N := .plane) (G n) (v n) := by
    filter_upwards [hY, hiterate, hv, hnc] with n hyn hgn hvn hnn
    apply ae_restrict_of_ae_restrict_of_subset (show U n ∩ (D ∩ G n ⁻¹' univ) ⊆ D from
      fun _ hz => hz.2.1)
    exact (chart_iterate_preserves hμ (p n * k n) hyn.1 hyn.2 hgn.1 hgn.2.1 hgn.2.2.1
      hgn.2.2.2).trans (coefficientPull_ae hgn.1 hnn hyn.1.1 hgn.2.2.1 hvn.symm)
  have hL' : ModelCoefficientTendstoLocallyL1 (M := .plane) l U
      (fun n => planeSphereBeltramiPull (Y n) μ) D (fun _ => ν) :=
    ⟨fun K hK _ => hL.1 K hK (subset_univ _), fun K hK _ => hL.2 K hK (subset_univ _)⟩
  have hpres := baseTransportIntertwining (M := .plane) (N := .plane) v c
    (fun n => planeSphereBeltramiPull (Y n) μ) (fun _ => ν) hconv
    (fun z hz => degree_one_of_injOn hgh hgI hz)
    isOpen_univ (mapsTo_univ _ _) ⟨1, zero_le_one, hb⟩ hvL hL' hrelation
  have hpres' := hpres.trans
    (coefficientPull_ae hgh (componentwiseNonconstant_of_injOn (M := .plane) (N := .plane) hD hgI) isOpen_univ
      (mapsTo_univ _ _) (ae_restrict_of_ae hc))
  simp only [coefficientPull_coordinates.1] at hpres'
  obtain ⟨a, b, _, hab⟩ := realAffine_of_constantField hconn hgh
    (componentwiseNonconstant_of_injOn (M := .plane) (N := .plane) hD hgI) hν hpres'.symm
  exact ⟨a, b, hab⟩

private theorem constant_of_normalized_limit {l : Filter ℕ} [l.NeBot]
    {d : ℕ} {f : Rat d} {hd : 2 ≤ d}
    {μ : SphereCoefficient univ} (hμ : NormalizedJuliaField hd f μ)
    {U : ℕ → Set ℂ} {Y : ℕ → ℂ → S} {W : ℕ → ℂ → ℂ}
    {p : ℕ → ℕ} {ν : ℂ} (hν : ν ≠ 0) {θ : ℕ → ℝ} {V : ℂ → ℂ}
    (hY : ∀ᶠ n in l, Holomorphic (M := .plane) (N := .sphere) (U n) (Y n) ∧
      InjOn (Y n) (U n))
    (hL : ModelCoefficientTendstoLocallyL1 (M := .plane) l U
      (fun n => planeSphereBeltramiPull (Y n) μ) univ (fun _ => ν))
    (hgraph : ∀ K : Set ℂ, IsCompact K → ∀ᶠ n in l, ∀ z ∈ K,
      z ∈ U n ∧ z + W n z ∈ U n ∧ ratIterate f (p n) (Y n z) = Y n (z + W n z))
    (hper : ∀ᶠ n in l, W n 1 = W n 0)
    (hθ : ∀ n, 0 < θ n) (hθ0 : Tendsto θ l (𝓝 0))
    (hV : HolomorphicOn univ V)
    (hWlim : TendstoLocallyUniformlyOn l dist U
      (fun n z => W n z / (θ n : ℂ)) univ V) :
    ∀ z, V z = V 0 := by
  have hVp : V 1 = V 0 :=
    tendsto_nhds_unique_of_eventuallyEq (tendsto_value hWlim 1) (tendsto_value hWlim 0)
      (hper.mono fun n hn => congrArg (fun a : ℂ => a / (θ n : ℂ)) hn)
  let F := fun n => returnRepresentative f U Y p n
  let E := fun n => returnDomain f U Y p n
  have hF : ∀ᶠ n in l, HolomorphicOn (E n) (F n) ∧ E n ⊆ U n ∧
      EqOn (f.val^[p n] ∘ Y n) (Y n ∘ F n) (E n) := by
    filter_upwards [hY] with n hn
    refine ⟨returnRepresentative_holomorphic f p hn.1 hn.2, inter_subset_left, ?_⟩
    intro z hz
    exact ((surjOn_image _ _).rightInvOn_invFunOn hz.2).symm
  have happrox (K : Set ℂ) (hK : IsCompact K) :
      ∀ᶠ n in l, K ⊆ E n ∧ ∀ z ∈ K, F n z - z = W n z := by
    filter_upwards [hgraph K hK, hY] with n hn hy
    refine ⟨?_, ?_⟩
    · intro z hz
      obtain ⟨hzu, hwu, he⟩ := hn z hz
      exact ⟨hzu, z + W n z, hwu, he.symm⟩
    · intro z hz
      obtain ⟨_, hwu, he⟩ := hn z hz
      rw [show F n z = z + W n z from returnRepresentative_on hy.2 hwu he, add_sub_cancel_left]
  have hExpansion : ExpandsAlong l E F θ V := by
    intro K hK ε hε
    filter_upwards [happrox K hK, hWlim.2 K hK (subset_univ _) ε hε] with n hn hnear
    refine ⟨hn.1, ?_⟩
    intro z hz
    have hPos := hθ n
    have hnz : (θ n : ℂ) ≠ 0 := by exact_mod_cast hPos.ne'
    have he : (F n z - z - θ n • V z) =
        (θ n : ℂ) * (W n z / (θ n : ℂ) - V z) := by
      rw [hn.2 z hz, Complex.real_smul]
      field_simp
    rw [he, norm_mul, Complex.norm_real, Real.norm_of_nonneg hPos.le]
    exact mul_le_mul_of_nonneg_left (by simpa only [dist_eq_norm] using (hnear z hz).le) hPos.le
  exact flow_generator_affine hV hVp (fun X hXu hvel =>
    flow_maps_are_affine hμ hν hY hF hL
      ⟨Eventually.of_forall hθ, hθ0⟩ X hXu
      (by rw [hvel]; exact fun z hz => (hV.2 z trivial).differentiableWithinAt)
      (by rw [hvel]; exact hExpansion))

private theorem finite_charts {l : Filter ℕ} {U : ℕ → Set ℂ} {Z : ℕ → ℂ → ℂ}
    (hZ : ∀ᶠ n in l, UnivalentOn (U n) (Z n)) :
    ∀ᶠ n in l, Holomorphic (M := .plane) (N := .sphere) (U n) (sphereFinite ∘ Z n) ∧
      InjOn (sphereFinite ∘ Z n) (U n) := by
  filter_upwards [hZ] with n hn
  refine ⟨?_, fun _ hz _ hw he => hn.2 hz hw (OnePoint.coe_injective he)⟩
  simpa [affineFinite, Function.comp_def] using affineFinite_holomorphic hn.1 0 1

private theorem return_identity_of_displacement {l : Filter ℕ} {d : ℕ} {f : Rat d}
    {p : ℕ → ℕ} {U : ℕ → Set ℂ} {Y : ℕ → ℂ → S} {W : ℕ → ℂ → ℂ}
    (hgraph : ∀ K : Set ℂ, IsCompact K → ∀ᶠ n in l, ∀ z ∈ K,
      z ∈ U n ∧ z + W n z ∈ U n ∧ ratIterate f (p n) (Y n z) = Y n (z + W n z))
    (hzero : TendstoLocallyUniformlyOn l dist U W univ (fun _ => 0)) :
    LagReturnIdentity l f U Y p univ := by
  intro K hK _ ε hε
  filter_upwards [hgraph K hK, hzero.2 K hK (subset_univ _) ε hε] with n hn hsmall
  intro z hz
  obtain ⟨hu, hw, he⟩ := hn z hz
  exact ⟨hu, z + W n z, hw, he, by simpa [dist_zero_right] using (hsmall z hz).le⟩

private theorem displacement_agreement {l : Filter ℕ} {d : ℕ} {f : Rat d}
    {p : ℕ → ℕ} {U : ℕ → Set ℂ} {Y : ℕ → ℂ → S} {W m : ℕ → ℂ → ℂ}
    {θ : ℕ → ℝ}
    (hY : ∀ᶠ n in l, InjOn (Y n) (U n))
    (hgraph : ∀ K : Set ℂ, IsCompact K → ∀ᶠ n in l, ∀ z ∈ K,
      z ∈ U n ∧ z + W n z ∈ U n ∧ ratIterate f (p n) (Y n z) = Y n (z + W n z))
    (hm : ∀ K : Set ℂ, IsCompact K → ∀ᶠ n in l, ∀ z ∈ K,
      z ∈ U n ∧ m n z ∈ U n ∧ ratIterate f (p n) (Y n z) = Y n (m n z))
    (hmax : ∀ᶠ n in l, IsGreatest ((fun z => ‖m n z - z‖) '' closedBall (0 : ℂ) 1) (θ n)) :
    (∀ K : Set ℂ, IsCompact K → ∀ᶠ n in l, ∀ z ∈ K, m n z - z = W n z) ∧
      (∀ᶠ n in l, IsGreatest ((fun z => ‖W n z‖) '' closedBall (0 : ℂ) 1) (θ n)) := by
  have heq (K : Set ℂ) (hK : IsCompact K) :
      ∀ᶠ n in l, ∀ z ∈ K, m n z - z = W n z := by
    filter_upwards [hgraph K hK, hm K hK, hY] with n hWn hmn hn
    intro z hz
    obtain ⟨_, hzu, hze⟩ := hWn z hz
    obtain ⟨_, hmu, hme⟩ := hmn z hz
    rw [hn hmu hzu (hme.symm.trans hze), add_sub_cancel_left]
  refine ⟨heq, ?_⟩
  filter_upwards [hmax, heq _ (isCompact_closedBall _ _)] with n hn hen
  have he : EqOn (fun z => ‖m n z - z‖) (fun z => ‖W n z‖) (closedBall 0 1) :=
    fun z hz => congrArg norm (hen z hz)
  rwa [← he.image_eq]

private theorem generator_at_pair {d : ℕ} {hd : 2 ≤ d} {f : Rat d}
    {μ : SphereCoefficient univ} {ν : ℂ} (hμ : NormalizedJuliaField hd f μ) (hν : ν ≠ 0)
    {U : ℕ → Set ℂ} {Y : ℕ → ℂ → S} {p : ℕ → ℕ} {W : ℕ → ℂ → ℂ}
    (hY : ∀ᶠ n in atTop, Holomorphic (M := .plane) (N := .sphere) (U n) (Y n) ∧
      InjOn (Y n) (U n))
    (hL : ModelCoefficientTendstoLocallyL1 (M := .plane) atTop U
      (fun n => planeSphereBeltramiPull (Y n) μ) univ (fun _ => ν))
    (hgraph : ∀ K : Set ℂ, IsCompact K → ∀ᶠ n in atTop, ∀ z ∈ K,
      z ∈ U n ∧ z + W n z ∈ U n ∧ ratIterate f (p n) (Y n z) = Y n (z + W n z))
    (hper : ∀ᶠ n in atTop, W n 1 = W n 0)
    (hnorm : normalizedDisplacementLimit f U Y p) :
    ∃ (θ : ℕ → ℝ) (φ : ℕ → ℕ) (v : ℂ),
      (∀ n, 0 < θ n) ∧ Tendsto θ atTop (𝓝 0) ∧
      (∀ᶠ n in atTop,
        IsGreatest ((fun z => ‖W n z‖) '' closedBall (0 : ℂ) 1) (θ n)) ∧
      StrictMono φ ∧ ‖v‖ = 1 ∧
      TendstoLocallyUniformlyOn atTop dist (fun n => U (φ n))
        (fun n z => W (φ n) z / (θ (φ n) : ℂ)) univ (fun _ => v) := by
  obtain ⟨m, θ, φ, V, hm, hθ, hθ0, hmax, hφ, hV, _, hlimit⟩ := hnorm 0 1 one_pos
  have hφT := hφ.tendsto_atTop
  obtain ⟨heq, hmaxW⟩ := displacement_agreement (hY.mono fun _ hn => hn.2) hgraph hm hmax
  have hWlim : TendstoLocallyUniformlyOn atTop dist (fun n => U (φ n))
      (fun n z => W (φ n) z / (θ (φ n) : ℂ)) univ V := by
    refine ⟨hlimit.1, ?_⟩
    intro K hK hKu ε hε
    filter_upwards [hφT.eventually (heq K hK), hlimit.2 K hK hKu ε hε] with n hen hn
    intro z hz
    simpa only [hen z hz] using hn z hz
  have hLφ : ModelCoefficientTendstoLocallyL1 (M := .plane) atTop (U ∘ φ)
      (fun n => planeSphereBeltramiPull (Y (φ n)) μ) univ (fun _ => ν) := by
    refine ⟨fun K hK hKu => hφT.eventually (hL.1 K hK hKu), ?_⟩
    intro K hK hKu
    obtain ⟨hi, he, ht⟩ := hL.2 K hK hKu
    exact ⟨hi, hφT.eventually he, ht.comp hφT⟩
  have hconst := constant_of_normalized_limit hμ hν (hφT.eventually hY) hLφ
    (fun K hK => hφT.eventually (hgraph K hK))
    (hφT.eventually hper)
    (fun n => hθ (φ n)) (hθ0.comp hφT) hV hWlim
  have hN := norm_one_of_normalization hWlim (fun n => hθ (φ n))
    ((hφT.eventually hmaxW).mono fun _ hn => hn.1) hconst
  refine ⟨θ, φ, V 0, hθ, hθ0, hmaxW, hφ, hN, ?_⟩
  exact (show V = fun _ => V 0 from funext hconst) ▸ hWlim

theorem rtConstantGenerator : rtConstantGenerator_type := by
  intro d hd f μ hμ hinf p hp R Z W ν hν hR U Y hZ hL hsep hgraph hzero hper
  have hpair : ∀ᶠ n in atTop, W n 1 = W n 0 :=
    (hper {0} isCompact_singleton).mono fun n hn => by simpa using hn 0 (mem_singleton _)
  exact generator_at_pair hμ hν (finite_charts hZ) hL hgraph hpair
    (genCompactUnivalent f p hd hinf hp R Z hR hZ hsep (return_identity_of_displacement hgraph hzero)).2

theorem rtConstantGeneratorAlong : rtConstantGeneratorAlong_type := by
  intro u l d hd f μ hμ hinf p hp R Z W ν hν hR U Y hZ hL hsep hgraph hzero hper
  have : l.NeBot := u.val.neBot
  have hY : ∀ᶠ n in l, Holomorphic (M := .plane) (N := .sphere) (U n) (Y n) ∧
      InjOn (Y n) (U n) := finite_charts hZ
  have hid := return_identity_of_displacement hgraph hzero
  obtain ⟨m, θ, V, hm, hθ, hθ0, hmax, hV, _, hlimit⟩ :=
    (genCompactUnivalentAlong u f p hd hinf hp R Z hR hZ hsep hid).2 0 1 one_pos
  obtain ⟨heq, hmaxW⟩ := displacement_agreement (hY.mono fun _ hn => hn.2) hgraph hm hmax
  have hWlim : TendstoLocallyUniformlyOn l dist U
      (fun n z => W n z / (θ n : ℂ)) univ V := by
    refine ⟨hlimit.1, ?_⟩
    intro K hK hKu ε hε
    filter_upwards [heq K hK, hlimit.2 K hK hKu ε hε] with n hen hn
    intro z hz
    simpa only [hen z hz] using hn z hz
  have hpair : ∀ᶠ n in l, W n 1 = W n 0 :=
    (hper {0} isCompact_singleton).mono fun n hn => by simpa using hn 0 (mem_singleton _)
  have hconst := constant_of_normalized_limit hμ hν hY hL hgraph hpair hθ hθ0 hV hWlim
  have hN := norm_one_of_normalization hWlim hθ (hmaxW.mono fun _ hn => hn.1) hconst
  refine ⟨θ, V 0, hθ, hθ0, hmaxW, hN, ?_⟩
  exact (show V = fun _ => V 0 from funext hconst) ▸ hWlim

end YeChenII

import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Embedding
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Tower
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Koebe
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch10.TriplesCrossRatio
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch12.Reflection
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

noncomputable section

open Set Function Filter TopologicalSpace Topology
open scoped Topology UniformConvergence
open D12Complex.Mobius
open P202Specs.Topology P202.Topology.SubgroupCoverConstruction

namespace YeChenII
namespace Embedding

open DiskSpec PathSpaceSpec TowerSpec LoopSeparationSpec EmbeddingSpec
open D12Complex.UnivalentHolomorphicInverse

variable {U : Set S} {u : U}

structure Chart (u : U) where
  disk : CoordinateDisk U
  point : U
  path : Path.Homotopic.Quotient u point
  mem_disk : point ∈ disk.carrier
  coord : sheet path disk.carrier ≃ₜ Metric.ball disk.center disk.radius
  endpoint : EndpointChart disk (sheet path disk.carrier) coord

abbrev Chart.source (c : Chart u) := sheet c.path c.disk.carrier
abbrev Chart.target (c : Chart u) := Metric.ball c.disk.center c.disk.radius

theorem Chart.isOpen (c : Chart u) (hU : IsOpen U) : IsOpen c.source :=
  (YeChenII.PathSpace.sheet_chart hU c.disk c.path c.mem_disk).1

private theorem ball_domain (a : ℂ) {r : ℝ} (hr : 0 < r) :
    IsDomain (Metric.ball a r) :=
  ⟨⟨a, Metric.mem_ball_self hr⟩, Metric.isOpen_ball, Metric.isPreconnected_ball⟩

theorem Chart.domain (c : Chart u) : IsDomain c.target :=
  ball_domain _ c.disk.radius_pos

theorem Chart.at_basepoint (hU : IsOpen U) :
    ∃ c : Chart u, c.point = u ∧
      c.source = sheet (Path.Homotopic.Quotient.refl u) c.disk.carrier ∧ basepoint u ∈ c.source := by
  obtain ⟨B, hB, _, hb⟩ := YeChenII.PathSpace.disk_basis hU
  obtain ⟨V, hV, hu, _⟩ := hb.isOpen_iff.mp isOpen_univ u (mem_univ u)
  obtain ⟨D, rfl⟩ := hB hV
  let a := Path.Homotopic.Quotient.refl u
  obtain ⟨_, e, he⟩ := YeChenII.PathSpace.sheet_chart hU D a hu
  exact ⟨⟨D, u, a, hu, e, he⟩, rfl, rfl, center_mem_sheet ⊥ a hu⟩

theorem Chart.exists_mem (hU : IsOpen U) (x : Surface u) :
    ∃ c : Chart u, x ∈ c.source := by
  obtain ⟨a, ha⟩ := representatives U u (⊥ : Subgroup (Pi1 U u)) x
  obtain ⟨B, hB, _, hb⟩ := YeChenII.PathSpace.disk_basis hU
  obtain ⟨V, hV, hy, _⟩ := hb.isOpen_iff.mp isOpen_univ x.1 (mem_univ x.1)
  obtain ⟨D, rfl⟩ := hB hV
  let q := Path.Homotopic.Quotient.mk a
  obtain ⟨_, e, he⟩ := YeChenII.PathSpace.sheet_chart hU D q hy
  refine ⟨⟨D, x.1, q, hy, e, he⟩, ?_⟩
  change x ∈ SubgroupCover.sheet ⊥ q D.carrier
  exact Eq.mp (congrArg (fun w : Surface u => w ∈ SubgroupCover.sheet ⊥ q D.carrier) ha)
    (center_mem_sheet ⊥ q hy)

/-- Work in the finite coordinate after moving an omitted point to infinity. -/
private theorem plane_endpoint (T : PointedTower u) (n : ℕ) :
    ∃ (P : Surface u → ℂ) (p : S) (M : Coefficients),
      p ∉ T.domain n ∧ Regular M ∧ mobiusMap M p = sphereInfty ∧
      (∀ x, sphereFinite (P x) = mobiusMap M (T.endpoint n x).val) ∧
      (∀ x y, P x = P y ↔ T.endpoint n x = T.endpoint n y) ∧
      ∀ c : Chart u, ∃ F : ℂ → ℂ,
        Represents c.coord P F ∧ UnivalentOn c.target F := by
  obtain ⟨a, _, b, _, p, hp, hab, hap, hbp⟩ := T.omitsThree_domain n
  let M := normalizedCoefficients a b p
  have hM : Regular M := normalizedCoefficients_regular a b p hab hap hbp
  have hMi : mobiusMap M p = sphereInfty := (crossRatio_normalizes a b p hab hap hbp).2.2
  let P : Surface u → ℂ := fun x => D12Complex.finiteCoordinate (mobiusMap M (T.endpoint n x).val)
  have hfin (x : Surface u) : mobiusMap M (T.endpoint n x).val ≠ sphereInfty := by
    intro hx
    exact hp ((mobiusMap_bijective M hM).1 (hMi.trans hx.symm) ▸ (T.endpoint n x).property)
  have hP (x : Surface u) : sphereFinite (P x) = mobiusMap M (T.endpoint n x).val :=
    (D12Complex.sphere_eq_finiteCoordinate_of_ne_infty (hfin x)).symm
  have hEq (x y : Surface u) : P x = P y ↔ T.endpoint n x = T.endpoint n y := by
    constructor
    · intro h
      apply Subtype.ext
      apply (mobiusMap_bijective M hM).1
      rw [← hP, ← hP, h]
    · intro h
      simp only [P, h]
  refine ⟨P, p, M, hp, hM, hMi, hP, hEq, fun c => ?_⟩
  obtain ⟨G, hG, hGE⟩ := T.endpoint_holomorphic n c.disk c.path c.mem_disk c.coord c.endpoint
  let F := fun z => D12Complex.finiteCoordinate (mobiusMap M (G z))
  have hrep : Represents c.coord P F := by
    intro z
    exact congrArg (D12Complex.finiteCoordinate ∘ mobiusMap M) (hGE z)
  refine ⟨F, hrep, ⟨⟨Metric.isOpen_ball, ?_⟩, ?_⟩⟩
  · intro z hz
    have hMfin : mobiusMap M (G z) ≠ sphereInfty :=
      (hGE ⟨z, hz⟩).symm ▸ hfin (c.coord.symm ⟨z, hz⟩).val
    have hh := D12Complex.Reflection.planeSphereHolomorphicAt_comp
      ((mobiusMap_holomorphic M hM).2 _ trivial) (hG.2 z hz)
    exact (D12Complex.planeSphereHolomorphicAt_finite hh hMfin).differentiableAt
  · intro z hz w hw he
    have hEq' := (hEq (c.coord.symm ⟨z, hz⟩).val (c.coord.symm ⟨w, hw⟩).val).mp
      ((hrep ⟨z, hz⟩).symm.trans (he.trans (hrep ⟨w, hw⟩)))
    have he' := T.endpoint_injOn_sheet n c.disk c.path c.mem_disk
      (c.coord.symm ⟨z, hz⟩).property (c.coord.symm ⟨w, hw⟩).property hEq'
    exact congrArg Subtype.val (c.coord.symm.injective (Subtype.ext he'))

private theorem normalized_endpoint (T : PointedTower u) (c₀ : Chart u)
    (x₀ : c₀.source) (n : ℕ) :
    ∃ H : Surface u → ℂ,
      (∃ (p : S) (M : Coefficients) (A B : ℂ),
        p ∉ T.domain n ∧ Regular M ∧ mobiusMap M p = sphereInfty ∧ A ≠ 0 ∧
        ∀ x, sphereFinite ((H x - B) / A) = mobiusMap M (T.endpoint n x).val) ∧
      H x₀.val = 0 ∧
      (∃ F : ℂ → ℂ, Represents c₀.coord H F ∧ deriv F (c₀.coord x₀).val = 1) ∧
      (∀ x y, H x = H y ↔ T.endpoint n x = T.endpoint n y) ∧
      ∀ c : Chart u, ∃ F : ℂ → ℂ,
        Represents c.coord H F ∧ UnivalentOn c.target F := by
  obtain ⟨P, p, M, hp, hM, hMi, hP, hEq, hcoord⟩ := plane_endpoint T n
  obtain ⟨F₀, hrep, hF₀⟩ := hcoord c₀
  let z₀ := c₀.coord x₀
  let d := deriv F₀ z₀.val
  have hd : d ≠ 0 :=
    injective_holomorphic_deriv_ne_zero _ _ c₀.domain hF₀.1 hF₀.2 _ z₀.property
  let H := fun x => (P x - P x₀.val) / d
  have hRep (c : Chart u) (F : ℂ → ℂ) (hf : Represents c.coord P F) :
      Represents c.coord H (fun z => (F z - P x₀.val) / d) :=
    fun z => by simp only [H, hf z]
  have hEq' (x y : Complex) :
      (x - P x₀.val) / d = (y - P x₀.val) / d ↔ x = y := by
    rw [div_left_inj' hd, sub_left_inj]
  refine ⟨H, ⟨p, M, d⁻¹, -(P x₀.val / d), hp, hM, hMi, inv_ne_zero hd, fun x => ?_⟩,
    by simp [H], ⟨_, hRep c₀ F₀ hrep, ?_⟩, fun x y => (hEq' _ _).trans (hEq x y), ?_⟩
  · have he : (H x - -(P x₀.val / d)) / d⁻¹ = P x := by
      dsimp [H]
      field_simp
      ring
    rw [he, hP]
  · have hD := ((hF₀.1.2 _ z₀.property).hasDerivAt.sub_const (P x₀.val)).div_const d
    change deriv (fun z => (F₀ z - P x₀.val) / d) z₀.val = 1
    rw [hD.deriv]
    exact div_self hd
  · intro c
    obtain ⟨F, hf, hF⟩ := hcoord c
    exact ⟨_, hRep c F hf, ⟨⟨hF.1.1, fun z hz =>
      ((hF.1.2 z hz).sub_const _).div_const _⟩,
      fun z hz w hw he => hF.2 hz hw ((hEq' _ _).mp he)⟩⟩

private theorem exists_other_mem_open {V : Set ℂ} (hV : IsOpen V) {z : ℂ} (hz : z ∈ V) :
    ∃ w ∈ V, w ≠ z := by
  have hev : ∀ᶠ w in 𝓝[≠] z, w ∈ V :=
    mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hz)
  obtain ⟨w, hw⟩ := (hev.and self_mem_nhdsWithin).exists
  exact ⟨w, hw.1, hw.2⟩

private theorem Chart.two_points (c : Chart u) {V : Set (Surface u)}
    (hV : IsOpen V) (h : (c.source ∩ V).Nonempty) :
    ∃ p q : c.target, p.val ≠ q.val ∧
      (c.coord.symm p).val ∈ V ∧ (c.coord.symm q).val ∈ V := by
  obtain ⟨x, hx, hxV⟩ := h
  let j : c.target → Surface u := Subtype.val ∘ c.coord.symm
  let q := c.coord ⟨x, hx⟩
  have hq : j q ∈ V := by simpa only [j, comp_apply, q, Homeomorph.symm_apply_apply] using hxV
  have ho := (Metric.isOpen_ball : IsOpen c.target).isOpenMap_subtype_val _
    (hV.preimage (continuous_subtype_val.comp c.coord.symm.continuous))
  obtain ⟨_, ⟨p, hp, rfl⟩, hne⟩ := exists_other_mem_open ho ⟨q, hq, rfl⟩
  exact ⟨p, q, hne, hp, hq⟩

private theorem concentric_pair {a z w : ℂ} {R : ℝ} (hR : 0 < R)
    (hz : z ∈ Metric.ball a R) (hw : w ∈ Metric.ball a R) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ z ∈ Metric.ball a (ρ * R) ∧
      w ∈ Metric.ball a (ρ * R) := by
  let b := max (dist z a) (dist w a)
  have hb : b < R := max_lt (Metric.mem_ball.mp hz) (Metric.mem_ball.mp hw)
  have hb₀ : 0 ≤ b := dist_nonneg.trans (le_max_left _ _)
  have hbρ : b < ((b + R) / (2 * R)) * R := by
    rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity : 0 < 2 * R)]
    nlinarith
  refine ⟨(b + R) / (2 * R), by positivity, (div_lt_one (by positivity)).mpr (by linarith),
    Metric.mem_ball.mpr ((le_max_left _ _).trans_lt hbρ),
    Metric.mem_ball.mpr ((le_max_right _ _).trans_lt hbρ)⟩

private theorem all_of_charts [PreconnectedSpace (Surface u)] (hU : IsOpen U)
    {K : Set (Surface u)} (hne : K.Nonempty)
    (step : ∀ z, ∃ c : Chart u, z ∈ c.source ∧ ((c.source ∩ K).Nonempty → c.source ⊆ K)) :
    ∀ z, z ∈ K := by
  have hK : IsClopen K := by
    refine ⟨isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr ?_), isOpen_iff_mem_nhds.mpr ?_⟩
    · intro z hz
      obtain ⟨c, hz', hp⟩ := step z
      exact mem_of_superset ((c.isOpen hU).mem_nhds hz') fun v hv hvK => hz (hp ⟨v, hv, hvK⟩ hz')
    · intro z hz
      obtain ⟨c, hz', hp⟩ := step z
      exact mem_of_superset ((c.isOpen hU).mem_nhds hz') (hp ⟨z, hz', hz⟩)
  exact fun z => (hK.eq_univ hne).symm ▸ mem_univ z

private theorem Chart.equi (c : Chart u) (hU : IsOpen U)
    {H : ℕ → Surface u → ℂ} {F : ℕ → ℂ → ℂ}
    (hrep : ∀ n, Represents c.coord (H n) (F n)) (z : c.target) (K : ℝ)
    (hK : ∀ᶠ v : c.target in 𝓝 z, ∀ n, ‖F n z.val - F n v.val‖ ≤ K * ‖z.val - v.val‖) :
    EquicontinuousAt H (c.coord.symm z).val := by
  let j : c.target → Surface u := Subtype.val ∘ c.coord.symm
  have hj : IsOpenEmbedding j :=
    (c.isOpen hU).isOpenEmbedding_subtypeVal.comp c.coord.symm.isOpenEmbedding
  rw [Metric.equicontinuousAt_iff_right]
  intro ε hε
  change ∀ᶠ y in 𝓝 (j z), ∀ n, dist (H n (j z)) (H n y) < ε
  rw [← hj.map_nhds_eq z, eventually_map]
  have hc : Continuous (fun v : c.target => K * ‖z.val - v.val‖) := by fun_prop
  have hs : ∀ᶠ v : c.target in 𝓝 z, K * ‖z.val - v.val‖ < ε :=
    (hc.continuousAt (x := z)).tendsto.eventually_lt_const (by simpa using hε)
  filter_upwards [hK, hs] with v hv hv' n
  change dist (H n (c.coord.symm z).val) (H n (c.coord.symm v).val) < ε
  rw [← hrep n z, ← hrep n v, dist_eq_norm]
  exact (hv n).trans_lt hv'

private theorem globally_controlled [PreconnectedSpace (Surface u)] (hU : IsOpen U)
    {H : ℕ → Surface u → ℂ} {F : Chart u → ℕ → ℂ → ℂ}
    (hrep : ∀ c n, Represents c.coord (H n) (F c n))
    (hF : ∀ c n, UnivalentOn c.target (F c n))
    (c₀ : Chart u) (z₀ : c₀.target) (h₀ : ∀ n, F c₀ n z₀.val = 0)
    (hd₀ : ∀ n, deriv (F c₀ n) z₀.val = 1) :
    (∀ x, ∃ B : ℝ, ∀ n, ‖H n x‖ ≤ B) ∧ Equicontinuous H := by
  let W := {x | (∃ B : ℝ, ∀ n, ‖H n x‖ ≤ B) ∧ EquicontinuousAt H x}
  have grow (c : Chart u) (q : c.target) (B L : ℝ) (hb : ∀ n, ‖F c n q.val‖ ≤ B)
      (hd : ∀ n, ‖deriv (F c n) q.val‖ ≤ L) : c.source ⊆ interior W := by
    refine interior_maximal ?_ (c.isOpen hU)
    intro x hx
    let p := c.coord ⟨x, hx⟩
    have hp : (c.coord.symm p).val = x := congrArg Subtype.val (c.coord.symm_apply_apply _)
    obtain ⟨ρ, hρ, hρ', hp', hq'⟩ := concentric_pair c.disk.radius_pos p.property q.property
    obtain ⟨C, hC, hk⟩ := koebeTwoPoint ρ hρ hρ'
    have hc : 0 ≤ C := zero_le_one.trans hC
    have hcmp (n : ℕ) (v : ℂ) (hv : v ∈ Metric.ball c.disk.center (ρ * c.disk.radius)) :=
      hk _ _ _ c.disk.radius_pos (hF c n) v (Metric.ball_subset_closedBall hv) q.val
        (Metric.ball_subset_closedBall hq')
    rw [← hp]
    constructor
    · refine ⟨C * L * ‖p.val - q.val‖ + B, fun n => ?_⟩
      rw [← hrep c n p]
      exact (norm_le_norm_sub_add _ (F c n q.val)).trans (add_le_add
        ((hcmp n p.val hp').2.2.2.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hd n) hc) (norm_nonneg _))) (hb n))
    · refine c.equi hU (hrep c) p (C * (C * L)) ?_
      have hv : ∀ᶠ v : c.target in 𝓝 p, v.val ∈ Metric.ball c.disk.center (ρ * c.disk.radius) :=
        continuous_subtype_val.continuousAt (x := p) (Metric.isOpen_ball.mem_nhds hp')
      filter_upwards [hv] with v hv' n
      have hdv := (hcmp n v.val hv').2.1.trans (mul_le_mul_of_nonneg_left (hd n) hc)
      exact (hk _ _ _ c.disk.radius_pos (hF c n) p.val (Metric.ball_subset_closedBall hp')
        v.val (Metric.ball_subset_closedBall hv')).2.2.2.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdv hc) (norm_nonneg _))
  have seed := grow c₀ z₀ 0 1 (fun n => by simp only [h₀, norm_zero, le_refl])
    (fun n => by simp only [hd₀, norm_one, le_refl])
  have hall : ∀ x, x ∈ interior W := by
    refine all_of_charts hU ⟨_, seed (c₀.coord.symm z₀).property⟩ ?_
    intro x
    obtain ⟨c, hx⟩ := Chart.exists_mem hU x
    refine ⟨c, hx, fun h => ?_⟩
    obtain ⟨p, q, hne, hp, hq⟩ := c.two_points isOpen_interior h
    obtain ⟨A, ha⟩ := (show (c.coord.symm p).val ∈ W from interior_subset hp).1
    obtain ⟨B, hb⟩ := (show (c.coord.symm q).val ∈ W from interior_subset hq).1
    obtain ⟨ρ, hρ, hρ', hp', hq'⟩ := concentric_pair c.disk.radius_pos p.property q.property
    obtain ⟨C, hC, hk⟩ := koebeTwoPoint ρ hρ hρ'
    refine grow c q B ((A + B) * C / ‖p.val - q.val‖) ?_ ?_
    · intro n
      rw [hrep c n q]
      exact hb n
    intro n
    apply (le_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hne))).mpr
    apply (div_le_iff₀ (zero_lt_one.trans_le hC)).mp
    refine (hk _ _ _ c.disk.radius_pos (hF c n) _ (Metric.ball_subset_closedBall hp') _
      (Metric.ball_subset_closedBall hq')).2.2.1.trans ?_
    rw [hrep c n p, hrep c n q]
    exact (norm_sub_le _ _).trans (add_le_add (ha n) (hb n))
  have Hx (x : Surface u) : x ∈ W := interior_subset (hall x)
  exact ⟨fun x => (Hx x).1, fun x => (Hx x).2⟩

private theorem surface_locallyCompact (hU : IsOpen U) : LocallyCompactSpace (Surface u) := by
  refine ⟨fun x V hV => ?_⟩
  obtain ⟨c, hx⟩ := Chart.exists_mem hU x
  let : LocallyCompactSpace c.target :=
    (Metric.isOpen_ball : IsOpen c.target).locallyCompactSpace
  let : LocallyCompactSpace c.source := c.coord.isOpenEmbedding.locallyCompactSpace
  let x' : c.source := ⟨x, hx⟩
  have hopen := (c.isOpen hU).isOpenEmbedding_subtypeVal
  obtain ⟨K, hKn, hKV, hK⟩ := local_compact_nhds
    (hopen.continuous.continuousAt (x := x') hV)
  refine ⟨Subtype.val '' K, ?_, image_subset_iff.mpr hKV, hK.image hopen.continuous⟩
  rw [← hopen.map_nhds_eq x']
  exact image_mem_map hKn

private theorem extract_limit {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [T2Space X] {H : ℕ → X → ℂ}
    (hpoint : ∀ x, ∃ B : ℝ, ∀ n, ‖H n x‖ ≤ B) (heq : Equicontinuous H) :
    ∃ (h : C(X, ℂ)) (s : ℕ → ℕ), StrictMono s ∧
      TendstoLocallyUniformly (H ∘ s) h atTop := by
  let F : ℕ → C(X, ℂ) := fun n => ⟨H n, heq.continuous n⟩
  let j := (ContinuousMap.toUniformOnFunIsCompact :
    C(X, ℂ) → X →ᵤ[{K : Set X | IsCompact K}] ℂ)
  let : T2Space (X →ᵤ[{K : Set X | IsCompact K}] ℂ) :=
    UniformOnFun.t2Space_of_covering (eq_univ_iff_forall.mpr fun x =>
      mem_sUnion_of_mem (mem_singleton x) isCompact_singleton)
  have hj : IsUniformEmbedding j := ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact
  have hclosed : IsClosedEmbedding j :=
    ⟨hj.isEmbedding, ((completeSpace_iff_isComplete_range hj.isUniformInducing).mp
      (inferInstance : CompleteSpace C(X, ℂ))).isClosed⟩
  have heq' : Equicontinuous (ContinuousMap.toFun ∘ ((↑) : range F → C(X, ℂ))) := by
    rw [equicontinuous_iff_range]
    have hEq : range (ContinuousMap.toFun ∘ ((↑) : range F → C(X, ℂ))) = range H := by
      rw [range_comp, Subtype.range_coe, ← range_comp]
      rfl
    rw [hEq]
    exact equicontinuous_iff_range.mp heq
  have hcompact : IsCompact (closure (range F)) := by
    apply ArzelaAscoli.isCompact_closure_of_isClosedEmbedding (F := ContinuousMap.toFun)
      (𝔖 := {K : Set X | IsCompact K}) (fun _ hK => hK) hclosed
    · exact fun K _ => heq'.equicontinuousOn K
    · intro _ _ x _
      obtain ⟨B, hB⟩ := hpoint x
      refine ⟨Metric.closedBall 0 B, isCompact_closedBall _ _, ?_⟩
      rintro _ ⟨n, rfl⟩
      exact mem_closedBall_zero_iff.mpr (hB n)
  obtain ⟨h, _, s, hs, hlim⟩ := hcompact.isSeqCompact (fun n => subset_closure (mem_range_self n))
  exact ⟨h, s, hs, ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp hlim⟩

private def Chart.representative (c : Chart u) (h : Surface u → ℂ) (z : ℂ) : ℂ := by
  classical
  exact if hz : z ∈ c.target then h (c.coord.symm ⟨z, hz⟩).val else 0

private theorem Chart.represents_representative (c : Chart u) (h : Surface u → ℂ) :
    Represents c.coord h (c.representative h) :=
  fun z => dite_eq_left z.property

private theorem Chart.convergence (c : Chart u) {H : ℕ → Surface u → ℂ}
    {F : ℕ → ℂ → ℂ} {s : ℕ → ℕ} {h : Surface u → ℂ}
    (hF : ∀ n, Represents c.coord (H n) (F n))
    (hlim : TendstoLocallyUniformly (H ∘ s) h atTop) :
    TendstoLocallyUniformlyOn (F ∘ s) (c.representative h) atTop c.target := by
  have he := hlim.comp (Subtype.val ∘ c.coord.symm)
    (continuous_subtype_val.comp c.coord.symm.continuous)
  apply tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe.mpr
  convert he using 1
  · exact funext fun n => funext fun z => hF (s n) z
  · exact funext (c.represents_representative h)

private theorem Chart.holomorphic_limit (c : Chart u) {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    (hF : ∀ n, UnivalentOn c.target (F n))
    (hlim : TendstoLocallyUniformlyOn F f atTop c.target) : HolomorphicOn c.target f :=
  ⟨Metric.isOpen_ball, fun z hz =>
    (hlim.differentiableOn (Eventually.of_forall fun n =>
      fun v hv => ((hF n).1.2 v hv).differentiableWithinAt) Metric.isOpen_ball z hz).differentiableAt
      (Metric.isOpen_ball.mem_nhds hz)⟩

private theorem omitted_deriv {V : Set ℂ} {F : ℕ → ℂ → ℂ} {a : ℕ → ℂ} {w : ℂ}
    (hw : w ∈ V) (hF : ∀ n, UnivalentOn V (F n))
    (ho : ∀ᶠ n in atTop, a n ∉ F n '' V)
    (ht : Tendsto (fun n => ‖a n - F n w‖) atTop (𝓝 0)) :
    Tendsto (fun n => ‖deriv (F n) w‖) atTop (𝓝 0) := by
  obtain ⟨r, hr, hs⟩ := Metric.isOpen_iff.mp (hF 0).1.1 w hw
  have hb := (ht.mul_const (4 : ℝ)).div_const r
  rw [zero_mul, zero_div] at hb
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hb
  filter_upwards [ho] with n hn
  apply (le_div_iff₀ hr).mpr
  rw [mul_comm _ r, ← div_le_iff₀ (by norm_num : (0 : ℝ) < 4)]
  by_contra! hh
  have hu : UnivalentOn (Metric.ball w r) (F n) :=
    ⟨⟨Metric.isOpen_ball, fun z hz => (hF n).1.2 z (hs hz)⟩, (hF n).2.mono hs⟩
  obtain ⟨z, hz, he⟩ := quarter _ _ _ hr hu (show a n ∈
    Metric.ball (F n w) (r * ‖deriv (F n) w‖ / 4) by rwa [Metric.mem_ball, dist_eq_norm])
  exact hn ⟨z, hs hz, he⟩

private theorem globally_injective [PreconnectedSpace (Surface u)] (hU : IsOpen U)
    (T : PointedTower u) {H : ℕ → Surface u → ℂ} {F : Chart u → ℕ → ℂ → ℂ}
    {h : Surface u → ℂ} {s : ℕ → ℕ} (hs : Tendsto s atTop atTop)
    (heq : ∀ n x y, H n x = H n y ↔ T.endpoint n x = T.endpoint n y)
    (hrep : ∀ c n, Represents c.coord (H n) (F c n))
    (hF : ∀ c n, UnivalentOn c.target (F c n))
    (hl : ∀ v, Tendsto (fun n => H (s n) v) atTop (𝓝 (h v)))
    (c₀ : Chart u) (x₀ : c₀.source)
    (hd₀ : deriv (c₀.representative h) (c₀.coord x₀).val = 1) : Injective h := by
  have ht (c : Chart u) (z : c.target) :
      Tendsto (fun n => F c (s n) z.val) atTop (𝓝 (h (c.coord.symm z).val)) := by
    exact (hl (c.coord.symm z).val).congr' (Eventually.of_forall fun n => (hrep c (s n) z).symm)
  intro x y hxy
  by_contra hne
  let K := {z | h z = h x}
  have step (z : Surface u) :
      ∃ c : Chart u, z ∈ c.source ∧ ((c.source ∩ K).Nonempty → c.source ⊆ K) := by
    obtain ⟨t, htne, htx⟩ : ∃ t, t ≠ z ∧ h t = h x := by
      by_cases hx : x = z
      · subst z
        exact ⟨y, Ne.symm hne, hxy.symm⟩
      exact ⟨x, hx, rfl⟩
    obtain ⟨D, E, v, w, a, b, N, _, hw, htD, hzE, sep⟩ := T.endpoint_separates t z htne
    obtain ⟨_, e, he⟩ := YeChenII.PathSpace.sheet_chart hU E b hw
    let c : Chart u := ⟨E, w, b, hw, e, he⟩
    have ho : ∀ᶠ n in atTop, H (s n) t ∉ F c (s n) '' c.target := by
      filter_upwards [hs.eventually (eventually_ge_atTop N)] with n hn
      rintro ⟨p, hp, hp'⟩
      exact disjoint_left.mp (sep _ hn) (mem_image_of_mem _ htD)
        ⟨_, (c.coord.symm ⟨p, hp⟩).property,
          (heq _ _ _).mp ((hrep c (s n) ⟨p, hp⟩).symm.trans hp')⟩
    refine ⟨c, hzE, ?_⟩
    rintro ⟨u', hu', huK⟩ v' hv'
    let q := c.coord ⟨u', hu'⟩
    let p := c.coord ⟨v', hv'⟩
    have hq : h (c.coord.symm q).val = h x := by
      simpa only [q, Homeomorph.symm_apply_apply] using (show h u' = h x from huK)
    have hzero := ((hl t).sub (ht c q)).norm
    rw [htx, hq, sub_self, norm_zero] at hzero
    have hd := omitted_deriv q.property (fun n => hF c (s n)) ho hzero
    obtain ⟨ρ, hρ, hρ', hp, hq'⟩ := concentric_pair c.disk.radius_pos p.property q.property
    obtain ⟨C, _, hC⟩ := koebeTwoPoint ρ hρ hρ'
    have hle := le_of_tendsto_of_tendsto ((ht c p).sub (ht c q)).norm
      ((hd.const_mul C).mul_const ‖p.val - q.val‖)
      (Eventually.of_forall fun n => (hC _ _ _ c.disk.radius_pos (hF c (s n)) _
        (Metric.ball_subset_closedBall hp) _ (Metric.ball_subset_closedBall hq')).2.2.2)
    rw [mul_zero, zero_mul, hq] at hle
    change h v' = h x
    simpa only [p, Homeomorph.symm_apply_apply] using sub_eq_zero.mp (norm_le_zero_iff.mp hle)
  have he (z : Surface u) : h z = h x :=
    all_of_charts hU (show K.Nonempty from ⟨x, rfl⟩) step z
  apply hd₀.trans_ne one_ne_zero
  have hh : c₀.representative h =ᶠ[𝓝 (c₀.coord x₀).val] fun _ => h x := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (c₀.coord x₀).property] with z hz
    exact (c₀.represents_representative h ⟨z, hz⟩).trans (he _)
  simpa only [deriv_const] using hh.deriv_eq

private theorem limit_openMap (hU : IsOpen U)
    {h : Surface u → ℂ} (hh : ∀ c : Chart u, UnivalentOn c.target (c.representative h)) :
    IsOpenMap h := by
  intro V hV
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨c, hxc⟩ := Chart.exists_mem hU x
  let j : c.target → Surface u := Subtype.val ∘ c.coord.symm
  let W : Set ℂ := Subtype.val '' j ⁻¹' V
  have hW : IsOpen W := (Metric.isOpen_ball : IsOpen c.target).isOpenMap_subtype_val _
    (hV.preimage (continuous_subtype_val.comp c.coord.symm.continuous))
  have hsub : W ⊆ c.target := fun _ ⟨z, _, hz⟩ => hz ▸ z.property
  have him := D12Complex.OpenMapping.image_open_of_nonconstant _ _ c.domain (hh c).1
    (not_constant_on_domain c.domain (hh c).1 (hh c).2) W hW hsub
  have hWV : c.representative h '' W ⊆ h '' V := by
    rintro _ ⟨z, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨j v, hv, (c.represents_representative h v).symm⟩
  refine mem_of_superset (him.mem_nhds ?_) hWV
  let z := c.coord ⟨x, hxc⟩
  have hz : j z = x := congrArg Subtype.val (c.coord.symm_apply_apply _)
  exact ⟨z.val, ⟨z, by rwa [show z ∈ j ⁻¹' V ↔ j z ∈ V from Iff.rfl, hz], rfl⟩,
    (c.represents_representative h z).trans (congrArg h hz)⟩

end Embedding

open YeChenII.Embedding DiskSpec PathSpaceSpec TowerSpec LoopSeparationSpec EmbeddingSpec
  D12Complex.UnivalentHolomorphicInverse in
theorem embedding : embedding_type := by
  classical
  intro U hU hC hO u T
  have hO' : ∃ a b c : S, a ∉ U ∧ b ∉ U ∧ c ∉ U ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
    obtain ⟨a, ha, b, hb, c, hc, hne⟩ := hO
    exact ⟨a, b, c, ha, hb, hc, hne⟩
  obtain ⟨_, hT2, hPath, hSC, _, _, _, _, _, _, _, hCount, hBasis⟩ :=
    YeChenII.PathSpace.surface hU hC hO' u
  let : T2Space (Surface u) := hT2
  let : PathConnectedSpace (Surface u) := hPath
  let : SimplyConnectedSpace (Surface u) := hSC
  let : SecondCountableTopology (Surface u) := hBasis.secondCountableTopology hCount
  let : LocallyCompactSpace (Surface u) := surface_locallyCompact hU
  obtain ⟨c₀, hu, hSheet, h₀⟩ : ∃ c : Chart u, c.point = u ∧
      c.source = sheet (Path.Homotopic.Quotient.refl u) c.disk.carrier ∧ basepoint u ∈ c.source :=
    Chart.at_basepoint hU
  let x₀ : c₀.source := ⟨basepoint u, h₀⟩
  let z₀ := c₀.coord x₀
  choose H hMob hZero hNorm hEq hCoord using normalized_endpoint T c₀ x₀
  choose F hRep hF using fun (c : Chart u) (n : ℕ) => hCoord n c
  have hRep₀ (n : ℕ) : F c₀ n z₀.val = 0 := by
    have h := hRep c₀ n z₀
    rw [c₀.coord.symm_apply_apply] at h
    exact h.trans (hZero n)
  have hDeriv (n : ℕ) : deriv (F c₀ n) z₀.val = 1 := by
    obtain ⟨G, hG, hD⟩ := hNorm n
    have hev : F c₀ n =ᶠ[𝓝 z₀.val] G := by
      filter_upwards [Metric.isOpen_ball.mem_nhds z₀.property] with z hz
      exact (hRep c₀ n ⟨z, hz⟩).trans (hG ⟨z, hz⟩).symm
    exact hev.deriv_eq.trans hD
  obtain ⟨hBounds, hEqui⟩ := globally_controlled hU hRep hF c₀ z₀ hRep₀ hDeriv
  obtain ⟨f, s, hs, hlim⟩ := extract_limit hBounds hEqui
  have hConv (c : Chart u) := c.convergence (hRep c) hlim
  have hHol (c : Chart u) := c.holomorphic_limit (fun n => hF c (s n)) (hConv c)
  have hD : deriv (c₀.representative f) z₀.val = 1 := by
    have ht := ((hConv c₀).deriv (Eventually.of_forall fun n =>
      fun z hz => ((hF c₀ (s n)).1.2 z hz).differentiableWithinAt)
      Metric.isOpen_ball).tendsto_at z₀.property
    have ht' : Tendsto (fun _ : ℕ => (1 : ℂ)) atTop
        (𝓝 (deriv (c₀.representative f) z₀.val)) := by simpa only [comp_apply, hDeriv] using ht
    exact tendsto_nhds_unique ht' tendsto_const_nhds
  have hi : Injective (f : Surface u → ℂ) := globally_injective hU T hs.tendsto_atTop hEq hRep hF
    (fun v => hlim.tendstoLocallyUniformlyOn.tendsto_at (mem_univ v)) c₀ x₀ hD
  have hUlimit (c : Chart u) : UnivalentOn c.target (c.representative f) := by
    refine ⟨hHol c, fun z hz w hw he => ?_⟩
    have he' := (c.represents_representative f ⟨z, hz⟩).symm.trans
      (he.trans (c.represents_representative f ⟨w, hw⟩))
    exact congrArg Subtype.val (c.coord.symm.injective (Subtype.ext (hi he')))
  have ho := limit_openMap hU hUlimit
  have hemb : IsOpenEmbedding (f : Surface u → ℂ) :=
    isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr ⟨f.continuous, hi, ho⟩
  let e := hemb.isEmbedding.toHomeomorph
  have hdom : IsDomain (range f) := ⟨⟨f x₀.val, mem_range_self _⟩,
    hemb.isOpen_range, isPreconnected_range f.continuous⟩
  have hsc : IsSimplyConnected (range f) := e.toHomotopyEquiv.simplyConnectedSpace_iff.mp hSC
  have hf₀ : f (basepoint u) = 0 := by
    have ht := hlim.tendstoLocallyUniformlyOn.tendsto_at (mem_univ (basepoint u))
    have hc : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 (f (basepoint u))) := by
      simpa only [comp_apply, show ∀ n, H n (basepoint u) = 0 from hZero] using ht
    exact tendsto_nhds_unique hc tendsto_const_nhds
  have hu₀ : u ∈ c₀.disk.carrier :=
    (congrArg (fun v : U => v ∈ c₀.disk.carrier) hu).mp c₀.mem_disk
  refine ⟨c₀.disk, c₀.source, c₀.coord, x₀, H, s, range f, e, ⟨_, hu₀, hSheet⟩,
    c₀.endpoint, rfl, hMob, fun n => ⟨hZero n, hNorm n⟩, hs, hdom, hsc, hf₀,
    ⟨_, c₀.represents_representative f, hD⟩, ?_⟩
  intro y D a ha chart hchart
  let c : Chart u := ⟨D, y, a, ha, chart, hchart⟩
  obtain ⟨g, hg, _⟩ := injective_holomorphic_inverse _ _ c.domain (hUlimit c).1 (hUlimit c).2
  exact ⟨F c, c.representative f, g, fun n => ⟨hRep c n, hF c n⟩,
    c.represents_representative f, hUlimit c,
    fun z hz => (hg.2.1.2 z hz).differentiableWithinAt, hg.2.2.2.2.1, hConv c⟩

end YeChenII

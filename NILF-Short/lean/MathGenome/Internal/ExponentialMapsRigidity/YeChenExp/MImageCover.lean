import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MImageCover
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.M171
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.InverseLimit
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MImages
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MRegularLaw
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Cover
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Uniformization
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.M171
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MImageField
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LInitialIso
noncomputable section

open Filter Set Function Metric D12Complex
open scoped Topology

namespace YeChenExp

open Specs.YeChenExp.MImageCover
open Specs.YeChenExp.MImageField (source_image_field_type)
open Specs.YeChenExp.M171 (rescaledIterate_continuation_cover_type)
open Specs.YeChenExp.MMatchData (MatchingHypotheses)
open Specs.YeChenExp.Limits (HolomorphicConvergesOn)
open Specs.YeChenExp.Geometry (PlaneHolomorphicCover)
open private chordal_finite_le_dist from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Normal
open private evenlyCovered_of_sections openEmbedding_basis chart_basis
  locallyPathConnected_of_basis from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Cover
open private holomorphic_rescaled from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MRegularLaw
open private planar_cover_deriv_ne_zero from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Uniformization

/-- A continuous factor between the total spaces of two coverings is a covering
when its target has a simply connected neighborhood basis. -/
private theorem cover_factor {E Y Z : Type} [TopologicalSpace E] [TopologicalSpace Y]
    [TopologicalSpace Z] {g : E → Y} {q : Y → Z}
    (basis : Specs.YeChenExp.Cover.SimplyConnectedBasis Y)
    (hg : Continuous g) (hq : IsCoveringMap q) (hp : IsCoveringMap (q ∘ g))
    [PathConnectedSpace Y] (e₀ : E) :
    Surjective g ∧ IsCoveringMap g := by
  refine ⟨?_, fun y => ?_⟩
  · intro y
    let γ := (PathConnectedSpace.somePath (g e₀) y)
    obtain ⟨η, hη, hη₀⟩ := hp.exists_path_lifts (γ.map hq.continuous) e₀ (by
      simp [γ])
    have he : g ∘ η = γ := hq.eq_of_comp_eq (hg.comp η.continuous) γ.continuous
      hη 0 ((congrArg g hη₀).trans γ.source.symm)
    exact ⟨η 1, (congr_fun he 1).trans γ.target⟩
  · obtain ⟨D, hD, hy, _, hsc⟩ := basis y univ isOpen_univ trivial
    let : SimplyConnectedSpace D := hsc
    let : LocallyPathConnectedSpace Y := locallyPathConnected_of_basis basis
    let : LocallyPathConnectedSpace D := hD.locallyPathConnectedSpace
    apply evenlyCovered_of_sections (IsLocalHomeomorph.of_comp hp.isLocalHomeomorph
      hq.isLocalHomeomorph hg) hD hy
    intro a e he
    let f : C(D, Z) := ⟨q ∘ Subtype.val, hq.continuous.comp continuous_subtype_val⟩
    obtain ⟨s, ⟨hs₀, hps⟩, hsu⟩ :=
      hp.existsUnique_continuousMap_lifts f a e (congrArg q he)
    have hgs : g ∘ s = Subtype.val :=
      hq.eq_of_comp_eq (hg.comp s.continuous) continuous_subtype_val hps a
        ((congrArg g hs₀).trans he)
    exact ⟨s, ⟨hs₀, hgs⟩, fun k hk =>
      hsu k ⟨hk.1, show q ∘ g ∘ k = f from congrArg (q ∘ ·) hk.2⟩⟩

open private source_holomorphic from
  MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MImageLimits
open private locallyUniformly_of_holomorphicConvergesOn locallyUniformly_comp from
  MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LInitialIso

private theorem source_holomorphic_convergence {U : FreeUltrafilter}
    {c : ℂ} {r : ℕ → ℝ} {H : SourceDiskData} {i : ℕ → ℕ} {G : ℂ → ℂ}
    {μ : ℂ → ℂ} {Γ : Set ℂ} {m : ℕ}
    (hist : IsSourceDiskHistory c μ Γ U r m H)
    (h : TendstoLocallyUniformlyOn (fun n => sourceImage c r H n (i n)) G
      (freeFilter U) unitDisk) :
    HolomorphicConvergesOn (freeFilter U) (fun _ => unitDisk) unitDisk
      (fun n => sourceImage c r H n (i n)) G := by
  have : (freeFilter U).NeBot := U.1.neBot
  have hD : IsOpen unitDisk := isOpen_ball
  have ha : ∀ᶠ n in freeFilter U, HolomorphicOn unitDisk (sourceImage c r H n (i n)) := by
    exact hist.2.2.2.1.mono fun n hn => source_holomorphic (i n) (hn.2.2 _ le_rfl)
  have hd := h.differentiableOn
    (ha.mono fun _ hn z hz => (hn.2 z hz).differentiableWithinAt) hD
  exact ⟨⟨hD, fun z hz => (hd z hz).differentiableAt (hD.mem_nhds hz)⟩, ha,
    fun {_} hK hsub => ⟨Eventually.of_forall fun _ => hsub,
      (tendstoLocallyUniformlyOn_iff_forall_isCompact hD).mp h _ hsub hK⟩⟩

/-- Local inversion turns the exact factorization of the source maps into
compact convergence of the rescaled iterates on a target disk. -/
private theorem factor_limit_on_disk {U : FreeUltrafilter} {c : ℂ} {r : ℕ → ℝ}
    {H : SourceDiskData} {i : ℕ → ℕ} {G G₀ : ℂ → ℂ} {Ω Ω₀ : Set ℂ}
    (hG : HolomorphicConvergesOn (freeFilter U) (fun _ => unitDisk) unitDisk
      (fun n => sourceImage c r H n (i n)) G)
    (hG₀ : TendstoLocallyUniformlyOn (fun n => sourceImage c r H n 0) G₀
      (freeFilter U) unitDisk)
    (hcover : PlaneHolomorphicCover unitDisk Ω₀ G₀)
    (hΩ : IsOpen Ω) (hm : MapsTo G unitDisk Ω)
    (hr : ∀ n, 0 < r n) (hi : ∀ᶠ n in freeFilter U, i n < H.q n)
    (hnc : ∃ z ∈ unitDisk, ∃ v ∈ unitDisk, G z ≠ G v) :
    ∃ (z : ℂ) (ρ : ℝ) (A : ℂ → ℂ), 0 < ρ ∧ ball z ρ ⊆ Ω ∧
      (∃ x ∈ ball z ρ, ∃ y ∈ ball z ρ, A x ≠ A y) ∧
      HolomorphicConvergesOn (freeFilter U) (fun _ => univ) (ball z ρ)
        (rescaledIterate c r i) A := by
  have : (freeFilter U).NeBot := U.1.neBot
  have hD : IsOpen unitDisk := isOpen_ball
  have h₀ := (Cover.plane_holomorphic_iff _ _).mp hcover.2.1
  have hGdiff : DifferentiableOn ℂ G unitDisk :=
    fun z hz => (hG.1.2 z hz).differentiableWithinAt
  obtain ⟨a, ha, hda⟩ : ∃ a ∈ unitDisk, deriv G a ≠ 0 := by
    by_contra! h
    obtain ⟨x, hx, y, hy, hxy⟩ := hnc
    exact hxy (hD.is_const_of_deriv_eq_zero isPreconnected_ball hGdiff h hx hy)
  obtain ⟨d, ρ, hd, hρ, hclosed, k, kn, _, hkm, hkR, hka, hkn, hk, _⟩ :=
    regularInverseGermConvergence (freeFilter U) _ _ _ _ a (G ⁻¹' Ω ∩ unitDisk)
      hG ha hda (by
        rw [inter_comm]
        exact hGdiff.continuousOn.isOpen_inter_preimage hD hΩ) ⟨hm ha, ha⟩
  let D := ball (G a) ρ
  let B := closedBall a d
  have hB : B ⊆ unitDisk := hclosed.trans inter_subset_left
  have hkm' : MapsTo k D B := fun _ hx => ball_subset_closedBall (hkm hx)
  have hDΩ : D ⊆ Ω := by
    intro y hy
    have hyp := (hclosed (hkm' hy)).2.1
    rwa [mem_preimage, hkR hy] at hyp
  have hcenter : G a ∈ D := mem_ball_self hρ
  have hkd : deriv k (G a) ≠ 0 := by
    have he : G ∘ k =ᶠ[𝓝 (G a)] id :=
      mem_of_superset (ball_mem_nhds _ hρ) fun y hy => hkR hy
    have hchain := ((hG.1.2 (k (G a)) (hB (hkm' hcenter))).hasDerivAt.comp _
      (hk.1.2 _ hcenter).hasDerivAt).congr_of_eventuallyEq he.symm
    intro hz
    simpa [hz] using hchain.deriv.symm
  have hA : HolomorphicOn D (G₀ ∘ k) :=
    ⟨isOpen_ball, fun z hz => (h₀.2 _ (hB (hkm' hz))).comp z (hk.1.2 z hz)⟩
  have hAd : deriv (G₀ ∘ k) (G a) ≠ 0 := by
    rw [deriv_comp _ (h₀.2 _ (hB (hkm' hcenter))) (hk.1.2 _ hcenter)]
    exact mul_ne_zero (planar_cover_deriv_ne_zero hcover (hB (hkm' hcenter))) hkd
  refine ⟨G a, ρ, G₀ ∘ k, hρ, hDΩ, ?_, hA,
    Eventually.of_forall (holomorphic_rescaled c r i), ?_⟩
  · by_contra! he
    have hev : (G₀ ∘ k) =ᶠ[𝓝 (G a)] fun _ => (G₀ ∘ k) (G a) :=
      mem_of_superset (ball_mem_nhds _ hρ) fun y hy => he y hy _ hcenter
    apply hAd
    exact ((hasDerivAt_const (G a) ((G₀ ∘ k) (G a))).congr_of_eventuallyEq hev).deriv
  · have hcomp := locallyUniformly_comp (show IsOpen D from isOpen_ball) hD
      hcover.2.1.2.1 (fun z hz => (hk.1.2 z hz).continuousAt.continuousWithinAt)
      (fun _ hz => hB (hkm' hz)) hG₀ (locallyUniformly_of_holomorphicConvergesOn hk)
    have hlim : TendstoLocallyUniformlyOn (rescaledIterate c r i) (G₀ ∘ k)
        (freeFilter U) D := by
      apply hcomp.congr_inseparable
      filter_upwards [hi, hkn] with n hn hn' z hz
      exact Inseparable.of_eq ((congrFun
        (sourceImage_factor c r H n (i n) (hr n).ne' hn.le) (kn n z)).trans
          (congrArg (rescaledIterate c r i n) (hn'.2.2.2 hz)))
    exact fun _ hK hKD => ⟨Eventually.of_forall fun _ => subset_univ _,
      (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp (hlim.mono hKD)⟩


open private identity_plane_cover from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.M171

private theorem source_image_cover_by_component
    (hcont : rescaledIterate_continuation_cover_type ∨
      Specs.YeChenExp.MCircleExtension.rescaledIterate_limitCover_contains_component_type)
    (image_field : source_image_field_type) : source_image_cover_type := by
  intro c μ Γ U r m H w h
  have : (freeFilter U).NeBot := U.1.neBot
  obtain ⟨χ, G₀, ω, hχ, hχu, hχ₀, hχ', hω, hL1, hregular, hG₀, hG₀w, _, _, hp, hsc⟩ :=
    image_field c μ Γ U r m H w h
  have hist := h.1
  have hr := hist.2.2.1
  refine ⟨G₀, hG₀, hG₀w, hp, hsc, ?_⟩
  intro i G hi hiq hG hnc
  let R := regularLocus U r μ
  let Ω₀ := connectedComponentIn R w
  let Ω := connectedComponentIn R (G 0)
  change ∃ Q, HolomorphicConvergesOn (freeFilter U) (fun _ => univ) Ω
    (rescaledIterate c r i) Q ∧ PlaneHolomorphicCover Ω Ω₀ Q ∧
    (i =ᶠ[freeFilter U] (fun _ => 0) → Q = id) ∧ EqOn (Q ∘ G) G₀ unitDisk ∧
    PlaneHolomorphicCover unitDisk Ω G ∧
    ∀ T S, BiholomorphicPair unitDisk unitDisk T S →
      EqOn (G ∘ T) G unitDisk → EqOn (G₀ ∘ T) G₀ unitDisk
  have hD : IsOpen unitDisk := isOpen_ball
  have hzero : (0 : ℂ) ∈ unitDisk := mem_ball_self zero_lt_one
  have hGhol := source_holomorphic_convergence hist hG
  have hGc := hGhol.1.2
  have hGcont : ContinuousOn G unitDisk :=
    fun z hz => (hGc z hz).continuousAt.continuousWithinAt
  have hR : G '' unitDisk ⊆ R := (hregular i G hiq ⟨hiq.mono fun _ hn => hn.le, by
    intro K hK hKD ε hε
    have hu := (tendstoLocallyUniformlyOn_iff_forall_isCompact hD).mp hG K hKD hK
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu ε hε] with n hn z hz
    exact (chordal_finite_le_dist _ _).trans_lt (hn z hz)⟩ hnc).1
  have ha : G 0 ∈ R := hR (mem_image_of_mem _ hzero)
  have hm : MapsTo G unitDisk Ω := fun z hz =>
    (isPreconnected_ball.image G hGcont).subset_connectedComponentIn
      (mem_image_of_mem _ hzero) hR (mem_image_of_mem _ hz)
  have hΩ : IsOpen Ω := (isOpen_regularLocus U r μ).connectedComponentIn
  obtain ⟨W, X, Q, hΩW, hq, hreg, hQ, hQid⟩ :
      ∃ (W X : Set ℂ) (Q : ℂ → ℂ), Ω ⊆ W ∧ PlaneHolomorphicCover W X Q ∧
        MapsTo Q Ω R ∧
        HolomorphicConvergesOn (freeFilter U) (fun _ => univ) Ω (rescaledIterate c r i) Q ∧
        (i =ᶠ[freeFilter U] (fun _ => 0) → Q = id) := by
    rcases U.1.em (fun n => i n = 0) with h0 | hpos
    · have hid : rescaledIterate c r i =ᶠ[freeFilter U] fun _ => id := by
        filter_upwards [rescaledIterate_congr c U r i (fun _ => 0) h0] with n hn
        exact hn.trans (rescaledIterate_zero_time c r n (hr.1 n).ne')
      refine ⟨Ω, Ω, id, subset_rfl, identity_plane_cover hΩ,
        fun _ hz => connectedComponentIn_subset R (G 0) hz,
        ⟨⟨hΩ, fun _ _ => differentiableAt_id⟩,
          Eventually.of_forall (holomorphic_rescaled c r i), ?_⟩, fun _ => rfl⟩
      intro K _ _
      refine ⟨Eventually.of_forall fun _ => subset_univ _, ?_⟩
      intro V hV
      filter_upwards [hid] with n hn z _
      rw [hn]
      exact refl_mem_uniformity hV
    have hpositive : ∀ᶠ n in freeFilter U, 0 < i n :=
      hpos.mono fun _ hn => Nat.pos_of_ne_zero hn
    have hnid (P : ℂ → ℂ) (h : i =ᶠ[freeFilter U] (fun _ => 0)) : P = id := by
      obtain ⟨n, hp', he⟩ := (hpositive.and h).exists
      exact (hp'.ne' he).elim
    obtain ⟨a, ρ, A, hρ, hsub, hAnc, hAconv⟩ :=
      factor_limit_on_disk hGhol hG₀ hp hΩ hm hr.1 hiq hnc
    rcases hcont with hc | hc
    · obtain ⟨b, Q, _, _, hQ, hq⟩ :=
        hc c μ Γ U r (G 0) i a ρ A hist.1 hist.2.1 hr ha hi hρ hsub hAnc hAconv
      obtain ⟨hmap, _, _⟩ := hq.2.2.1
      refine ⟨Ω, connectedComponentIn R b, Q, subset_rfl, hq, ?_, hQ, hnid Q⟩
      exact fun _ hz => connectedComponentIn_subset R b (hmap hz)
    · obtain ⟨δ, _, W, Q, _, _, hAW, _, hq, hQ, hmap⟩ :=
        hc c μ Γ U r (G 0) i a ρ A hist.1 hist.2.1 hr ha hi hpositive hρ hsub hAnc hAconv
      refine ⟨W, _, Q, hAW, hq, hmap,
        ⟨⟨hΩ, fun x hx => hQ.1.2 x (hAW hx)⟩, hQ.2.1, ?_⟩, hnid Q⟩
      exact fun _ hK hKA => hQ.2.2 hK (hKA.trans hAW)
  have hcompose : EqOn (Q ∘ G) G₀ unitDisk := by
    have hcomp := locallyUniformly_comp hD hΩ
      (fun z hz => (hQ.1.2 z hz).continuousAt.continuousWithinAt) hGcont hm
      (locallyUniformly_of_holomorphicConvergesOn hQ) hG
    intro z hz
    apply tendsto_nhds_unique _ (hG₀.tendsto_at hz)
    exact (hcomp.tendsto_at hz).congr' (hiq.mono fun n hn =>
      (congrFun (sourceImage_factor c r H n (i n) (hr.1 n).ne' hn.le) z).symm)
  let Y := connectedComponentIn (W ∩ Q ⁻¹' Ω₀) (G 0)
  have hbase : Q (G 0) = w := (hcompose hzero).trans hG₀w
  have hwI : w ∈ Q '' Ω := ⟨G 0, hm hzero, hbase⟩
  have hconn : IsPreconnected Ω := isPreconnected_connectedComponentIn
  have hmap : MapsTo Q Ω Ω₀ := fun _ hz =>
    (hconn.image Q (hq.2.1.2.1.mono hΩW)).subset_connectedComponentIn
      hwI hreg.image_subset (mem_image_of_mem _ hz)
  have hΩY : Ω ⊆ Y := hconn.subset_connectedComponentIn (hm hzero)
    (fun _ hz => ⟨hΩW hz, hmap hz⟩)
  obtain ⟨hpm, hps, hpc⟩ := hp.2.2.1
  obtain ⟨hWX, _, _⟩ := hq.2.2.1
  have hX : Ω₀ ⊆ X := by
    intro x hx
    obtain ⟨z, hz⟩ := hps ⟨x, hx⟩
    have he : Q (G z) = x := (hcompose z.2).trans (congrArg Subtype.val hz)
    rw [← he]
    exact hWX (hΩW (hm z.2))
  have hwR : w ∈ R := hbase ▸ hreg (hm hzero)
  have hqY : PlaneHolomorphicCover Y Ω₀ Q :=
    Cover.holomorphic_cover_component Cover.plane_atlas Cover.plane_atlas hq hp.1
      (isConnected_connectedComponentIn_iff.mpr hwR) hX (hΩW (hm hzero)) (hmap (hm hzero))
  have hY : IsOpen Y := ((Cover.plane_holomorphic_iff Y Q).mp hqY.2.1).1
  have hYc : IsConnected Y :=
    ⟨⟨G 0, hΩY (hm hzero)⟩, isPreconnected_connectedComponentIn⟩
  let : PathConnectedSpace Y := isPathConnected_iff_pathConnectedSpace.mp
    (hY.isConnected_iff_isPathConnected.mp hYc)
  have hmY : MapsTo G unitDisk Y := fun _ hz => hΩY (hm hz)
  obtain ⟨hqm, _, hqc⟩ := hqY.2.2.1
  let g := hmY.restrict G unitDisk Y
  let q := hqm.restrict Q Y Ω₀
  have hcomm : q ∘ g = hpm.restrict G₀ unitDisk Ω₀ :=
    funext fun x => Subtype.ext (hcompose x.2)
  have hgc : Continuous g :=
    (continuousOn_iff_continuous_domRestrict.mp hGcont).subtype_mk _
  have hYbasis := openEmbedding_basis hY.isOpenEmbedding_subtypeVal (chart_basis Cover.plane_atlas)
  obtain ⟨hsurj, hcov⟩ := cover_factor hYbasis hgc hqc (hcomm.symm ▸ hpc) ⟨0, hzero⟩
  have hGcov : PlaneHolomorphicCover unitDisk Y G := by
    refine Cover.plane_cover_of_noncritical hY ⟨hGhol.1, ?_⟩ hmY hsurj hcov
    intro z hz hd
    have he : Q ∘ G =ᶠ[𝓝 z] G₀ := mem_of_superset (hD.mem_nhds hz) fun x hx => hcompose hx
    have hchain := HasDerivAt.congr_of_eventuallyEq
      ((hQ.1.2 _ (hm hz)).hasDerivAt.comp z (hGc z hz).hasDerivAt) he.symm
    exact planar_cover_deriv_ne_zero hp hz (by simpa [hd] using hchain.deriv)
  have hEq : Y = Ω := by
    refine Subset.antisymm ?_ hΩY
    intro y hy
    obtain ⟨z, hz⟩ := hsurj ⟨y, hy⟩
    have he : G z = y := congrArg Subtype.val hz
    rw [← he]
    exact hm z.2
  rw [hEq] at hqY hGcov
  have hdeck : ∀ T S, BiholomorphicPair unitDisk unitDisk T S →
      EqOn (G ∘ T) G unitDisk → EqOn (G₀ ∘ T) G₀ unitDisk := by
    intro T S hTS he z hz
    exact ((hcompose (hTS.2.2.1 hz)).symm.trans (congrArg Q (he hz))).trans (hcompose hz)
  exact ⟨Q, hQ, hqY, hQid, hcompose, hGcov, hdeck⟩

/-- The source-image covering, conditional on field transport and continuation. -/
theorem source_image_cover_conditional (continuation : rescaledIterate_continuation_cover_type)
    (image_field : source_image_field_type) : source_image_cover_type :=
  source_image_cover_by_component (Or.inl continuation) image_field

end YeChenExp

theorem _root_.«YeChenExp».«source_image_cover» : _root_.«Specs».«YeChenExp».«MImageCover».«source_image_cover_type» :=
  YeChenExp.source_image_cover_by_component
    (Or.inr YeChenExp.rescaledIterate_limitCover_contains_component)
    YeChenExp.source_image_field

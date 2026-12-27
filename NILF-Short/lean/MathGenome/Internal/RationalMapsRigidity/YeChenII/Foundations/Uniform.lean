import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Radius
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Uniform
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Embedding
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Planar
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.CompactConvergence
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch23.MeromorphicLittlePicard
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch15.CompatibleExhaustion
import Batteries.Tactic.OpenPrivate

noncomputable section

open Set Function Filter
open scoped Topology

namespace YeChenII
namespace Uniform

open DiskSpec (S unitDisk)
open PathSpaceSpec EmbeddingSpec LoopSeparationSpec CoverdefsSpec
open private degree_one_of_injOn
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.CompactConvergence
open private eqOn_holomorphic
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Lift

private def transported {U : Set S} {u : U} {Ω : Set ℂ}
    (h : Surface u ≃ₜ Ω) (z : ℂ) : S := by
  classical
  exact if hz : z ∈ Ω then (projection (h.symm ⟨z, hz⟩)).val else u.val

private theorem transported_apply {U : Set S} {u : U} {Ω : Set ℂ}
    (h : Surface u ≃ₜ Ω) (z : Ω) :
    transported h z.val = (projection (h.symm z)).val := by
  simp [transported, z.property]

private theorem sheet_transport {U : Set S} {u y : U} {Ω : Set ℂ}
    (hU : IsOpen U) (hΩ : IsOpen Ω) (h : Surface u ≃ₜ Ω)
    (T : TowerSpec.PointedTower u) (hT : ∀ x, (T.projectionToBase 0 x).val = x.val)
    (D : CoordinateDisk U) (a : Path.Homotopic.Quotient u y) (hy : y ∈ D.carrier)
    (e : sheet a D.carrier ≃ₜ Metric.ball D.center D.radius)
    (he : EndpointChart D (sheet a D.carrier) e)
    (f g : ℂ → ℂ) (hf : Represents e (fun x => (h x).val) f)
    (hg : DifferentiableOn ℂ g (f '' Metric.ball D.center D.radius))
    (hgf : LeftInvOn g f (Metric.ball D.center D.radius))
    {t : ℂ} (ht : t ∈ Ω) (hts : h.symm ⟨t, ht⟩ ∈ sheet a D.carrier) :
    D12Complex.PlaneSphereHolomorphicAt (transported h) t ∧
    ∃ (W : Set ℂ) (Z : Set S) (k : S → ℂ),
      IsOpen W ∧ IsOpen Z ∧ t ∈ W ∧ transported h t ∈ Z ∧ W ⊆ Ω ∧ Z ⊆ U ∧
      MapsTo (transported h) W Z ∧ MapsTo k Z W ∧
      LeftInvOn k (transported h) W ∧ RightInvOn k (transported h) Z ∧
      DiskSpec.SpherePlaneHolomorphicOn Z k := by
  let B := Metric.ball D.center D.radius
  obtain ⟨F, hF, hFE⟩ := T.endpoint_holomorphic 0 D a hy e he
  have hproj (x : Surface u) : (projection x).val = (T.endpoint 0 x).val :=
    (congrArg Subtype.val (congrFun (T.endpoint_over_base 0) x)).symm.trans (hT _)
  let W := Subtype.val '' (h.symm ⁻¹' sheet a D.carrier)
  have hW : IsOpen W := hΩ.isOpenMap_subtype_val _
    ((YeChenII.PathSpace.sheet_chart hU D a hy).1.preimage h.symm.continuous)
  have hWt : t ∈ W := ⟨⟨t, ht⟩, hts, rfl⟩
  have hWΩ : W ⊆ Ω := by
    rintro _ ⟨v, _, rfl⟩
    exact v.property
  have hc (v : ℂ) (hv : v ∈ W) :
      v ∈ f '' B ∧ g v ∈ B ∧ transported h v = F (g v) := by
    obtain ⟨x, hx, rfl⟩ := hv
    let z : B := e ⟨h.symm x, hx⟩
    have hfz : f z.val = x.val := by
      rw [hf z]
      dsimp only [z]
      rw [e.symm_apply_apply, h.apply_symm_apply]
    have hgz : g x.val = z.val := (congrArg g hfz.symm).trans (hgf z.property)
    refine ⟨⟨z.val, z.property, hfz⟩, ?_⟩
    rw [hgz, transported_apply, hproj, hFE z]
    exact ⟨z.property, by simp only [z, Homeomorph.symm_apply_apply]⟩
  have hgW : DiskSpec.HolomorphicOn W g := by
    have hs : W ⊆ f '' B := fun v hv => (hc v hv).1
    exact ⟨hW, fun v hv => (hg.mono hs v hv).differentiableAt (hW.mem_nhds hv)⟩
  have hcomp := Germs.holomorphic_comp (M := .plane) (N := .plane) (P := .sphere)
    (U := W) (V := B) (f := g) (g := F) hgW hF (fun v hv => (hc v hv).2.1)
  have hq : DiskSpec.PlaneSphereHolomorphicOn W (transported h) :=
    (Germs.holomorphic_iff (M := .plane) (N := .sphere) W (transported h)).mpr
      ⟨hW, fun _ hv => eqOn_holomorphic (A := .plane) (E := .sphere) (g := transported h)
        hcomp hW (fun v hv => (hc v hv).2.2) hv⟩
  have hi : InjOn (transported h) W := by
    rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩ heq
    rw [transported_apply, transported_apply, hproj, hproj] at heq
    exact congrArg Subtype.val (h.symm.injective
      (T.endpoint_injOn_sheet 0 D a hy hv hw (Subtype.ext heq)))
  have hd := degree_one_of_injOn (M := .plane) (N := .sphere) hq hi hWt
  obtain ⟨X, Z, k, htX, htZ, hXW, hX, hZ, hxz, hzx, hl, hr⟩ :=
    Germs.local_inverse (M := .plane) (N := .sphere) hq hWt hd
  refine ⟨hq.2 t hWt, X, Z, k, hX.1, hZ.1, htX, htZ, hXW.trans hWΩ, ?_,
    hxz, hzx, hl, hr, hZ⟩
  intro p hp
  have hp' : k p ∈ Ω := hWΩ (hXW (hzx hp))
  have heq : transported h (k p) = _ := transported_apply h ⟨k p, hp'⟩
  rw [← hr hp, heq]
  exact (projection (h.symm ⟨k p, hp'⟩)).property

open private inverse_pair_cover from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Radius

private theorem biholomorphic_cover {A B : Set ℂ} {f g : ℂ → ℂ}
    (h : D12Complex.BiholomorphicPair A B f g) :
    LiftSpec.HolomorphicCover (E := .plane) (B := .plane) A B f := by
  exact inverse_pair_cover (M := .plane) (N := .plane)
    h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2

open private exists_other_mem_open from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Embedding

private theorem cover_domain {U : Set S} (hU : IsOpen U) (hC : IsConnected U)
    (hO : OmitsThree U) (u : U) :
    ∃ p : ℂ → S, CoverdefsSpec.IsPlaneSphereHolomorphicCover unitDisk U p ∧ p 0 = u.val := by
  obtain ⟨T, hT, _⟩ := YeChenII.tower_with_compatible_endpoints hU hC hO u
  obtain ⟨_, _, _, _, _, _, Ω, h, _, _, _, _, _, _, hΩ, hsc, h0, _, hcharts⟩ :=
    YeChenII.embedding hU hC hO u T
  let q := transported h
  have hcharts' (t : ℂ) (ht : t ∈ Ω) :
      D12Complex.PlaneSphereHolomorphicAt q t ∧
      ∃ (W : Set ℂ) (Z : Set S) (k : S → ℂ),
        IsOpen W ∧ IsOpen Z ∧ t ∈ W ∧ q t ∈ Z ∧ W ⊆ Ω ∧ Z ⊆ U ∧
        MapsTo q W Z ∧ MapsTo k Z W ∧ LeftInvOn k q W ∧ RightInvOn k q Z ∧
        DiskSpec.SpherePlaneHolomorphicOn Z k := by
    obtain ⟨c, hc⟩ := Embedding.Chart.exists_mem (u := u) hU (h.symm ⟨t, ht⟩)
    obtain ⟨_, f, g, _, hf, _, hgh, hgf, _⟩ :=
      hcharts c.disk c.path c.mem_disk c.coord c.endpoint
    exact sheet_transport hU hΩ.2.1 h T hT c.disk c.path c.mem_disk c.coord c.endpoint
      f g hf hgh hgf ht hc
  have hO' : ∃ a b c : S, a ∉ U ∧ b ∉ U ∧ c ∉ U ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := hO
    exact ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩
  have hp := (YeChenII.PathSpace.surface hU hC hO' u).1
  have hm : MapsTo q Ω U := by
    intro z hz
    change transported h ((⟨z, hz⟩ : Ω).val) ∈ U
    rw [transported_apply]
    exact (projection (h.symm ⟨z, hz⟩)).property
  have hcov : LiftSpec.HolomorphicCover (E := .plane) (B := .sphere) Ω U q := by
    have he : (fun z : Ω => (⟨q z, hm z.property⟩ : U)) = projection ∘ h.symm :=
      funext fun z => Subtype.ext (transported_apply h z)
    refine ⟨⟨hΩ.2.1, fun t ht => (hcharts' t ht).1⟩, hU, ⟨hm, ?_⟩,
      fun t ht => (hcharts' t ht).2⟩
    rw [he]
    exact ⟨hp.1.comp h.symm.surjective, hp.2.comp_homeomorph h.symm⟩
  have hzero : (0 : ℂ) ∈ Ω := h0 ▸ (h (basepoint u)).property
  have hq0 : q 0 = u.val := by
    have he : (⟨0, hzero⟩ : Ω) = h (basepoint u) := Subtype.ext h0.symm
    change transported h ((⟨0, hzero⟩ : Ω).val) = _
    rw [transported_apply, he, h.symm_apply_apply]
    rfl
  have hproper : Ω ≠ univ := by
    intro hall
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := hO
    have ho (v : S) (hv : v ∉ U) (z : ℂ) : q z ≠ v :=
      fun he => hv (he ▸ hm (hall.symm ▸ mem_univ z))
    have hh : DiskSpec.PlaneSphereHolomorphicOn univ q := hall ▸ hcov.1
    obtain ⟨v, hv⟩ := D12Complex.MeromorphicLittlePicard.sphere_little_picard
      q a b c hh hab hac hbc (ho a ha) (ho b hb) (ho c hc)
    obtain ⟨W, _, k, hW, _, h0W, _, _, _, _, _, hl, _, _⟩ := (hcharts' 0 hzero).2
    obtain ⟨w, hw, hne⟩ := exists_other_mem_open hW h0W
    apply hne
    calc
      w = k (q w) := (hl hw).symm
      _ = k (q 0) := congrArg k ((hv w).trans (hv 0).symm)
      _ = 0 := hl h0W
  obtain ⟨F, G, hFG, _, hG0, _, _⟩ :=
    YeChenII.normalized_riemann_pair Ω hΩ hsc hproper 0 hzero
  have hG := biholomorphic_cover
    (show D12Complex.BiholomorphicPair unitDisk Ω G F from
      ⟨hFG.2.1, hFG.1, hFG.2.2.2.1, hFG.2.2.1, hFG.2.2.2.2.2, hFG.2.2.2.2.1⟩)
  exact ⟨q ∘ G, Lift.holomorphic_cover_comp hG hcov, (congrArg q hG0).trans hq0⟩

end Uniform

theorem exists_pointed_disk_cover : UniformSpec.exists_pointed_disk_cover_type := by
  intro U hU hC hO x hx
  obtain ⟨p, hp, h0⟩ := Uniform.cover_domain hU hC hO ⟨x, hx⟩
  exact ⟨p, hx, (hC.2.connectedComponentIn hx).symm ▸ hp, h0⟩

theorem isHyperbolic_of_omitsThree : UniformSpec.isHyperbolic_of_omitsThree_type := by
  intro U hU hO
  let : LocallyConnectedSpace DiskSpec.S := D12Complex.Ch15.sphere_locallyConnected
  refine ⟨hU, fun x hx => ?_⟩
  let V := connectedComponentIn U x
  have hxV : x ∈ V := mem_connectedComponentIn hx
  have hVO : LoopSeparationSpec.OmitsThree V := by
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := hO
    exact ⟨a, fun h => ha (connectedComponentIn_subset U x h),
      b, fun h => hb (connectedComponentIn_subset U x h),
      c, fun h => hc (connectedComponentIn_subset U x h), hab, hac, hbc⟩
  obtain ⟨p, hp, h0⟩ := Uniform.cover_domain (U := V) hU.connectedComponentIn
    (isConnected_connectedComponentIn_iff.mpr hx) hVO ⟨x, hxV⟩
  exact ⟨p, hx, hp, h0⟩

end YeChenII

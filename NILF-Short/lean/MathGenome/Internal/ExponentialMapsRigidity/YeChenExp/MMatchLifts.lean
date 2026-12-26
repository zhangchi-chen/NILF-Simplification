import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MMatchLifts
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.M153
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MImageCover
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MTimeSum
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Cover
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MAutomorphism
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MRegularLaw
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch06.DiskAutomorphisms

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.M153
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MImageCover
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Disk
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.FieldLaws
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MImageField
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MImageLimits
noncomputable section

open Filter Set Function Metric
open scoped Topology Uniformity
open Specs.YeChenExp
open Specs.YeChenExp.Base (unitDisk)
open Specs.YeChenExp.Geometry (PlaneHolomorphicCover)
open Specs.YeChenExp.LAut (Aut toPlaneMap)
open Specs.YeChenExp.Limits (freeFilter HolomorphicConvergesOn)
open Specs.YeChenExp.MDeckCyclic (deckGroup)
open Specs.YeChenExp.MMatchLifts
open Specs.YeChenExp.MRegular (regularLocus regularField)
open Specs.YeChenExp.Scales (IsScale rescaledIterate)

namespace YeChenExp

open YeChenExp.Cover YeChenExp.MAutomorphism

local notation "Iterate" => Specs.YeChenExp.Scales.rescaledIterate

private theorem disk_open : IsOpen unitDisk := isOpen_ball

private theorem disk_zero : (0 : ℂ) ∈ unitDisk := mem_ball_self zero_lt_one

open private source_holomorphic_convergence from
  MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MImageCover
open private normalized_source_field image_field_of_limit from
  MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MImageField
open private holomorphic_rescaled from
  MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MRegularLaw
open private pair_deriv_mul from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Disk

private theorem locally_uniform_eval {l : Filter ℕ} {D : Set ℂ}
    {f : ℕ → ℂ → ℂ} {F : ℂ → ℂ} (hD : IsOpen D)
    (h : TendstoLocallyUniformlyOn f F l D) {x : ℂ} (hx : x ∈ D)
    (hF : ContinuousAt F x) :
    Tendsto (fun p : ℕ × ℂ => f p.1 p.2) (l ×ˢ 𝓝 x) (𝓝 (F x)) := by
  exact (hF.tendsto.comp tendsto_snd).congr_uniformity
    (hD.tendstoLocallyUniformlyOn_iff_forall_tendsto.mp h x hx)

private theorem matching_limit_at
    {c μ Γ U r m H w G k T}
    (hh : MMatchData.MatchingHypotheses c μ Γ U r m H w)
    (hlim : TendstoLocallyUniformlyOn (fun n => sourceImage c r H n 0) G
      (freeFilter U) unitDisk)
    (hm : IsMatchingLift c μ U r H w G k T) {z : ℂ} (hz : z ∈ unitDisk) :
    Tendsto (fun p : ℕ × ℂ => Iterate c r k p.1 p.2)
      (freeFilter U ×ˢ 𝓝 (G (toPlaneMap T z))) (𝓝 (G z)) ∧
    deriv (G ∘ toPlaneMap T) z ≠ 0 ∧
    ∃ δ > 0, ball (G (toPlaneMap T z)) δ ⊆ G '' unitDisk := by
  let _ : NeBot (freeFilter U) := U.1.neBot
  have ht := YeChenExp.Aut.biholomorphicPair disk_open T
  have htz := YeChenExp.Aut.mapsTo T hz
  obtain ⟨F, hF, _, hd⟩ := (source_image_limits c μ Γ U r m H hh.1).1
  have he : G =ᶠ[𝓝 (toPlaneMap T z)] F :=
    eventually_of_mem (disk_open.mem_nhds htz) fun _ hx =>
      tendsto_nhds_unique (hlim.tendsto_at hx) (hF.tendsto_at hx)
  have hg := (source_holomorphic_convergence (i := fun _ => 0) hh.1 hlim).1
  have hder : deriv (G ∘ toPlaneMap T) z ≠ 0 := by
    rw [deriv_comp z (hg.2 _ htz) (ht.1.2 _ hz), he.deriv_eq]
    refine mul_ne_zero (hd _ htz).2 fun h => ?_
    simpa [h] using pair_deriv_mul ht hz
  have hu := source_holomorphic_convergence (i := k) hh.1 hm.2.2.1
  obtain ⟨d, δ, _, hδ, hsub, J, Jn, _, hJ, hR, hJz, hn, hconv, _⟩ :=
    regularInverseGermConvergence (freeFilter U) _ _ _ _ z unitDisk
      hu hz hder disk_open hz
  refine ⟨?_, hder, δ, hδ, fun y hy =>
    ⟨toPlaneMap T (J y), YeChenExp.Aut.mapsTo T (hsub (ball_subset_closedBall (hJ hy))).1,
      hR hy⟩⟩
  have hl : TendstoLocallyUniformlyOn Jn J (freeFilter U) (ball ((G ∘ toPlaneMap T) z) δ) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact hconv.1.1).mpr
      (fun _ hs hc => (hconv.2.2 hc hs).2)
  have hj := locally_uniform_eval hconv.1.1 hl (mem_ball_self hδ)
    (hconv.1.2 _ (mem_ball_self hδ)).continuousAt
  rw [hJz] at hj
  have hv := locally_uniform_eval disk_open hlim hz (hg.2 _ hz).continuousAt
  apply (hv.comp (tendsto_fst.prodMk hj)).congr'
  have htgt : Tendsto Prod.snd (freeFilter U ×ˢ 𝓝 ((G ∘ toPlaneMap T) z))
      (𝓝 ((G ∘ toPlaneMap T) z)) := tendsto_snd
  have hf : Tendsto Prod.fst (freeFilter U ×ˢ 𝓝 ((G ∘ toPlaneMap T) z))
      (freeFilter U) := tendsto_fst
  filter_upwards [hf.eventually hn, hf.eventually hm.2.1,
    htgt.eventually (ball_mem_nhds _ hδ)] with p hp hq hy
  have e := congrFun (sourceImage_factor c r H p.1 (k p.1)
    (hh.1.2.2.1.1 p.1).ne' hq.le) (Jn p.1 p.2)
  exact e.trans (congrArg (Iterate c r k p.1) (hp.2.2.2 hy))

private theorem disk_deck_of_fiber {G : ℂ → ℂ} {V : Set ℂ}
    (hc : PlaneHolomorphicCover unitDisk V G) (hs : IsSimplyConnected unitDisk)
    {x y : ℂ} (hx : x ∈ unitDisk) (hy : y ∈ unitDisk) (hxy : G x = G y) :
    ∃ T ∈ deckGroup G, toPlaneMap T x = y := by
  obtain ⟨g, k, hg, hk, hgm, hkm, hxy', _, hleft, hright, heq, _, _⟩ :=
    pointed_cover_equivalence plane_atlas plane_atlas plane_atlas hs hs hc hc hx hy hxy
  have hp : D12Complex.BiholomorphicPair unitDisk unitDisk g k :=
    ⟨(plane_holomorphic_iff _ _).1 hg, (plane_holomorphic_iff _ _).1 hk,
      hgm, hkm, hleft, hright⟩
  refine ⟨YeChenExp.Aut.ofPair hp, ?_, ?_⟩
  · intro z
    rw [YeChenExp.Aut.ofPair_apply]
    exact heq z.2
  · exact (YeChenExp.Aut.toPlaneMap_apply_of_mem _ hx).trans hxy'

private theorem injective_of_trivial_deck {G : ℂ → ℂ} {V : Set ℂ}
    (hc : PlaneHolomorphicCover unitDisk V G) (hs : IsSimplyConnected unitDisk)
    (hΔ : deckGroup G = ⊥) : InjOn G unitDisk := by
  intro x hx y hy hxy
  obtain ⟨T, hT, hTy⟩ := disk_deck_of_fiber hc hs hx hy hxy
  rw [hΔ, Subgroup.mem_bot] at hT
  subst T
  exact (YeChenExp.Aut.one_apply hx).symm.trans hTy

private theorem deck_fixes_center {G : ℂ → ℂ} {V : Set ℂ}
    (hc : PlaneHolomorphicCover unitDisk V G) (hs : IsSimplyConnected unitDisk)
    {T : Aut unitDisk} (hT : T ∈ deckGroup G) (h0 : toPlaneMap T 0 = 0) : T = 1 := by
  have hpair := YeChenExp.Aut.biholomorphicPair disk_open T
  have heq : EqOn (G ∘ toPlaneMap T) G unitDisk := by
    intro z hz
    exact (congrArg G (YeChenExp.Aut.toPlaneMap_apply_of_mem T hz)).trans (hT ⟨z, hz⟩)
  apply (YeChenExp.Aut.ext_iff T 1).2
  have hl := lift_unique hc hs.isPathConnected.isConnected.isPreconnected
    (fun z hz => (hpair.1.2 z hz).continuousAt.continuousWithinAt)
    hpair.2.2.1 continuousOn_id (mapsTo_id _) heq (fun _ _ => rfl) disk_zero h0
  exact hl.trans (fun _ hz => (YeChenExp.Aut.one_apply hz).symm)

private theorem axis_of_conjugation {G : ℂ → ℂ} {D T : Aut unitDisk}
    {p q : ℂ → ℂ} {a : ℝ} (hΔ : deckGroup G = Subgroup.zpowers D)
    (hp : D12Complex.BiholomorphicPair unitDisk D12Complex.upperHalfPlane p q)
    (ha : 0 < a) (ha' : a ≠ 1)
    (hD : EqOn (p ∘ toPlaneMap D) (fun z => (a : ℂ) * p z) unitDisk)
    (hconj : ∀ d ∈ deckGroup G, T⁻¹ * d * T ∈ deckGroup G) :
    (T⁻¹ * D * T = D ∨ T⁻¹ * D * T = D⁻¹) ∧
      ((∃ b : ℝ, 0 < b ∧ EqOn (p ∘ toPlaneMap T) (fun z => (b : ℂ) * p z) unitDisk) ∨
       (∃ b : ℝ, 0 < b ∧ EqOn (p ∘ toPlaneMap T) (fun z => -(b : ℂ) / p z) unitDisk)) := by
  obtain ⟨E, _, _, hE⟩ := chart_conjugacy hp
  have hD' := (hE D (fun z => (a : ℂ) * z)).1 hD
  have hh (d : Aut D12Complex.upperHalfPlane) (hd : d ∈ Subgroup.zpowers (E D)) :
      (E T)⁻¹ * d * E T ∈ Subgroup.zpowers (E D) := by
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hd
    have hm := hconj (D ^ n) (hΔ.symm ▸ Subgroup.zpow_mem_zpowers D n)
    rw [hΔ] at hm
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hm
    exact Subgroup.mem_zpowers_iff.mpr ⟨m, by simpa using congrArg E hm⟩
  obtain ⟨haxis, hgenerator⟩ := hyperbolic_cyclic_normalizer (E D) (E T) a ha ha' hD' hh
  refine ⟨hgenerator.imp (fun h => E.injective (by simpa using h))
    (fun h => E.injective (by simpa using h)), ?_⟩
  rcases (axis_endpoint_stabilizer (E T)).1 haxis with ⟨b, hb, he⟩ | ⟨b, hb, he⟩
  · exact Or.inl ⟨b, hb, (hE T _).2 he⟩
  · exact Or.inr ⟨b, hb, (hE T _).2 he⟩

/-- A matching lift fixing the center yields an involution germ at the
terminal mark. The rescaled iterates at twice its lag converge to the identity. -/
private theorem center_fixing_rotation_and_doubled_limit
    {c : ℂ} {μ : ℂ → ℂ} {Γ : Set ℂ} {U : Limits.FreeUltrafilter} {r : ℕ → ℝ}
    {m : ℕ} {H : SourceDiskData} {w : ℂ} {G₀ : ℂ → ℂ}
    (hh : MMatchData.MatchingHypotheses c μ Γ U r m H w)
    (hlim : TendstoLocallyUniformlyOn (fun n => sourceImage c r H n 0)
      G₀ (freeFilter U) unitDisk)
    (hw : G₀ 0 = w)
    {k : ℕ → ℕ} {T : Aut unitDisk}
    (hM : IsMatchingLift c μ U r H w G₀ k T) (hz : toPlaneMap T 0 = 0) :
    (T = 1 ∨ EqOn (toPlaneMap T) (fun z => -z) unitDisk) ∧
    ∃ δ : ℝ, 0 < δ ∧
      Limits.HolomorphicConvergesOn (freeFilter U) (fun _ => ball w δ) (ball w δ)
        (Scales.rescaledIterate c r (fun n => k n + k n)) id := by
  have hj {z : ℂ} (ha : z ∈ unitDisk) := matching_limit_at hh hlim hM ha
  obtain ⟨_, hder, δ, hδ, hball⟩ := hj disk_zero
  rw [hz, hw] at hball
  have hnc : ∃ x ∈ unitDisk, ∃ y ∈ unitDisk,
      (G₀ ∘ toPlaneMap T) x ≠ (G₀ ∘ toPlaneMap T) y := by
    by_contra! h
    have he : G₀ ∘ toPlaneMap T =ᶠ[𝓝 0] fun _ => (G₀ ∘ toPlaneMap T) 0 :=
      eventually_of_mem (disk_open.mem_nhds disk_zero) fun x hx => h x hx 0 disk_zero
    exact hder (by simpa using he.deriv_eq)
  have ht := YeChenExp.Aut.biholomorphicPair disk_open T
  have hg := (source_holomorphic_convergence (i := fun _ => 0) hh.1 hlim).1
  obtain ⟨χ, ω, _, hχ, _, hχd, hω, hf⟩ := normalized_source_field hh hlim hg
  have hfield := image_field_of_limit hh.1 hχ hω hf
  have hGnc : ∃ x ∈ unitDisk, ∃ y ∈ unitDisk, G₀ x ≠ G₀ y := by
    obtain ⟨x, hx, y, hy, he⟩ := hnc
    exact ⟨_, ht.2.2.1 hx, _, ht.2.2.1 hy, he⟩
  have hχ0 : Field.pullback χ (fun _ => ω) 0 = ω := by simp [Field.pullback, hχd]
  have h0 := ((hfield (fun _ => 0) G₀ hlim hGnc).2 disk_zero).trans hχ0
  have hk := ((hfield k _ hM.2.2.1 hnc).2 disk_zero).trans hχ0
  have hpb := (pullback_comp unitDisk unitDisk (toPlaneMap T) G₀
    (regularField U r μ) ht.1 hg ht.2.2.1 disk_zero).symm.trans hk
  obtain ⟨u, hu, he⟩ := D12Complex.DiskAutomorphisms.rotation_of_pair_fix_zero ht hz
  have hd : HasDerivAt (toPlaneMap T) u 0 :=
    ((hasDerivAt_id (0 : ℂ)).const_mul u).congr_of_eventuallyEq
      (eventually_of_mem (disk_open.mem_nhds disk_zero) fun z h => he h)
      |>.congr_deriv (mul_one u)
  change Field.pullback G₀ (regularField U r μ) (toPlaneMap T 0) *
    (starRingEnd ℂ (deriv (toPlaneMap T) 0) / deriv (toPlaneMap T) 0) = ω at hpb
  rw [hz, h0, hd.deriv] at hpb
  have hω0 : ω ≠ 0 := fun h => by simp [h] at hω
  have hu0 : u ≠ 0 := fun h => by simp [h] at hu
  have hre := (div_eq_iff hu0).mp (mul_left_cancel₀ hω0 (hpb.trans (mul_one _).symm))
  have hre' : starRingEnd ℂ u = u := hre.trans (one_mul _)
  have huu : u * u = 1 := by simpa [hre', hu] using Complex.mul_conj' u
  have hrotation : T = 1 ∨ EqOn (toPlaneMap T) (fun z => -z) unitDisk := by
    have hroots : (u - 1) * (u + 1) = 0 := by
      linear_combination huu
    rcases mul_eq_zero.mp hroots with hp | hm
    · have happ := sub_eq_zero.mp hp
      exact Or.inl ((Aut.ext_iff T 1).mpr fun z hz' => by
        simpa only [happ, one_mul, Aut.one_apply hz'] using he hz')
    · have happ : u = -1 := eq_neg_of_add_eq_zero_left hm
      exact Or.inr fun z hz' => by simpa only [happ, neg_one_mul] using he hz'
  have htwice : TendstoLocallyUniformlyOn (Iterate c r (fun n => k n + k n))
      id (freeFilter U) (ball w δ) := by
    apply isOpen_ball.tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hball hy
    have htx := YeChenExp.Aut.mapsTo T hx
    have hxx : toPlaneMap T (toPlaneMap T x) = x := by
      change YeChenExp.Aut.toPlaneMap T (YeChenExp.Aut.toPlaneMap T x) = x
      rw [he htx, he hx]
      change u * (u * x) = x
      rw [← mul_assoc, huu, one_mul]
    have hin := (hj htx).1
    rw [hxx] at hin
    have hout := (hj hx).1.comp (tendsto_fst.prodMk hin)
    have hright : Tendsto (fun p : ℕ × ℂ => Iterate c r (fun n => k n + k n) p.1 p.2)
        (freeFilter U ×ˢ 𝓝 (G₀ x)) (𝓝 (G₀ x)) :=
      hout.congr fun p => (congrFun (rescaledIterate_add c r k k p.1
        (hh.1.2.2.1.1 p.1).ne') p.2).symm
    have hleft : Tendsto Prod.snd (freeFilter U ×ˢ 𝓝 (G₀ x)) (𝓝 (G₀ x)) := tendsto_snd
    exact (hleft.prodMk_nhds hright).mono_right (nhds_le_uniformity _)
  refine ⟨hrotation, δ, hδ, ⟨isOpen_ball, fun _ _ => differentiableAt_id⟩,
    Eventually.of_forall fun n => ⟨isOpen_ball, fun z _ =>
      (holomorphic_rescaled c r (fun i => k i + k i) n).2 z (mem_univ z)⟩, ?_⟩
  exact fun _ hK hsub => ⟨Eventually.of_forall fun _ => hsub,
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp
      (htwice.mono hsub)⟩

private theorem matching_via_terminal
    (h153 : M153.countability_and_exclusion_of_identity_limits_type)
    (hterm : MImageCover.source_image_cover_type ∨ MImageField.source_image_field_type) :
    source_matching_lifts_type := by
  intro c μ Γ U r m H w h
  let V := connectedComponentIn (regularLocus U r μ) w
  let _ : NeBot (freeFilter U) := U.1.neBot
  obtain ⟨G, hG, hw, hc, hsc⟩ :
      ∃ G, TendstoLocallyUniformlyOn (fun n => sourceImage c r H n 0)
          G (freeFilter U) unitDisk ∧ G 0 = w ∧
        PlaneHolomorphicCover unitDisk V G ∧ IsSimplyConnected unitDisk := by
    rcases hterm with hcov | hfield
    · obtain ⟨G, hg, hw, hc, hs, _⟩ := hcov c μ Γ U r m H w h
      exact ⟨G, hg, hw, hc, hs⟩
    · obtain ⟨_, G, _, _, _, _, _, _, _, _, hg, hw, _, _, hc, hs⟩ :=
        hfield c μ Γ U r m H w h
      exact ⟨G, hg, hw, hc, hs⟩
  have hs := h.1.2.2.1
  have hj {k T} (hm : IsMatchingLift c μ U r H w G k T) (x : unitDisk) :
      Tendsto (fun p : ℕ × ℂ => Iterate c r k p.1 p.2)
        (freeFilter U ×ˢ 𝓝 (G x)) (𝓝 (G (T⁻¹ x))) := by
    have hj' := (matching_limit_at h hG hm (T⁻¹ x).2).1
    rw [show toPlaneMap T (T⁻¹ x) = (T (T⁻¹ x) : unitDisk) from YeChenExp.Aut.toPlaneMap_apply_coe _ _, ← YeChenExp.Aut.mul_apply_subtype,
      mul_inv_cancel, YeChenExp.Aut.one_apply_subtype] at hj'
    exact hj'
  have hconj {k T} (hm : IsMatchingLift c μ U r H w G k T)
      (D : Aut unitDisk) (hD : D ∈ deckGroup G) : T⁻¹ * D * T ∈ deckGroup G := by
    intro x
    have hl := hj hm (D (T x))
    have hr := hj hm (T x)
    rw [hD (T x)] at hl
    rw [← YeChenExp.Aut.mul_apply_subtype, inv_mul_cancel,
      YeChenExp.Aut.one_apply_subtype] at hr
    exact tendsto_nhds_unique hl hr
  refine ⟨G, hG, hw, ?_, ?_, fun _ _ hm => hconj hm, ?_⟩
  · intro k T hm hT
    have hk0 : k =ᶠ[freeFilter U] (fun _ => 0) := by
      by_contra hn
      have hpos : ∀ᶠ n in freeFilter U, 1 ≤ k n := by
        change ¬ (∀ᶠ n in U.1, k n = 0) at hn
        exact (Ultrafilter.eventually_not.mpr hn).mono fun n hn0 => Nat.pos_of_ne_zero hn0
      obtain ⟨δ, hδ, hlim⟩ :=
        (center_fixing_rotation_and_doubled_limit h hG hw hm hT).2
      have heff : (fun n => k n + k n) ∈ Scales.effectiveTimes c U r := by
        simpa [Fin.sum_univ_two, two_mul] using
          sum_mem_effectiveTimes c μ U r h.1.1 hs 2 (fun _ => k) (fun _ => hm.1)
      exact (h153 c μ U r h.1.1 hs).2.2 _ w δ heff
        (hpos.mono fun n hn => by omega) hδ hlim
    have hd : T ∈ deckGroup G := by
      intro z
      have ht := hm.2.2.1.tendsto_at z.2
      rw [comp_apply, show toPlaneMap T z = (T z : unitDisk) from YeChenExp.Aut.toPlaneMap_apply_coe _ _] at ht
      apply tendsto_nhds_unique _ (hG.tendsto_at z.2)
      exact ht.congr' (hk0.mono fun n hn => by rw [show k n = 0 from hn])
    exact ⟨hk0, deck_fixes_center hc hsc hd hT⟩
  · intro hΔ i j S T hi hj'
    have hsum {a b A B} (ha : IsMatchingLift c μ U r H w G a A)
        (hb : IsMatchingLift c μ U r H w G b B) (x : unitDisk) :
        Tendsto (fun p : ℕ × ℂ => Iterate c r (fun n => a n + b n) p.1 p.2)
          (freeFilter U ×ˢ 𝓝 (G x)) (𝓝 (G (A⁻¹ (B⁻¹ x)))) :=
      ((hj ha (B⁻¹ x)).comp (tendsto_fst.prodMk (hj hb x))).congr fun p =>
        (congrFun (rescaledIterate_add c r a b p.1 (hs.1 p.1).ne') p.2).symm
    apply Commute.inv_inv_iff.mp
    change S⁻¹ * T⁻¹ = T⁻¹ * S⁻¹
    apply YeChenExp.Aut.ext
    intro x
    apply Subtype.ext
    apply injective_of_trivial_deck hc hsc hΔ ((S⁻¹ * T⁻¹) x).2 ((T⁻¹ * S⁻¹) x).2
    have hx := hsum hi hj' x
    rw [show (fun n => i n + j n) = (fun n => j n + i n) from funext
      fun n => Nat.add_comm _ _] at hx
    exact tendsto_nhds_unique hx (hsum hj' hi x)
  · intro D p q a hΔ hp ha ha' hD k T hm
    exact axis_of_conjugation hΔ hp ha ha' hD (hconj hm)

/-- Matching lifts satisfy center exclusion, commutation for trivial deck group,
and the conjugation and axis conclusions, given identity exclusion and the
source image covering theorem. -/
theorem source_matching_lifts_conditional
    (h153 : M153.countability_and_exclusion_of_identity_limits_type)
    (hcover : MImageCover.source_image_cover_type) :
    source_matching_lifts_type :=
  matching_via_terminal h153 (Or.inl hcover)

end YeChenExp

theorem _root_.«YeChenExp».«source_matching_lifts» :
    _root_.«Specs».«YeChenExp».«MMatchLifts».«source_matching_lifts_type» :=
  YeChenExp.matching_via_terminal YeChenExp.countability_and_exclusion_of_identity_limits
    (Or.inr YeChenExp.source_image_field)

import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.M123
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MTransverseSides
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MFullness
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Jordan
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Disk
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.PeriodicFatou

open Filter Function Set Metric D12Complex
open scoped Topology

noncomputable section

namespace YeChenExp.M123

open Specs.YeChenExp.MCompactSetup Specs.YeChenExp.Limits
open Specs.YeChenExp.Jordan (JordanBoundarySides)
open Specs.YeChenExp.JordanSides (RegularJordanLoop IsJordanSides)
open Specs.YeChenExp.Geometry (normalizedRiemannPair)
open Specs.YeChenExp.M123

open private image_jordanSides_of_inversePair
  from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MFullness

open private tendsto_diskDistance from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.PeriodicFatou
open private IsJordanSides.compl_inside from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.JordanSides
open private signed_fixed_periodic from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MAffineTimes
open private exterior_boundary_side from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Jordan

/-- Minimize the hyperbolic displacement on the compact invariant part of the image. -/
private theorem compact_invariant_fixed {D L K : Set ℂ} {H : ℂ → ℂ}
    (hH : HolomorphicOn D H) (hs : IsSimplyConnected D) (hp : D ≠ univ)
    (hL : IsCompact L) (hLD : L ⊆ D) (hm : MapsTo H D L)
    (hK : IsClosed K) (hHK : MapsTo H K K) (hne : (D ∩ K).Nonempty) :
    ∃ y ∈ K, H y = y := by
  obtain ⟨x, hx, hxK⟩ := hne
  have hD := hm.mono_right hLD
  have hr {z : ℂ} (hz : z ∈ D) := isRiemannComponent_of_domain hH.1 hs hp hz
  have hc {z : ℂ} (hz : z ∈ D) := hs.isPathConnected.isConnected.isPreconnected.connectedComponentIn hz
  let φ := (normalizedRiemannPair D x).2
  have hφ : BiholomorphicPair unitDisk D (normalizedRiemannPair D x).1 φ := by
    have h := (normalized_riemann_pair (hr hx)).2.1
    rwa [hc hx] at h
  have hcont : ContinuousOn (fun z => riemannDistance D z (H z)) D := by
    have heq : EqOn (fun z => riemannDistance D z (H z))
        (fun z => diskDistance (φ z) (φ (H z))) D := by
      intro z hz
      exact riemannDistance_chart (hr hz) (by rw [hc hz]; exact hD hz)
        (by rw [hc hz]; exact hφ)
    refine ContinuousOn.congr ?_ heq
    intro z hz
    apply ContinuousAt.continuousWithinAt
    exact tendsto_diskDistance (hφ.2.2.2.1 hz) (hφ.2.2.2.1 (hD hz))
        (hφ.2.1.2 _ hz).continuousAt.tendsto
        ((hφ.2.1.2 _ (hD hz)).continuousAt.tendsto.comp (hH.2 _ hz).continuousAt.tendsto)
  obtain ⟨y, hy, hmin⟩ := (hL.inter_right hK).exists_isMinOn
    ⟨H x, hm hx, hHK hxK⟩ (hcont.mono (inter_subset_left.trans hLD))
  refine ⟨y, hy.2, ?_⟩
  by_contra hne'
  have hyD := hLD hy.1
  have hy' := hD hyD
  have hle := schwarzPick_riemann_distance (f := H) (z := H y) (hr hyD) (hr hy')
    (by rwa [hc hyD]) (by rwa [hc hyD, hc hy']) (by rwa [hc hyD])
  have hbij := (schwarzPick_riemann_distance_eq (f := H) (z := H y) (hr hyD) (hr hy')
    (by rwa [hc hyD]) (by rwa [hc hyD, hc hy']) (by rwa [hc hyD]) hne').mp
    (hle.antisymm (hmin (show H y ∈ L ∩ K from ⟨hm hyD, hHK hy.2⟩)))
  rw [hc hyD, hc hy'] at hbij
  obtain ⟨G, hG⟩ := hbij
  have heq : D = L := by
    refine Subset.antisymm (fun z hz => ?_) hLD
    simpa only [hG.2.2.2.2.2 hz] using hm (hG.2.2.2.1 hz)
  exact hp (IsClopen.eq_univ ⟨by rw [heq]; exact hL.isClosed, hH.1⟩ ⟨x, hx⟩)

private theorem nested_closure {γ : RegularJordanLoop} {D E C' D' E' : Set ℂ}
    (hs : IsJordanSides γ D E) (ht : JordanBoundarySides C' D' E')
    (hin : C' ⊆ D) : closure D' ⊆ D := by
  have hcompl := IsJordanSides.compl_inside hs
  have hav : closure E ⊆ D' ∪ E' := by
    rw [ht.union_eq, ← hcompl]
    exact compl_subset_compl.mpr hin
  apply compl_subset_compl.mp
  rw [hcompl, exterior_boundary_side ht]
  rcases hs.connected_outside.closure.isPreconnected.subset_or_subset
      ht.open_inside ht.open_outside ht.disjoint hav with h | h
  · exact (hs.unbounded_outside (ht.bounded_inside.subset (subset_closure.trans h))).elim
  · exact h

/-- Fullness makes each successive iterate holomorphic and injective on the closed
interior, allowing its boundary to be used for the next application of fullness. -/
private theorem iterate_inside {U V W C D E : Set ℂ} {h g : ℂ → ℂ} {P : ℕ}
    (hp : BiholomorphicPair U V h g) (hWU : W ⊆ U)
    (γ : RegularJordanLoop) (hC : C = γ.trace) (hs : JordanBoundarySides C D E)
    (hfill : ∀ A B T : Set ℂ, JordanBoundarySides A B T →
      (∃ k ≤ P, A = (h^[k]) '' C) → closure B ⊆ W) :
    ∀ k ≤ P, ∃ B T : Set ℂ, JordanBoundarySides ((h^[k]) '' C) B T ∧
      (h^[k]) '' closure D = closure B ∧ InjOn (h^[k]) (closure D) ∧
      ∀ z ∈ closure D, DifferentiableAt ℂ (h^[k]) z := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨D, E, by simpa using hs, by simp, by simp, fun _ _ => differentiableAt_id⟩
  | succ k ih =>
    intro hk
    obtain ⟨B, T, hkSides, hcl, hinj, hdiff⟩ := ih (Nat.le_of_succ_le hk)
    have hdom := (hfill _ _ _ hkSides ⟨k, Nat.le_of_succ_le hk, rfl⟩).trans hWU
    have hBk : MapsTo (h^[k]) (closure D) (closure B) := by
      rw [← hcl]
      exact fun z hz => mem_image_of_mem _ hz
    have hdiff' (z : ℂ) (hz : z ∈ closure D) : DifferentiableAt ℂ (h^[k + 1]) z := by
      rw [iterate_succ']
      exact (hp.1.2 _ (hdom (hBk hz))).comp z (hdiff z hz)
    have hinj' : InjOn (h^[k + 1]) (closure D) := by
      rw [iterate_succ']
      exact (hp.2.2.2.2.1.injOn.mono hdom).comp hinj hBk
    have hγD : γ.trace ⊆ closure D := by
      rw [← hC, ← hs.frontier_inside]
      exact frontier_subset_closure
    let j : C(Specs.YeChenExp.JordanSides.ParameterCircle, ℂ) :=
      ⟨(h^[k + 1]) ∘ γ.curve,
       (show ContinuousOn (h^[k + 1]) (closure D) from
         fun z hz => (hdiff' z hz).continuousAt.continuousWithinAt).comp_continuous
          γ.curve.continuous (fun t => hγD (mem_range_self t))⟩
    have hj : Injective j := fun x y he =>
      γ.injective (hinj' (hγD (mem_range_self x)) (hγD (mem_range_self y)) he)
    obtain ⟨B', T', hs'⟩ := jordanBoundarySides_exists j hj
    have hrange : range j = (h^[k + 1]) '' C := by
      change range ((h^[k + 1]) ∘ γ.curve) = _
      rw [range_comp, hC]
      rfl
    rw [hrange] at hs'
    obtain ⟨_, hb⟩ := image_jordanSides_of_inversePair hkSides hs' hp hdom
      (by rw [iterate_succ', image_comp])
    exact ⟨B', T', hs', by rw [iterate_succ', image_comp, hcl, hb.image_eq],
      hinj', hdiff'⟩

private theorem inward_return_fixed {U V W : Set ℂ} {h g : ℂ → ℂ}
    {K : Set ℂ} {P : ℕ} (hp : BiholomorphicPair U V h g) (hWU : W ⊆ U)
    (hK : IsClosed K) (hKh : MapsTo h K K)
    (γ : RegularJordanLoop) (D E : Set ℂ) (hs : IsJordanSides γ D E)
    (hsc : SimplyConnectedSpace D) (hne : (D ∩ K).Nonempty)
    (hin : (h^[P]) '' γ.trace ⊆ D)
    (hfill : ∀ A B T : Set ℂ, JordanBoundarySides A B T →
      (∃ k ≤ P, A = (h^[k]) '' γ.trace) → closure B ⊆ W) :
    ∃ y ∈ K, (h^[P]) y = y := by
  have hs' : JordanBoundarySides γ.trace D E :=
    ⟨hs.open_inside, hs.open_outside, hs.connected_inside, hs.connected_outside,
      hs.bounded_inside, hs.unbounded_outside, hs.disjoint, hs.union_eq,
      hs.frontier_inside, hs.frontier_outside⟩
  obtain ⟨B, T, hBT, hcl, _, hdiff⟩ :=
    iterate_inside hp hWU γ rfl hs' hfill P le_rfl
  have hnest := nested_closure hs hBT hin
  have hmap : MapsTo (h^[P]) D (closure B) := by
    intro z hz
    rw [← hcl]
    exact mem_image_of_mem _ (subset_closure hz)
  have hproper : D ≠ univ := by
    intro he
    obtain ⟨z, hz⟩ := hs.connected_outside.nonempty
    exact disjoint_left.mp hs.disjoint (by rw [he]; trivial) hz
  exact compact_invariant_fixed
    ⟨hs.open_inside, fun z hz => hdiff z (subset_closure hz)⟩
    (show IsSimplyConnected D from hsc) hproper hBT.bounded_inside.isCompact_closure
    hnest hmap hK (hKh.iterate P) hne

private theorem positive_returns_dependent {c : ℂ} {μ : ℂ → ℂ} {ultra : FreeUltrafilter}
    (d : CompactData c μ) (s : Rescaling ultra) (p q : ℕ → ℤ) (a b : ℂ)
    (hpos : ∀ᶠ n in freeFilter ultra, 0 < p n ∧ 0 < q n)
    (hp : HasAffineLimit d s p 1 a) (hq : HasAffineLimit d s q 1 b)
    (hind : LinearIndependent ℝ ![a, b]) : False := by
  let f := Specs.YeChenExp.Exp.f c
  have hK : d.K.Nonempty := ⟨d.x, d.x_mem_K⟩
  have hstep : IsOpen (stepDomain d) := d.inversePair.1.1.inter d.inversePair.2.1.1
  obtain ⟨ε, hε, hthick⟩ := d.isCompact_K.exists_thickening_subset_open
    hstep (MCompactSetup.CompactData.subset_stepDomain d)
  obtain ⟨δ, hδ, hfill⟩ :=
    MFullness.jordanFillNear d.K d.isCompact_K hK d.connected_compl_K ε hε
  let : (freeFilter ultra).NeBot := ultra.1.neBot
  have he := MTransverseSides.transverse_sides d s p q a b hpos hp hq hind δ hδ
  obtain ⟨n, ⟨hpn, hqn⟩, hn⟩ := (hpos.and he).exists
  let J := max (p n) (q n)
  let P := J.toNat
  have hJ : 0 < J := hpn.trans_le (le_max_left _ _)
  have hJP : (P : ℤ) = J := Int.toNat_of_nonneg hJ.le
  have hP : 0 < P := by omega
  obtain ⟨γ, D, E, hs, hsc, hne, _, _, _, _, hin, hnear⟩ := hn
  change ((signedIterate f d.g J) '' γ.trace ⊆ D ∧ _) ∨
    ((signedIterate f d.g (-J)) '' γ.trace ⊆ D ∧ _) at hin
  have hnear' (h : ℂ → ℂ) (hh : h = d.g ∨ h = f) (k : ℕ) (hk : k ≤ P)
      (z : ℂ) (hz : z ∈ γ.trace) : infDist ((h^[k]) z) d.K < δ := by
    have hkJ : (k : ℤ) ≤ J := by rw [← hJP]; exact_mod_cast hk
    rcases hh with rfl | rfl
    · have hmem : (k : ℤ) ∈ intermediateTimes J := by
        simp [intermediateTimes, min_eq_left hJ.le, max_eq_right hJ.le, hkJ]
      simpa [signedIterate] using (hnear z hz (k : ℤ) (Or.inl hmem)).2
    · have hmem : -(k : ℤ) ∈ intermediateTimes (-J) := by
        simp [intermediateTimes, min_eq_right (neg_nonpos.mpr hJ.le),
          max_eq_left (neg_nonpos.mpr hJ.le), hkJ]
      have hh := (hnear z hz (-(k : ℤ)) (Or.inr hmem)).2
      cases k with
      | zero => simpa [signedIterate] using hh
      | succ k =>
        rw [signedIterate, ite_eq_right (show ¬ 0 ≤ -(↑(k + 1) : ℤ) by omega)] at hh
        simpa only [neg_neg, Int.toNat_natCast] using hh
  have hfill' (h : ℂ → ℂ) (hh : h = d.g ∨ h = f)
      (A B T : Set ℂ) (hsides : JordanBoundarySides A B T)
      (hA : ∃ k ≤ P, A = (h^[k]) '' γ.trace) : closure B ⊆ stepDomain d := by
    obtain ⟨k, hk, rfl⟩ := hA
    apply fun z hz => hthick ((mem_thickening_iff_infDist_lt hK).mpr (hfill _ _ _ hsides ?_ z hz))
    rintro _ ⟨w, hw, rfl⟩
    exact hnear' h hh k hk w hw
  have hgf : BiholomorphicPair (f '' d.U) d.U d.g f :=
    ⟨d.inversePair.2.1, d.inversePair.1, d.inversePair.2.2.2.1,
      d.inversePair.2.2.1, d.inversePair.2.2.2.2.2, d.inversePair.2.2.2.2.1⟩
  have hback : MapsTo d.g d.K d.K :=
    image_subset_iff.mp (MCompactSetup.CompactData.inverse_image_K d).le
  have hfwd : MapsTo f d.K d.K := image_subset_iff.mp d.image_K.le
  have hposEq : signedIterate f d.g J = d.g^[P] := by simp [signedIterate, hJ.le, P]
  have hnegEq : signedIterate f d.g (-J) = f^[P] := by
    rw [signedIterate, ite_eq_right (show ¬ 0 ≤ -J by omega), neg_neg]
  rw [hposEq, hnegEq] at hin
  rcases hin with ⟨hi, _⟩ | ⟨hi, _⟩
  · obtain ⟨y, hyK, hy⟩ := inward_return_fixed hgf inter_subset_right
      d.isCompact_K.isClosed hback γ D E hs hsc hne hi (hfill' d.g (Or.inl rfl))
    exact signed_fixed_periodic d J hJ.ne' y hyK (by rw [hposEq]; exact hy)
  · obtain ⟨y, hyK, hy⟩ := inward_return_fixed d.inversePair inter_subset_left
      d.isCompact_K.isClosed hfwd γ D E hs hsc hne hi (hfill' f (Or.inr rfl))
    exact d.no_periodic P y hyK ⟨hP, hy⟩

theorem translation_vectors_collinear : translation_vectors_collinear_type := by
  intro c μ ultra d s j k a b hj hk hind
  have ha : a ≠ 0 := by
    simpa using hind.ne_zero (0 : Fin 2)
  have hb : b ≠ 0 := by
    simpa using hind.ne_zero (1 : Fin 2)
  obtain ⟨p, a', hp, hpa, hsigna⟩ := MTransverseCurve.positive_translation d s j a hj ha
  obtain ⟨q, b', hq, hqb, hsignb⟩ := MTransverseCurve.positive_translation d s k b hk hb
  apply positive_returns_dependent d s p q a' b' (hp.and hq) hpa hqb
  rcases hsigna with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
    rcases hsignb with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simpa

end YeChenExp.M123

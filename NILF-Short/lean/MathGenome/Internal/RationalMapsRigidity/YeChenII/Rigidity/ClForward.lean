import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.IndRegular
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.Relation
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Proper
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Julia
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch23.MeromorphicLittlePicard
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClInduced
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Ram
import Mathlib.LinearAlgebra.Dual.Lemmas
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Rescaling
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Field
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClOnto
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.IndRegular
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClForward

/-!
Part II, Section 17. Two meromorphic plane maps pulling the same field back
to the same nonzero constant differ by a real affine change of variable
through any prescribed pair of points with equal value.
-/

open Set Filter MeasureTheory Function
open scoped Topology

noncomputable section
namespace YeChenII
open GermSpec
open private planePull_eqOn invariant_iterate_pull rat_componentwise_nonconstant from
  MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.Relation
open private identity_of_germ holomorphic_restrict from
  MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs
open private nonconstant_restrict degree_positive degree_near from
  MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Proper

namespace PlanePair

variable {G P : ℂ → Model.sphere.Point} {μ : Model.sphere.Point → ℂ} {c : ℂ}
  (hG : Holomorphic (M := .plane) (N := .sphere) univ G)
  (hnG : ComponentwiseNonconstant univ G)
  (hP : Holomorphic (M := .plane) (N := .sphere) univ P)
  (hnP : ComponentwiseNonconstant univ P)
  (hc : c ≠ 0)
  (hGc : coefficientPull (M := .plane) (N := .sphere) G μ
    =ᵐ[DiskSpec.planeArea.restrict univ] fun _ => c)
  (hPc : coefficientPull (M := .plane) (N := .sphere) P μ
    =ᵐ[DiskSpec.planeArea.restrict univ] fun _ => c)

include hG hnG hP hc hGc hPc in
private theorem affineOn {D : Set ℂ} {T : ℂ → ℂ} (ho : IsOpen D) (hd : IsConnected D)
    (hT : Holomorphic (M := .plane) (N := .plane) D T) (he : EqOn G (P ∘ T) D) :
    ∃ (a : ℝ) (b : ℂ), a ≠ 0 ∧ EqOn T (fun z => (a : ℂ) * z + b) D := by
  have hn : ComponentwiseNonconstant D T := by
    intro x hx h
    apply nonconstant_restrict hG hnG ho (subset_univ D) x hx
    intro y hy
    exact (he (connectedComponentIn_subset D x hy)).trans ((congrArg P (h hy)).trans (he hx).symm)
  have e : coefficientPull (M := .plane) (N := .sphere) G μ
      =ᵐ[DiskSpec.planeArea.restrict D] coefficientPull (M := .plane) (N := .sphere) (P ∘ T) μ :=
    (ae_restrict_mem ho.measurableSet).mono (planePull_eqOn (M := .sphere) ho he μ)
  have hcomp := coefficientPull_comp (M := .plane) (N := .plane) (P := .sphere)
    (f := T) (g := P) μ hT hn hP (mapsTo_univ _ _)
  have hout := coefficientPull_ae (M := .plane) (N := .plane) hT hn (V := univ)
    isOpen_univ (mapsTo_univ _ _) hPc
  have hgc : coefficientPull (M := .plane) (N := .sphere) G μ
      =ᵐ[DiskSpec.planeArea.restrict D] fun _ => c :=
    ae_mono (Measure.restrict_mono_set _ (subset_univ D)) hGc
  have h := (hgc.symm.trans (e.trans (hcomp.trans hout))).symm
  rw [coefficientPull_coordinates.1] at h
  exact realAffine_of_constantField hd hT hn hc h

include hG hnG in
private theorem powerArc {u : ℂ} {d : Model.sphere.Chart}
    (hd : G u ∈ (chart (M := .sphere) d).source) {k : ℕ} (hk : 0 < k) :
    ∃ U : ℂ → ℂ, U 0 = u ∧
      Tendsto U (𝓝[≠] 0) (𝓝[≠] u) ∧
      ∀ᶠ t in 𝓝 (0 : ℂ), DifferentiableAt ℂ U t ∧
        G (U t) ∈ (chart (M := .sphere) d).source ∧
        chart (M := .sphere) d (G (U t)) - chart (M := .sphere) d (G u) =
          t ^ (k * degree (M := .plane) (N := .sphere) G u) := by
  obtain ⟨r,W,φ,ψ,hr,_,hu,hw,hb,hφ,he,_⟩ :=
    Germs.power_normal_form () d hG hnG (mem_univ u) (Germs.chart_valid .plane u) hd
  let U : ℂ → ℂ := fun t => ψ (t ^ k)
  have h0 : U 0 = u := by
    dsimp [U]
    rw [zero_pow hk.ne', ← hφ]
    exact hb.2.2.2.2.1 hu
  have hm : ∀ᶠ t in 𝓝 (0 : ℂ), t ^ k ∈ Metric.ball (0 : ℂ) r :=
    (continuousAt_id.pow k) (Metric.isOpen_ball.mem_nhds (by
      simpa only [Pi.pow_apply, id_eq, zero_pow hk.ne'] using Metric.mem_ball_self (x := (0 : ℂ)) hr))
  have hdiff (t : ℂ) (ht : t ^ k ∈ Metric.ball (0 : ℂ) r) : DifferentiableAt ℂ U t :=
    (hb.2.1.2 _ ht).comp t (differentiableAt_id.pow k)
  refine ⟨U, h0, tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩, ?_⟩
  · rw [← h0]
    exact (hdiff 0 hm.self_of_nhds).continuousAt.continuousWithinAt
  · filter_upwards [nhdsWithin_le_nhds hm, self_mem_nhdsWithin] with t ht hne
    intro h
    have e0 : t ^ k = (0 : ℂ) ^ k :=
      hb.2.2.2.2.2.injOn ht hm.self_of_nhds ((show U t = u from h).trans h0.symm)
    rw [zero_pow hk.ne'] at e0
    exact pow_ne_zero _ (show t ≠ 0 from hne) e0
  · filter_upwards [hm] with t ht
    have hU := hb.2.2.2.1 ht
    refine ⟨hdiff t ht, (hw hU).2.2, ?_⟩
    rw [pow_mul, ← show φ (ψ (t ^ k)) = t ^ k from hb.2.2.2.2.2 ht]
    exact he _ hU

include hG hnG hP hnP hc hGc hPc in
/-- A prescribed coincidence lifts to a global affine map, including at branch points. -/
theorem affineThrough {u v : ℂ} (huv : G u = P v) :
    ∃ (a : ℝ) (b : ℂ), a ≠ 0 ∧ (a : ℂ) * u + b = v ∧
      ∀ z, G z = P ((a : ℂ) * z + b) := by
  let d := chosenChart .sphere (P v)
  have hd : P v ∈ (chart (M := .sphere) d).source := Germs.chart_valid .sphere _
  obtain ⟨U, hu, _, hU⟩ := powerArc hG hnG (u := u) (d := d) (by rw [huv]; exact hd)
    (degree_positive hP hnP (mem_univ v))
  obtain ⟨V, hv, htV, hV⟩ := powerArc hP hnP (u := v) (d := d) hd
    (degree_positive hG hnG (mem_univ u))
  -- The two powers commute, so the arcs have the same image point for every small t.
  obtain ⟨r, hr, hm⟩ := Metric.mem_nhds_iff.mp (hU.and hV)
  let D := Metric.ball (0 : ℂ) r
  have h0 : (0 : ℂ) ∈ D := Metric.mem_ball_self hr
  have hUD : Holomorphic (M := .plane) (N := .plane) D U :=
    ⟨Metric.isOpen_ball, fun _ ht => (hm ht).1.1⟩
  have hVD : Holomorphic (M := .plane) (N := .plane) D V :=
    ⟨Metric.isOpen_ball, fun _ ht => (hm ht).2.1⟩
  have he : EqOn (G ∘ U) (P ∘ V) D := by
    intro t ht
    obtain ⟨⟨_,hg,eg⟩,_,hp,ep⟩ := hm ht
    apply (chart (M := .sphere) d).injOn hg hp
    rw [huv, Nat.mul_comm] at eg
    exact sub_left_inj.mp (eg.trans ep.symm)
  -- Pick just one regular target, away from the common origin.
  obtain ⟨t, ht, hreg⟩ := ((show ∀ᶠ t in 𝓝[≠] (0 : ℂ), t ∈ D from
    nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds h0)).and
    (htV.eventually (degree_near hP hnP (mem_univ v)))).exists
  have hdeg : degree (M := .plane) (N := .sphere) P (V t) = 1 :=
    Nat.le_antisymm (le_of_not_gt (fun h => hreg ⟨mem_univ _, h⟩))
      (degree_positive hP hnP (mem_univ _))
  obtain ⟨W,B,Q,hw,hb,_,hPW,hQ,_,_,hl,hi⟩ := Germs.local_inverse hP (mem_univ (V t)) hdeg
  have hWo := ((Germs.holomorphic_iff (M := .plane) (N := .sphere) W P).mp hPW).1
  have hBo := ((Germs.holomorphic_iff (M := .sphere) (N := .plane) B Q).mp hQ).1
  have hGc' := (((Germs.holomorphic_iff (M := .plane) (N := .sphere) univ G).mp hG).2
    (U t) (mem_univ _)).1
  have hgt : G (U t) ∈ B := (show G (U t) = P (V t) from he ht).symm ▸ hb
  obtain ⟨s, hs, hsB⟩ := Metric.mem_nhds_iff.mp (hGc' (hBo.mem_nhds hgt))
  let E := Metric.ball (U t) s
  have hmap : MapsTo G E B := hsB
  have hT := Germs.holomorphic_comp (holomorphic_restrict hG Metric.isOpen_ball
    (subset_univ E)) hQ hmap
  have hloc : EqOn G (P ∘ (Q ∘ G)) E := fun _ hx => (hi (hmap hx)).symm
  obtain ⟨a,b,ha,haff⟩ := affineOn hG hnG hP hc hGc hPc Metric.isOpen_ball
    (Metric.isConnected_ball hs) hT hloc
  let A : ℂ → ℂ := fun z => (a : ℂ) * z + b
  have hA : Holomorphic (M := .plane) (N := .plane) univ A :=
    ⟨isOpen_univ, fun z _ => by unfold A; fun_prop⟩
  -- Continue separately in the arc parameter t and the original plane variable.
  have harc : V =ᶠ[𝓝 t] A ∘ U := by
    have hUc : ContinuousAt U t := (hUD.2 t ht).continuousAt
    have hVc : ContinuousAt V t := (hVD.2 t ht).continuousAt
    filter_upwards [Metric.isOpen_ball.mem_nhds ht, hUc (Metric.ball_mem_nhds _ hs),
      hVc (hWo.mem_nhds hw)] with z hz hzu hzv
    exact (hl hzv).symm.trans ((congrArg Q (he hz).symm).trans (haff hzu))
  have hcenter := identity_of_germ hVD (Germs.holomorphic_comp hUD hA (mapsTo_univ _ _))
    (Metric.isConnected_ball hr).isPreconnected Subset.rfl ht harc h0
  change V 0 = A (U 0) at hcenter
  rw [hu, hv] at hcenter
  have hnear : G =ᶠ[𝓝 (U t)] P ∘ A := by
    filter_upwards [Metric.ball_mem_nhds (U t) hs] with z hz
    exact (hloc hz).trans (congrArg P (haff hz))
  exact ⟨a,b,ha,hcenter.symm,fun z => identity_of_germ hG
    (Germs.holomorphic_comp hA hP (mapsTo_univ _ _)) isPreconnected_univ Subset.rfl
    (mem_univ (U t)) hnear (mem_univ z)⟩

open private open_infinite from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Julia

include hP hnP in
private theorem hitsInfinite {E : Set DiskSpec.S} (hE : E.Infinite) : ∃ x, P x ∈ E := by
  by_contra! h
  obtain ⟨a, ha⟩ := hE.nonempty
  obtain ⟨b, hb, hba⟩ := hE.exists_notMem_finite (finite_singleton a)
  obtain ⟨d, hd, hdab⟩ := hE.exists_notMem_finite ((finite_singleton b).insert a)
  have hab : a ≠ b := fun e => hba (mem_singleton_iff.mpr e.symm)
  have had : a ≠ d := fun e => hdab (mem_insert_iff.mpr (Or.inl e.symm))
  have hbd : b ≠ d := fun e => hdab (mem_insert_iff.mpr (Or.inr (mem_singleton_iff.mpr e.symm)))
  have ho (y : DiskSpec.S) (hy : y ∈ E) (z : ℂ) : P z ≠ y := fun e => h z (e.symm ▸ hy)
  obtain ⟨w,hw⟩ := D12Complex.MeromorphicLittlePicard.sphere_little_picard
    P a b d hP hab had hbd (ho a ha) (ho b hb) (ho d hd)
  exact hnP 0 (mem_univ _) (fun z _ => (hw z).trans (hw 0).symm)

include hP hnP hc in
/-- Invariance supplies a lift of f. The Julia support gives surjectivity separately. -/
theorem liftAndSurject {d : ℕ} {f : RatdefsSpec.Rat d} (hd : 2 ≤ d)
    {ν : CoefficientSpec.SphereCoefficient univ} (hν : FieldsSpec.NormalizedJuliaField hd f ν)
    (hpull : coefficientPull (M := .plane) (N := .sphere) P ν
      =ᵐ[DiskSpec.planeArea.restrict univ] fun _ => c) :
    Surjective P ∧ ∃ (a : ℝ) (b : ℂ), a ≠ 0 ∧ ∀ z, f.val (P z) = P ((a : ℂ) * z + b) := by
  have hop := Germs.open_image hP hnP isOpen_univ Subset.rfl
  have hf : Holomorphic (M := .sphere) (N := .sphere) univ f.val := rat_holomorphic f
  have hnf := rat_componentwise_nonconstant f
  have hF := Germs.holomorphic_comp hP hf (mapsTo_univ _ _)
  have hnF : ComponentwiseNonconstant (univ : Set ℂ) (f.val ∘ P) := by
    intro x hx he
    apply nonconstant_restrict (M := .sphere) (N := .sphere) hf hnf hop (subset_univ _)
      (P x) (mem_image_of_mem _ hx)
    intro y hy
    obtain ⟨z, _, rfl⟩ := connectedComponentIn_subset _ _ hy
    exact he (by simp [connectedComponentIn_univ])
  have hoF := Germs.open_image hF hnF isOpen_univ Subset.rfl
  obtain ⟨v, u, _, huv⟩ := hitsInfinite hP hnP
    (open_infinite hoF ⟨_,mem_image_of_mem _ (mem_univ 0)⟩)
  have hFc : coefficientPull (M := .plane) (N := .sphere) (f.val ∘ P) ν
      =ᵐ[DiskSpec.planeArea.restrict univ] fun _ => c :=
    (invariant_iterate_pull hd ν hν hP hnP 1).trans hpull
  obtain ⟨a,b,ha,_,hl⟩ := affineThrough hF hnF hP hnP hc hFc hpull huv
  refine ⟨?_,a,b,ha,hl⟩
  have hJ (y : DiskSpec.S) : y ∈ DynSpec.juliaSet f := by
    intro hy
    obtain ⟨x,hx⟩ := hitsInfinite hP hnP (open_infinite (fatouSet_open f) ⟨y,hy⟩)
    let U := P ⁻¹' DynSpec.fatouSet f
    have hcont : Continuous P := continuous_iff_continuousAt.mpr fun z =>
      (((Germs.holomorphic_iff (M := .plane) (N := .sphere) univ P).mp hP).2 z (mem_univ _)).1
    have hu : IsOpen U := (fatouSet_open f).preimage hcont
    have hpos : 0 < DiskSpec.planeArea U := hu.measure_pos volume ⟨x,hx⟩
    have : NeBot (ae (DiskSpec.planeArea.restrict U)) :=
      ae_neBot.mpr (by simpa only [Ne, Measure.restrict_eq_zero] using hpos.ne')
    have h0 : (ν : DiskSpec.S → ℂ) =ᵐ[DiskSpec.sphericalArea.restrict (DynSpec.fatouSet f)]
        (fun _ => 0) := hν.1.2.2
    have hz := coefficientPull_ae (holomorphic_restrict hP hu (subset_univ U))
      (nonconstant_restrict hP hnP hu (subset_univ U)) (fatouSet_open f)
      (show MapsTo P U (DynSpec.fatouSet f) from fun _ h => h) h0
    have h1 : coefficientPull (M := .plane) (N := .sphere) P ν
        =ᵐ[DiskSpec.planeArea.restrict U] fun _ => c :=
      ae_mono (Measure.restrict_mono_set _ (subset_univ U)) hpull
    obtain ⟨z,hz'⟩ := (h1.symm.trans hz).exists
    exact hc (hz'.trans (zero_mul _))
  have hmaps : MapsTo f.val (range P) (range P) := by
    rintro _ ⟨z,rfl⟩
    exact ⟨_, (hl z).symm⟩
  intro y
  obtain ⟨z,n,he⟩ := hitsInfinite hP hnP (julia_backwardOrbit_infinite f hd (hJ y))
  change f.val^[n] (P z) = y at he
  exact he ▸ (hmaps.iterate n (mem_range_self z))

include hP hnP in
private theorem noContraction (x a : ℂ) (ha : ‖a‖ < 1)
    (h : ∀ z, P z = P (x + a * (z - x))) : False := by
  have hcont : ContinuousAt P x :=
    (((Germs.holomorphic_iff (M := .plane) (N := .sphere) univ P).mp hP).2 x (mem_univ _)).1
  apply hnP x (mem_univ _)
  intro z _
  have e (n : ℕ) : P (x + a ^ n * (z - x)) = P z := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [← ih, h (x + a ^ n * (z - x))]
      congr 1
      ring
  have hlim : Tendsto (fun n : ℕ => x + a ^ n * (z - x)) atTop (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).add
      ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one ha).mul_const (z - x))
  have hh : Tendsto (fun _ : ℕ => P z) atTop (𝓝 (P x)) :=
    (hcont.tendsto.comp hlim).congr e
  exact tendsto_nhds_unique tendsto_const_nhds hh

include hP hnP hc hPc in
/-- The full fiber relation uses only translations and half-turns. -/
theorem signFibers {u v : ℂ} (huv : P u = P v) :
    (∀ z, P z = P (z + (v - u))) ∨ (∀ z, P z = P (v + u - z)) := by
  obtain ⟨a,b,ha,he,h⟩ := affineThrough hP hnP hP hnP hc hPc hPc huv
  by_cases h1 : a = 1
  · subst a
    left
    intro z
    rw [Complex.ofReal_one] at he h
    exact (h z).trans (congrArg P (by linear_combination he))
  let x := b / (1 - (a : ℂ))
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  have h1' : (1 : ℂ) - (a : ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast Ne.symm h1)
  have hx : x * (1 - (a : ℂ)) = b := div_mul_cancel₀ _ h1'
  have hnorm : ‖(a : ℂ)‖ = 1 := by
    rcases lt_trichotomy ‖(a : ℂ)‖ 1 with hl | heq | hg
    · exfalso
      apply noContraction hP hnP x a hl
      intro z
      exact (h z).trans (congrArg P (by linear_combination -hx))
    · exact heq
    · exfalso
      apply noContraction hP hnP x (a : ℂ)⁻¹ (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hg)
      intro z
      refine (congrArg P ?_).trans (h (x + (a : ℂ)⁻¹ * (z - x))).symm
      rw [← hx]
      field_simp
      ring
  rw [Complex.norm_real, Real.norm_eq_abs] at hnorm
  have hm : a = -1 := ((abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hnorm).resolve_left h1
  subst a
  right
  intro z
  rw [Complex.ofReal_neg, Complex.ofReal_one] at he h
  exact (h z).trans (congrArg P (by linear_combination he))

end PlanePair
end YeChenII

end

/-!
Part II, Section 17. Descent through the half-turn quotient. No quartic
curve or uniformization of a curve is assumed.
-/
noncomputable section
open Set Function Filter Topology
open scoped Topology
namespace YeChenII.PlanePair
open GermSpec
open private holomorphic_restrict from
  MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs
open private degree_one_of_injOn from
  MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.CompactConvergence
open private flatAffine_toNat flatSign_induced_degree_nat from
  MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClInduced

variable {P : ℂ → DiskSpec.S} {d : ℕ} {f : RatdefsSpec.Rat d}
  (hP : Holomorphic (M := .plane) (N := .sphere) univ P)
  (hnP : ComponentwiseNonconstant univ P)
  (hs : Surjective P)
  (hfib : ∀ {u v}, P u = P v →
    (∀ z, P z = P (z + (v - u))) ∨ (∀ z, P z = P (v + u - z)))

include hP hnP hs hfib in
private theorem halfTurn (hd : 2 ≤ d) {a : ℝ} {b : ℂ} (ha : a ≠ 0)
    (hl : ∀ z, f.val (P z) = P ((a : ℂ) * z + b)) : ∃ o, ∀ z, P z = P (o + o - z) := by
  by_contra hno
  obtain ⟨p, _, _, hp, _⟩ := rat_exists_two_critical hd f
  obtain ⟨u, hu⟩ := hs p
  let A : ℂ → ℂ := fun z => (a : ℂ) * z + b
  have hai : Injective A := fun _ _ e =>
    mul_left_cancel₀ (show (a : ℂ) ≠ 0 by exact_mod_cast ha) (add_right_cancel e)
  -- A small difference cannot be a nonzero translation period.
  let S := {z ∈ (univ : Set ℂ) | P z = P 0}
  obtain ⟨V,hV,he⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp
    (Germs.discrete_fibers (P 0) hP hnP).1 0 ⟨mem_univ _, rfl⟩
  have hv : (0 : ℂ) ∈ V := (show (0 : ℂ) ∈ V ∩ S by rw [he]; simp).1
  have hdiff : Continuous (fun q : ℂ × ℂ => A q.2 - A q.1) := by unfold A; fun_prop
  have hh := hdiff.continuousAt (x := (u,u)) (hV.mem_nhds (by simp [hv]))
  rw [nhds_prod_eq] at hh
  obtain ⟨B,hB,C,hC,hBC⟩ := mem_prod_iff.mp hh
  let U := interior (B ∩ C)
  have huU : u ∈ U := mem_interior_iff_mem_nhds.mpr (inter_mem hB hC)
  have hop := Germs.open_image hP hnP (isOpen_interior (s := B ∩ C)) (subset_univ _)
  have hi : InjOn f.val (P '' U) := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ h
    have eq : P (A x) = P (A y) := (hl x).symm.trans (h.trans (hl y))
    rcases hfib eq with ht | hr
    · have h0 : P (A y - A x) = P 0 := by simpa using (ht 0).symm
      have hmem : A y - A x ∈ V :=
        hBC (show (x,y) ∈ B ×ˢ C from ⟨(interior_subset hx).1, (interior_subset hy).2⟩)
      have ez : A y - A x = 0 := mem_singleton_iff.mp
        (he ▸ (show A y - A x ∈ V ∩ S from ⟨hmem, mem_univ _, h0⟩))
      exact congrArg P (hai (sub_eq_zero.mp ez)).symm
    · exact (hno ⟨(A y + A x) / 2, fun z => (hr z).trans (congrArg P (by ring))⟩).elim
  have hf : Holomorphic (M := .sphere) (N := .sphere) univ f.val := rat_holomorphic f
  have hdeg := degree_one_of_injOn (holomorphic_restrict hf hop (subset_univ _)) hi
    (show p ∈ P '' U from ⟨u,huU,hu⟩)
  exact (ne_of_gt hp.2) hdeg

private def periods (Q : ℂ → DiskSpec.S) : Submodule ℤ ℂ :=
  AddSubgroup.toIntSubmodule {
    carrier := {t | ∀ z, Q (z + t) = Q z}
    zero_mem' := by simp
    add_mem' := by
      intro x y hx hy z
      rw [← add_assoc, hy, hx]
    neg_mem' := by
      intro x hx z
      simpa using (hx (z + -x)).symm }

-- Reuse the elementary linear algebra from ClStabilizer and Quotient in isolation.
private theorem full_span (L : Submodule ℤ ℂ) [CompactSpace (ℂ ⧸ L.toAddSubgroup)] :
    Submodule.span ℝ (L : Set ℂ) = ⊤ := by
  by_contra hn
  obtain ⟨f, hf, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.mpr hn) inferInstance
  have hker : L.toAddSubgroup ≤ f.toAddMonoidHom.ker := by
    intro a ha
    have hfa : f a ∈ (Submodule.span ℝ (L : Set ℂ)).map f :=
      Submodule.mem_map_of_mem (Submodule.subset_span ha)
    rw [hmap, Submodule.mem_bot] at hfa
    exact hfa
  let g := QuotientAddGroup.lift L.toAddSubgroup f.toAddMonoidHom hker
  have hg : Continuous g :=
    (QuotientAddGroup.isQuotientMap_mk L.toAddSubgroup).continuous_iff.mpr
      f.continuous_of_finiteDimensional
  have hsurj : Surjective g := fun y => by
    obtain ⟨z, hz⟩ := LinearMap.surjective hf y
    exact ⟨(z : ℂ ⧸ L.toAddSubgroup), hz⟩
  exact (not_compactSpace_iff.mpr (inferInstance : NoncompactSpace ℝ)) (hsurj.compactSpace hg)

private theorem lattice_real_multiplier (L : FullLattice) (B : Module.Basis (Fin 2) ℝ ℂ)
    (hB : Submodule.span ℤ (range B) = L.carrier) (k : ℝ)
    (hk : ∀ a ∈ L.carrier, (k : ℂ) * a ∈ L.carrier) :
    ∃ m : ℤ, (m : ℝ) = k := by
  let i : Fin 2 := 0
  have hi : B i ∈ L.carrier := hB ▸ Submodule.subset_span (mem_range_self i)
  have hki : k • B i ∈ Submodule.span ℤ (range B) := hB.symm ▸ hk (B i) hi
  obtain ⟨m, hm⟩ := (B.mem_span_iff_repr_mem ℤ _).mp hki i
  refine ⟨m, ?_⟩
  change (m : ℝ) = B.repr (k • B i) i at hm
  rw [map_smul] at hm
  simpa [Module.Basis.repr_self] using hm

include hP hnP hs in
private theorem latticeOfSign
    (hf : ∀ z w, P z = P w ↔ w - z ∈ periods P ∨ w - (-z) ∈ periods P) :
    ∃ Λ : FullLattice, Λ.carrier = periods P := by
  let L := periods P
  have hdisc : DiscreteTopology L := by
    apply isDiscrete_iff_discreteTopology.mp
    apply (Germs.discrete_fibers (P 0) hP hnP).1.mono
    intro z hz
    exact ⟨mem_univ _, by simpa using (show ∀ w, P (w + z) = P w from hz) 0⟩
  let q : ℂ → ℂ ⧸ L.toAddSubgroup := QuotientAddGroup.mk
  have hq (x y : ℂ) : q x = q y ↔ x - y ∈ L := QuotientAddGroup.eq_iff_sub_mem
  let U (r : ℝ) := P '' Metric.ball 0 r
  have hm : Monotone U := fun _ _ h => image_mono (Metric.ball_subset_ball h)
  have hc : univ ⊆ ⋃ r, U r := by
    intro y _
    obtain ⟨z,rfl⟩ := hs y
    exact mem_iUnion.mpr ⟨‖z‖ + 1, z, by simp [Metric.mem_ball], rfl⟩
  obtain ⟨r,hr⟩ := isCompact_univ.elim_directed_cover U
    (fun _ => Germs.open_image hP hnP Metric.isOpen_ball (subset_univ _)) hc hm.directed_le
  have he : q '' Metric.closedBall 0 r = univ := by
    apply eq_univ_of_forall
    intro u
    obtain ⟨z,rfl⟩ := (show Surjective q from QuotientAddGroup.mk_surjective) u
    obtain ⟨w,hw,hp⟩ := hr (mem_univ (P z))
    rcases (hf w z).mp hp with h | h
    · exact ⟨w, Metric.ball_subset_closedBall hw, ((hq _ _).mpr h).symm⟩
    · exact ⟨-w, Metric.ball_subset_closedBall (by simpa [Metric.mem_ball] using hw),
        ((hq _ _).mpr h).symm⟩
  have hqc : Continuous q := (QuotientAddGroup.isQuotientMap_mk L.toAddSubgroup).continuous
  have : CompactSpace (ℂ ⧸ L.toAddSubgroup) :=
    ⟨he ▸ (isCompact_closedBall _ _).image hqc⟩
  exact ⟨⟨L, hdisc, ⟨full_span L⟩⟩, rfl⟩

include hP hnP hs in
private theorem descend (hd : 2 ≤ d)
    (heven : ∀ z, P (-z) = P z)
    (hf : ∀ z w, P z = P w ↔ w - z ∈ periods P ∨ w - (-z) ∈ periods P)
    {a : ℝ} {b : ℂ} (ha : 0 < a) (hl : ∀ z, f.val (P z) = P ((a : ℂ) * z + b)) :
    FlexibleLattes f := by
  obtain ⟨Λ,hΛ⟩ := latticeOfSign hP hnP hs hf
  let q := flatProjection Λ
  have hq : Surjective q := QuotientAddGroup.mk_surjective
  have heq (x y : ℂ) : q x = q y ↔ x - y ∈ periods P := by
    rw [← hΛ]
    exact QuotientAddGroup.eq_iff_sub_mem
  let π : FlatTorus Λ → DiskSpec.S := Quotient.lift P (fun x y h =>
    (hf x y).mpr (Or.inl ((heq y x).mp (Quotient.sound h).symm)))
  have hπ : IsFlatSignQuotient Λ π := by
    refine ⟨fun y => ?_, ?_, ?_⟩
    · obtain ⟨z,hz⟩ := hs y
      exact ⟨q z,hz⟩
    · unfold ClFlatSpec.FlatSphereHolomorphicOn
      rw [preimage_univ]
      exact hP
    · intro u v
      obtain ⟨x,rfl⟩ := hq u
      obtain ⟨y,rfl⟩ := hq v
      change P x = P y ↔ q y = q x ∨ q y = -q x
      rw [← map_neg, heq, heq, hf]
  -- At the zero fiber the two signs agree. This eliminates both ambiguities.
  have hz (y : ℂ) (hy : P 0 = P y) : y ∈ periods P := by simpa using (hf 0 y).mp hy
  let z := -b / (a : ℂ)
  have he : (a : ℂ) * z + b = 0 := by
    have han : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    unfold z
    field_simp
    ring
  have hzero : f.val (P z) = P 0 := (hl z).trans (congrArg P he)
  have hper (t : ℂ) (ht : t ∈ Λ.carrier) : (a : ℂ) * t ∈ Λ.carrier := by
    rw [hΛ] at ht ⊢
    have ht' : P (z + t) = P z := ht z
    apply hz
    exact hzero.symm.trans ((congrArg f.val ht'.symm).trans
      ((hl (z + t)).trans (congrArg P (by linear_combination he))))
  have hbb : b + b ∈ periods P := by
    apply hz
    exact hzero.symm.trans ((congrArg f.val (heven z).symm).trans
      ((hl (-z)).trans (congrArg P (by linear_combination -he))))
  have hb : (2 : ℕ) • q b = 0 := by
    rw [two_smul, ← map_add, ← map_zero q]
    exact (heq _ _).mpr (by simpa using hbb)
  obtain ⟨B,hB⟩ := exists_flatLatticeBasis Λ
  obtain ⟨m,hm⟩ := lattice_real_multiplier Λ B hB a hper
  have hpos : 0 < m := by exact_mod_cast (show (0 : ℝ) < m by rwa [hm])
  have hsem : Semiconj π (fun u => m • u + q b) f.val := by
    intro u
    obtain ⟨w,rfl⟩ := hq u
    change π (m • q w + q b) = f.val (P w)
    rw [← map_zsmul, ← map_add, hl, ← hm, zsmul_eq_mul, Complex.ofReal_intCast]
    rfl
  have hdeg := flatSign_induced_degree_nat hπ (n := m.toNat) (by omega) (q b) f
    (by rw [flatAffine_toNat Λ (by omega : 0 ≤ m)]; exact hsem)
  have hm2 : 2 ≤ m := by
    by_contra! h
    have h1 : m.toNat = 1 := by omega
    rw [h1, one_pow] at hdeg
    omega
  exact ⟨⟨Λ,π,hπ,m,hm2,q b,hb,hsem⟩⟩

open MeasureTheory
include hP hnP in
/-- A single global plane parametrization with nonzero constant pullback suffices
for the project's original definition of a flexible Lattès presentation. -/
theorem flexibleOfConstantPull (hd : 2 ≤ d)
    {ν : CoefficientSpec.SphereCoefficient univ} (hν : FieldsSpec.NormalizedJuliaField hd f ν)
    {c : ℂ} (hc : c ≠ 0)
    (hpull : coefficientPull (M := .plane) (N := .sphere) P ν
      =ᵐ[DiskSpec.planeArea.restrict univ] fun _ => c) :
    FlexibleLattes f := by
  obtain ⟨hs,a,b,ha,hl⟩ := liftAndSurject hP hnP hc hd hν hpull
  have hsign := @signFibers P ν c hP hnP hc hpull
  obtain ⟨o,ho⟩ := halfTurn hP hnP hs (fun h => hsign h) hd ha hl
  let Q := fun z => P (z + o)
  have hQ : Holomorphic (M := .plane) (N := .sphere) univ Q :=
    Germs.holomorphic_comp (show Holomorphic (M := .plane) (N := .plane) univ (fun z => z + o)
      from ⟨isOpen_univ,fun z _ => by fun_prop⟩) hP (mapsTo_univ _ _)
  have hQs : Surjective Q := by
    intro y
    obtain ⟨z,hz⟩ := hs y
    exact ⟨z - o, by simpa [Q] using hz⟩
  have hQn : ComponentwiseNonconstant univ Q := by
    intro x _ h
    apply hnP (x + o) (mem_univ _)
    intro z _
    have he : Q (z - o) = Q x := h (by simp [connectedComponentIn_univ])
    simpa [Q] using he
  have heven (z : ℂ) : Q (-z) = Q z :=
    (ho (-z + o)).trans (congrArg P (by ring))
  have hqf (z w : ℂ) : Q z = Q w ↔ w - z ∈ periods Q ∨ w - (-z) ∈ periods Q := by
    constructor
    · intro he
      rcases @hsign (z + o) (w + o) he with ht | hr
      · left
        intro t
        exact (congrArg P (by ring)).trans (ht (t + o)).symm
      · right
        intro t
        refine Eq.trans ?_ (heven t)
        exact (congrArg P (by ring)).trans (hr (-t + o)).symm
    · rintro (ht | ht)
      · simpa using (show Q (z + (w - z)) = Q z from ht z).symm
      · have e : Q (-z + (w - -z)) = Q (-z) := ht (-z)
        simpa [heven] using e.symm
  let b' := (a : ℂ) * o + b - o
  have hQl (z : ℂ) : f.val (Q z) = Q ((a : ℂ) * z + b') := by
    unfold Q b'
    rw [hl]
    congr 1
    ring
  rcases lt_or_gt_of_ne ha with hneg | hpos
  · apply descend hQ hQn hQs hd heven hqf (b := -b') (neg_pos.mpr hneg)
    intro z
    rw [hQl, Complex.ofReal_neg, neg_mul, ← neg_add, heven]
  · exact descend hQ hQn hQs hd heven hqf hpos hQl

end YeChenII.PlanePair
end

/-!
Part II, Section 17. A direct proof of the conditional forward implication.
The input from Section 16 is precisely the existing regularJuliaField specification.
-/

noncomputable section
open Set Filter Function MeasureTheory
open scoped Topology ENNReal
namespace YeChenII.PlanePair
open GermSpec BaseTransportSpec CompactConvergenceSpec D12Complex.Mobius
open DiskSpec (S sphereFinite sphericalArea planeArea)
open CoefficientSpec (SphereCoefficient SphereCoefficientRegular)
open private invariant_iterate_pull from
  MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.Relation
open private homeChart holomorphic_restrict from
  MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs
open private standard_conformal inverse_chart_holomorphic from
  MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Null
open private degree_one_of_injOn componentwiseNonconstant_of_injOn from
  MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.CompactConvergence
open private affine_holomorphic from
  MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Rescaling
open private ae_apply from
  MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.CoefficientLaws
open private localL1_unique from
  MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.BaseTransport
open private finite_chart_ae_of_spherical_ae from
  MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClOnto

private theorem finiteH :
    Holomorphic (M := .plane) (N := .sphere) univ sphereFinite :=
  inverse_chart_holomorphic (M := .sphere) (homeChart (M := .sphere) .finite)
    (fun _ h => standard_conformal (M := .sphere) .finite h)

private theorem finitePull (v : S → ℂ) :
    coefficientPull (M := .plane) (N := .sphere) sphereFinite v = v ∘ sphereFinite := by
  rw [coefficientPull, coefficientPull_coordinates.2.1]
  have hF : DiskSpec.finiteChart ∘ D12Complex.sphereFinite = id :=
    funext D12Complex.finiteCoordinate_sphereFinite
  funext z
  change CoefficientSpec.planeSphereBeltramiPull D12Complex.sphereFinite v z = _
  simp [CoefficientSpec.planeSphereBeltramiPull, CoefficientSpec.planeSphereBeltramiFactor,
    CoefficientSpec.beltramiPullValue, hF, D12Complex.sphereFinite,
    DiskSpec.sphereInfty, D12Complex.sphereInfty]

variable {d : ℕ} {hd : 2 ≤ d} {f : RatdefsSpec.Rat d} {μ : SphereCoefficient univ}
  (hμ : FieldsSpec.NormalizedJuliaField hd f μ)

include hμ in
private theorem finitePatch {U : Set S} {ν : SphereCoefficient U} (hn : U.Nonempty)
    (hreg : SphereCoefficientRegular ν)
    (heq : (μ : S → ℂ) =ᵐ[sphericalArea.restrict U] (ν : S → ℂ)) :
    ∃ (a : ℂ) (W : Set ℂ) (q : ℂ → ℂ), sphereFinite a ∈ DynSpec.juliaSet f ∧
      IsOpen W ∧ a ∈ W ∧ ContinuousAt q a ∧ q a ≠ 0 ∧
      ((μ : S → ℂ) ∘ sphereFinite) =ᵐ[planeArea.restrict W] q := by
  obtain ⟨x,hx⟩ := hn
  obtain ⟨V,g,u,hxV,hVU,hg,hν⟩ := hreg.2 x hx
  have hgH : Holomorphic (M := .sphere) (N := .plane) V g := hg.1
  have hV := ((Germs.holomorphic_iff (M := .sphere) (N := .plane) V g).mp hgH).1
  let W := sphereFinite ⁻¹' V
  have hW := hV.preimage D12Complex.continuous_sphereFinite
  obtain ⟨_,ha,⟨a,rfl⟩⟩ :=
    (dense_iff_inter_open.mp D12Complex.sphereFinite_denseRange) V hV ⟨x,hxV⟩
  have haW : a ∈ W := ha
  let l := g ∘ sphereFinite
  have hE := holomorphic_restrict finiteH hW (subset_univ W)
  have hm : MapsTo sphereFinite W V := fun _ h => h
  have hi : InjOn sphereFinite W := D12Complex.sphereFinite_injective.injOn
  have hnE := componentwiseNonconstant_of_injOn (M := .plane) (N := .sphere) hW hi
  have hl := Germs.holomorphic_comp hE hgH hm
  have hli : InjOn l W := hg.2.comp hi hm
  have hln := componentwiseNonconstant_of_injOn (M := .plane) (N := .plane) hW hli
  have hd' : deriv l a ≠ 0 := by
    have hdeg := degree_one_of_injOn hl hli haW
    intro hzero
    have hcrit := (Germs.derivative_order () () hl hln haW (mem_univ _) (mem_univ _)).2
    exact (ne_of_gt (hcrit.mpr hzero).2) hdeg
  let q := fun z => CoefficientSpec.beltramiPullValue (deriv l z) (u : ℂ)
  have hdif : DifferentiableOn ℂ l W := fun z hz => (hl.2 z hz).differentiableWithinAt
  have hdc := (hdif.analyticOnNhd hW).deriv.continuousOn.continuousAt (hW.mem_nhds haW)
  have hq : ContinuousAt q a :=
    continuousAt_const.mul ((continuous_star.continuousAt.comp hdc).div hdc hd')
  have hne : q a ≠ 0 := mul_ne_zero (by
    have hu : ‖(u : ℂ)‖ = 1 := u.property
    exact fun h => by simp [h] at hu) (div_ne_zero (star_ne_zero.mpr hd') hd')
  have hp : (μ : S → ℂ) =ᵐ[sphericalArea.restrict V]
      coefficientPull (M := .sphere) (N := .sphere) (sphereFinite ∘ g) (fun _ => (u : ℂ)) :=
    (heq.filter_mono (ae_mono (Measure.restrict_mono hVU le_rfl))).trans
      (by simpa only [coefficientPull_coordinates.2.2] using hν)
  have he : ((μ : S → ℂ) ∘ sphereFinite) =ᵐ[planeArea.restrict W] q := by
    rw [← finitePull]
    have hgS : Holomorphic (M := .sphere) (N := .sphere) V (sphereFinite ∘ g) := hg.1
    refine (coefficientPull_ae hE hnE hV hm hp).trans
      ((coefficientPull_comp (fun _ => (u : ℂ)) hE hnE hgS hm).symm.trans ?_)
    apply Eventually.of_forall
    intro z
    rw [coefficientPull_coordinates.2.1]
    have hchart : DiskSpec.finiteChart ∘ ((sphereFinite ∘ g) ∘ sphereFinite) = l :=
      funext fun z => D12Complex.finiteCoordinate_sphereFinite _
    simp [q, CoefficientSpec.planeSphereBeltramiPull, CoefficientSpec.planeSphereBeltramiFactor,
      CoefficientSpec.beltramiPullValue, hchart, Function.comp_apply,
      D12Complex.sphereFinite, DiskSpec.sphereInfty, D12Complex.sphereInfty]
  refine ⟨a,W,q,?_,hW,haW,hq,hne,he⟩
  intro hf
  have hF := (ae_restrict_iff' (fatouSet_open f).measurableSet).mp hμ.1.2.2
  have hFp : ∀ᵐ z ∂planeArea, sphereFinite z ∈ DynSpec.fatouSet f → μ (sphereFinite z) = 0 :=
    finite_chart_ae_of_spherical_ae hF
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp (inter_mem (hW.mem_nhds haW)
    (inter_mem (((fatouSet_open f).preimage D12Complex.continuous_sphereFinite).mem_nhds hf)
      (hq (isOpen_compl_singleton.mem_nhds hne))))
  let B := Metric.ball a r
  have hpos : 0 < planeArea B := Metric.isOpen_ball.measure_pos volume ⟨a,Metric.mem_ball_self hr⟩
  have : NeBot (ae (planeArea.restrict B)) :=
    ae_neBot.mpr (by simpa only [Ne, Measure.restrict_eq_zero] using hpos.ne')
  have heB := ae_restrict_of_ae_restrict_of_subset (show B ⊆ W from fun _ h => (hr' h).1) he
  obtain ⟨z,hz,h0,h1⟩ := ((ae_restrict_mem (μ := planeArea) (Metric.isOpen_ball (x := a)
    (ε := r)).measurableSet).and ((ae_restrict_of_ae hFp).and heB)).exists
  exact (hr' hz).2.2 (h1.symm.trans (h0 (hr' hz).2.1))

include hμ in
private theorem zoomPull {a : ℂ} {W : Set ℂ} {q : ℂ → ℂ}
    (hW : IsOpen W) (ha : a ∈ W) (hq : ContinuousAt q a)
    (he : ((μ : S → ℂ) ∘ sphereFinite) =ᵐ[planeArea.restrict W] q)
    {z : ℕ → ℂ} {t : ℕ → ℝ} (hz : Tendsto z atTop (𝓝 a)) (ht : Tendsto t atTop (𝓝 0))
    (hp : ∀ n, 0 < t n) :
    ModelCoefficientTendstoLocallyL1 (M := .plane) atTop (fun _ => univ)
      (fun n w => μ (sphereFinite (z n + (t n : ℂ) * w))) univ (fun _ => q a) := by
  let T : ℕ → ℂ → ℂ := fun n w => z n + (t n : ℂ) * w
  let V := fun n w => μ (sphereFinite (T n w))
  have hi (n : ℕ) : Injective (T n) := fun _ _ h =>
    mul_left_cancel₀ (show (t n : ℂ) ≠ 0 by exact_mod_cast (hp n).ne') (add_left_cancel h)
  have hT (n : ℕ) := componentwiseNonconstant_of_injOn (M := .plane) (N := .plane)
    isOpen_univ (hi n).injOn
  have hae (n : ℕ) : ∀ᵐ w ∂planeArea.restrict univ, T n w ∈ W → V n w = q (T n w) := by
    have he' := (ae_restrict_iff' hW.measurableSet).mp he
    exact ae_apply (affine_holomorphic (z n) (t n)) (hT n) isOpen_univ (mapsTo_univ _ _)
      (ae_restrict_of_ae he')
  have hlim : ∀ᵐ w ∂planeArea.restrict univ, Tendsto (fun n => V n w) atTop (𝓝 (q a)) := by
    filter_upwards [ae_all_iff.mpr hae] with w hw
    have htw : Tendsto (fun n => T n w) atTop (𝓝 a) := by
      simpa [T] using hz.add ((Complex.continuous_ofReal.continuousAt.tendsto.comp ht).mul_const w)
    exact (hq.tendsto.comp htw).congr' ((htw.eventually (hW.mem_nhds ha)).mono
      fun n hn => (hw n hn).symm)
  have hb (n : ℕ) : ∀ᵐ w ∂planeArea.restrict univ, ‖V n w‖ ≤ 1 := by
    have hy := Germs.holomorphic_comp (affine_holomorphic (z n) (t n)) finiteH (mapsTo_univ _ _)
    have hyn := componentwiseNonconstant_of_injOn (M := .plane) (N := .sphere)
      isOpen_univ (D12Complex.sphereFinite_injective.comp (hi n)).injOn
    have hm : ∀ᵐ z ∂sphericalArea.restrict univ, ‖μ z‖ ≤ 1 :=
      hμ.2.mono fun _ h => h.elim (fun e => e ▸ zero_le_one) le_of_eq
    exact ae_apply hy hyn isOpen_univ (mapsTo_univ _ _) hm
  refine ⟨fun K _ _ => Eventually.of_forall fun _ => subset_univ K, ?_⟩
  intro K hK _
  have : IsFiniteMeasure (planeArea.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hK.measure_lt_top (μ := (volume : Measure ℂ))⟩
  have hiV (n : ℕ) : Integrable (V n) (planeArea.restrict K) := by
    have htc : Continuous (T n) := by unfold T; fun_prop
    apply Integrable.mono' (integrable_const (1 : ℝ))
      (μ.measurable.comp (D12Complex.continuous_sphereFinite.comp htc).measurable).aestronglyMeasurable
    exact ae_restrict_of_ae_restrict_of_subset (subset_univ K) (hb n)
  refine ⟨integrable_const (μ := planeArea.restrict K) _, Eventually.of_forall hiV, ?_⟩
  have hconv : Tendsto (fun n => ∫ w in K, ‖V n w - q a‖ ∂planeArea) atTop
      (𝓝 (∫ _w in K, (0 : ℝ) ∂planeArea)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => 1 + ‖q a‖)
    · intro n
      exact ((hiV n).aestronglyMeasurable.sub aestronglyMeasurable_const).norm
    · exact integrable_const _
    · intro n
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (subset_univ K) (hb n)] with w hw
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact (norm_sub_le _ _).trans (add_le_add_left hw _)
    · filter_upwards [ae_restrict_of_ae_restrict_of_subset (subset_univ K) hlim] with w hw
      simpa using (hw.sub_const (q a)).norm
  rw [integral_zero] at hconv
  exact hconv

include hμ in
private theorem pullZoom (n : ℕ) (z : ℂ) (t : ℝ) (ht : 0 < t) :
    coefficientPull (M := .plane) (N := .sphere)
      (fun w => f.val^[n] (sphereFinite (z + (t : ℂ) * w))) μ
      =ᵐ[planeArea.restrict univ] fun w => μ (sphereFinite (z + (t : ℂ) * w)) := by
  let T := fun w => z + (t : ℂ) * w
  have hi : Injective T := fun _ _ h =>
    mul_left_cancel₀ (show (t : ℂ) ≠ 0 by exact_mod_cast ht.ne') (add_left_cancel h)
  have hn := componentwiseNonconstant_of_injOn (M := .plane) (N := .plane) isOpen_univ hi.injOn
  have hY := Germs.holomorphic_comp (affine_holomorphic z t) finiteH (mapsTo_univ _ _)
  have hYn := componentwiseNonconstant_of_injOn (M := .plane) (N := .sphere)
    isOpen_univ (D12Complex.sphereFinite_injective.comp hi).injOn
  refine (invariant_iterate_pull hd μ hμ hY hYn n).trans
    ((coefficientPull_comp (M := .plane) (N := .plane) (P := .sphere)
      μ (affine_holomorphic z t) hn finiteH (mapsTo_univ _ _)).trans ?_)
  apply Eventually.of_forall
  intro w
  have ha : HasDerivAt (fun w => z + (t : ℂ) * w) (t : ℂ) w := by
    simpa only [id_eq, mul_one] using (((hasDerivAt_id w).const_mul (t : ℂ)).const_add z)
  have he : CoefficientLawsSpec.coefficientPull (M := .plane) (N := .sphere) sphereFinite μ =
      (μ : S → ℂ) ∘ sphereFinite := finitePull _
  rw [he, coefficientPull_coordinates.1]
  simp [CoefficientSpec.planeBeltramiPull, CoefficientSpec.beltramiPullValue, ha.deriv, ht.ne']

include hμ in
private theorem rescale {a : ℂ} {W : Set ℂ} {q : ℂ → ℂ}
    (hJ : sphereFinite a ∈ DynSpec.juliaSet f) (hW : IsOpen W) (ha : a ∈ W)
    (hq : ContinuousAt q a) (hne : q a ≠ 0)
    (he : ((μ : S → ℂ) ∘ sphereFinite) =ᵐ[planeArea.restrict W] q) :
    FlexibleLattes f := by
  let r := fun n : ℕ => ((n : ℝ) + 1)⁻¹
  have hr : ∀ n, 0 < r n := fun n => by dsimp [r]; positivity
  have hr0 : Tendsto r atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have hM : Regular 1 := by simp [Regular]
  obtain ⟨k,z,t,σ,P,hmax,_,hz,ht,_,_,hσ,hconv,hP,_,hn⟩ :=
    juliaRescaling f hd 1 hM a (by rw [mobiusMap_one]; exact hJ) r hr hr0
  let F : ℕ → ℂ → S := fun n w =>
    RatdefsSpec.ratIterate f (k (σ n)) (sphereFinite (z (σ n) + (t (σ n) : ℂ) * w))
  have hF : HolomorphicConvergence (M := .plane) (N := .sphere) atTop
      (fun _ => univ) F univ P := by
    simpa only [mobiusMap_one, Function.comp_def, id_eq, F] using hconv
  have hnP : ComponentwiseNonconstant univ P := by
    intro x _ h
    exact hn ⟨P x,funext fun y => h (by simp [connectedComponentIn_univ])⟩
  have hm : ∀ᵐ y ∂sphericalArea.restrict univ, ‖μ y‖ ≤ 1 :=
    hμ.2.mono fun _ h => h.elim (fun e => e ▸ zero_le_one) le_of_eq
  have : IsFiniteMeasure sphericalArea := ⟨by
    rw [sphericalArea_total]
    exact ENNReal.ofReal_lt_top⟩
  have hL : ModelCoefficientTendstoLocallyL1 (M := .sphere)
      atTop (fun _ : ℕ => univ) (fun _ => (μ : S → ℂ)) univ μ := by
    refine ⟨fun K _ _ => Eventually.of_forall fun _ => subset_univ K, ?_⟩
    intro K hK _
    have hi : IntegrableOn (μ : S → ℂ) K sphericalArea := by
      apply Integrable.mono' (integrable_const (1 : ℝ)) μ.measurable.aestronglyMeasurable
      exact ae_restrict_of_ae_restrict_of_subset (subset_univ K) hm
    exact ⟨hi, Eventually.of_forall fun _ => hi, by simp⟩
  have htrans := baseTransport (M := .plane) (N := .sphere) (fun _ => μ) μ hF hnP
    isOpen_univ (mapsTo_univ _ _) ⟨1,zero_le_one,Eventually.of_forall fun _ => hm⟩ hL
  have hlim := zoomPull hμ hW ha hq he (hz.comp hσ.tendsto_atTop) (ht.comp hσ.tendsto_atTop)
    (fun n => (hmax (σ n)).2.2.1)
  refine flexibleOfConstantPull (P := P) hP hnP hd hμ hne ?_
  apply localL1_unique (M := .plane) isOpen_univ htrans hlim
  refine Eventually.of_forall fun n => ?_
  simp only [preimage_univ, inter_univ]
  exact pullZoom hμ (k (σ n)) (z (σ n)) (t (σ n)) (hmax (σ n)).2.2.1

end YeChenII.PlanePair
namespace YeChenII
open PlanePair

theorem cl_forward_conditional :
    IndRegularSpec.regularJuliaField_type → ClForwardSpec.cl_forward_type := by
  intro regular d hd f v hv hvne
  let μ := normalizeSphereCoefficient v
  have hμ : FieldsSpec.NormalizedJuliaField hd f μ := normalizeJuliaField hd f v hv
  have hμne : μ ≠ 0 := by
    intro hz
    apply hvne
    apply AEEqFun.ext
    have hzero : (μ : S → ℂ) =ᵐ[sphericalArea.restrict univ] (fun _ => 0) := by
      rw [hz]
      exact AEEqFun.coeFn_zero
    refine EventuallyEq.trans ?_ AEEqFun.coeFn_zero.symm
    filter_upwards [ae_restrict_of_ae (normalizeSphereCoefficient_ae v), hzero] with z hnorm h0
    exact hnorm.1.mp h0
  obtain ⟨U,ν,hUn,hreg,hμν⟩ := regular hd f μ hμ hμne
  obtain ⟨a,W,q,hJ,hW,ha,hq,hne,he⟩ := finitePatch hμ hUn hreg hμν
  exact rescale hμ hJ hW ha hq hne he

theorem cl_forward : ClForwardSpec.cl_forward_type :=
  cl_forward_conditional regularJuliaField

end YeChenII
end

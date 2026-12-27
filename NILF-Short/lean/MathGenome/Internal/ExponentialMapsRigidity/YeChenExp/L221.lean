import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.L221
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LGroupCharts
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LReturns
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LInitialIso
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Orbit
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LSameEntry
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CLift
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.ExpLaws
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MAutomorphism
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LFixedLift
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LSameEntry
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal Function Topology Asymptotics

namespace YeChenExp

open Specs.YeChenExp.Base (planeArea unitDisk disk)
open Specs.YeChenExp.LFixedLift (QualifyingVisit)
open Specs.YeChenExp.CLiftDef (CLiftChart CLiftData endpoint)
open Specs.YeChenExp
open Specs.YeChenExp.LLiftData (LiftLebesgueSet)

private theorem qualifyingVisits_nullMeasurable
    {param w : ℂ} {E V : Set ℂ} {r η : ℝ}
    (hE : NullMeasurableSet E planeArea) (hV : IsOpen V) :
    NullMeasurableSet {x | ∃ k, QualifyingVisit param E V r w η x k} planeArea := by
  have hcont (k : ℕ) : Continuous (((Specs.YeChenExp.Exp.f param)^[k])) :=
    (show Differentiable ℂ _ from fun x => (hasDerivAt_iterate param k x).differentiableAt).continuous
  have hmeas (k : ℕ) : MeasurableSet
      {x : ℂ | ((Specs.YeChenExp.Exp.f param)^[k]) x / (r : ℂ) ∈ V ∧
        ∀ j ≤ k, ‖((Specs.YeChenExp.Exp.f param)^[j]) x‖ / r ≥ ‖w‖ - η} := by
    have h₁ : MeasurableSet ((fun x => ((Specs.YeChenExp.Exp.f param)^[k]) x / (r : ℂ)) ⁻¹' V) :=
      (hV.preimage ((hcont k).div_const _)).measurableSet
    have h₂ (j : ℕ) : MeasurableSet
        {x : ℂ | ‖w‖ - η ≤ ‖((Specs.YeChenExp.Exp.f param)^[j]) x‖ / r} :=
      (isClosed_le continuous_const ((hcont j).norm.div_const _)).measurableSet
    have heq : {x : ℂ | ∀ j ≤ k, ‖w‖ - η ≤ ‖((Specs.YeChenExp.Exp.f param)^[j]) x‖ / r} =
        ⋂ j : {j : ℕ // j ≤ k}, {x : ℂ | ‖w‖ - η ≤ ‖((Specs.YeChenExp.Exp.f param)^[j.val]) x‖ / r} := by
      ext x
      simp
    apply h₁.inter
    exact (congrArg (fun S : Set ℂ => MeasurableSet S) heq).mpr (MeasurableSet.iInter fun j => h₂ j.val)
  have heq : {x | ∃ k, QualifyingVisit param E V r w η x k} =
      ⋃ k : ℕ, E ∩ {x : ℂ | ((Specs.YeChenExp.Exp.f param)^[k]) x / (r : ℂ) ∈ V ∧
        ∀ j ≤ k, ‖((Specs.YeChenExp.Exp.f param)^[j]) x‖ / r ≥ ‖w‖ - η} := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, QualifyingVisit]
  rw [heq]
  exact NullMeasurableSet.iUnion fun k => hE.inter (hmeas k).nullMeasurableSet

private theorem firstEntry_fiber_measurable {f : ℂ → ℂ} (hf : Continuous f)
    {D : Set ℂ} (hD : IsOpen D) (s : ℕ) :
    MeasurableSet {x | (f^[s]) x ∈ D ∧ ∀ j < s, (f^[j]) x ∉ D} := by
  have hm (j : ℕ) : MeasurableSet ((f^[j]) ⁻¹' D) :=
    (hD.preimage (hf.iterate j)).measurableSet
  have heq : {x | ∀ j < s, (f^[j]) x ∉ D} =
      ⋂ j : Fin s, ((f^[j.val]) ⁻¹' D)ᶜ := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter, mem_compl_iff, mem_preimage]
    exact ⟨fun h j => h j.val j.isLt, fun h j hj => h ⟨j, hj⟩⟩
  apply (hm s).inter
  exact (congrArg (fun S : Set ℂ => MeasurableSet S) heq).mpr (MeasurableSet.iInter fun j => (hm j.val).compl)

private theorem area_of_lift_charts
    {param : ℂ} {D A : Set ℂ} {φ : ℂ → ℂ} {M L R : ℝ}
    (hM : 1 < M) (hA : NullMeasurableSet A planeArea)
    (hφ : D12Complex.HolomorphicOn D φ) (hmaps : MapsTo φ D unitDisk)
    (s : A → ℕ)
    (hs : ∀ x : A, ((Specs.YeChenExp.Exp.f param)^[s x]) x ∈ D ∧
      ∀ j < s x, ((Specs.YeChenExp.Exp.f param)^[j]) x ∉ D)
    (C : ∀ x : A, CLiftChart M (((Specs.YeChenExp.Exp.f param)^[s x]) ⁻¹' D)
      (φ ∘ ((Specs.YeChenExp.Exp.f param)^[s x])) x)
    (hentry : ∀ x : A, ∀ j < s x, ((Specs.YeChenExp.Exp.f param)^[j]) ((C x).J (M : ℂ)) ∉ D)
    (hR : ∀ x : A, (C x).J (M : ℂ) ∈ disk 0 R)
    (hJac : ∀ x : A, L ≤ M * ‖deriv (C x).J (M : ℂ) / deriv (C x).J 1‖ ^ 2) :
    ENNReal.ofReal L * planeArea A ≤ planeArea (disk 0 R) := by
  classical
  let f := Specs.YeChenExp.Exp.f param
  have hdiff (j : ℕ) : Differentiable ℂ (f^[j]) :=
    fun x => (hasDerivAt_iterate param j x).differentiableAt
  have hunique {x : ℂ} {i j : ℕ}
      (hi : (f^[i]) x ∈ D ∧ ∀ t < i, (f^[t]) x ∉ D)
      (hj : (f^[j]) x ∈ D ∧ ∀ t < j, (f^[t]) x ∉ D) : i = j :=
    le_antisymm (le_of_not_gt fun h => hi.2 _ h hj.1)
      (le_of_not_gt fun h => hj.2 _ h hi.1)
  let data : CLiftData M ℕ := {
    one_lt := hM
    A := A
    measurable_A := hA
    label := s
    measurable_fiber := by
      intro j
      have heq : {x : ℂ | ∃ hx : x ∈ A, s ⟨x, hx⟩ = j} =
          A ∩ {x | (f^[j]) x ∈ D ∧ ∀ t < j, (f^[t]) x ∉ D} := by
        ext x
        constructor
        · rintro ⟨hx, rfl⟩
          exact ⟨hx, hs ⟨x, hx⟩⟩
        · rintro ⟨hx, hj⟩
          exact ⟨hx, hunique (hs ⟨x, hx⟩) hj⟩
      rw [heq]
      exact hA.inter (firstEntry_fiber_measurable (by simpa using (hdiff 1).continuous) hφ.1 j).nullMeasurableSet
    U := fun j => (f^[j]) ⁻¹' D
    G := fun j => φ ∘ (f^[j])
    holomorphic := fun j => ⟨hφ.1.preimage (hdiff j).continuous,
      fun x hx => (hφ.2 _ hx).comp x (hdiff j x)⟩
    into_disk := fun _ _ hx => hmaps hx
    input_mem := fun x => (hs x).1
    chart := C }
  have hout (x : A) : (f^[s x]) (endpoint data x) ∈ D := by
    exact (C x).mapsTo ((C x).segment_subset ⟨M, ⟨hM.le, le_rfl⟩, rfl⟩)
  have hlabel (x y : A) (hxy : endpoint data x = endpoint data y) : s x = s y := by
    apply hunique (x := endpoint data x) ⟨hout x, hentry x⟩
    rw [hxy]
    exact ⟨hout y, hentry y⟩
  obtain ⟨_, _, _, hw, hbound⟩ := YeChenExp.CLiftData.lift_area data (disk 0 R) hlabel
    (fun _ ⟨x, hx⟩ => hx ▸ hR x) Metric.isOpen_ball.measurableSet.nullMeasurableSet
  let weight := fun x : ℂ => if hx : x ∈ A then
    ENNReal.ofReal (‖deriv (C ⟨x, hx⟩).J (M : ℂ) / deriv (C ⟨x, hx⟩).J 1‖ ^ 2) else 0
  change ENNReal.ofReal M * (∫⁻ x in A, weight x ∂planeArea) ≤ _ at hbound
  calc
    ENNReal.ofReal L * planeArea A = ∫⁻ _ in A, ENNReal.ofReal L ∂planeArea := by
      rw [lintegral_const, Measure.restrict_apply_univ]
    _ ≤ ∫⁻ x in A, ENNReal.ofReal M * weight x ∂planeArea := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem₀ hA] with x hx
      rw [show weight x = ENNReal.ofReal
          (‖deriv (C ⟨x, hx⟩).J (M : ℂ) / deriv (C ⟨x, hx⟩).J 1‖ ^ 2) from dite_eq_left hx,
        ← ENNReal.ofReal_mul (zero_le_one.trans hM.le)]
      exact ENNReal.ofReal_le_ofReal (hJac ⟨x, hx⟩)
    _ ≤ planeArea (disk 0 R) := by
      rw [lintegral_const_mul'' _ (show AEMeasurable weight (planeArea.restrict A) from hw.restrict)]
      exact hbound

private theorem area_tendsto_zero_of_stretch_bound
    {ι : Type} {l : Filter ι} {A : ι → Set ℂ} {B : Set ℂ}
    (hB : planeArea B ≠ ∞)
    (h : ∀ L : ℝ, 0 < L → ∀ᶠ i in l, ENNReal.ofReal L * planeArea (A i) ≤ planeArea B) :
    Tendsto (fun i => planeArea (A i)) l (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  by_cases htop : ε = ∞
  · simp [htop]
  have he : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' htop
  let L : ℝ := (planeArea B).toReal / ε.toReal + 1
  have hL : 0 < L := by dsimp [L]; positivity
  have hlarge : planeArea B < ENNReal.ofReal L * ε := by
    rw [← ENNReal.ofReal_toReal htop, ← ENNReal.ofReal_mul hL.le,
      ← ENNReal.ofReal_toReal hB]
    apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).2
    dsimp [L]
    rw [add_mul, div_mul_cancel₀ _ he.ne']
    linarith
  exact (h L hL).mono fun i hi => le_of_not_gt fun ht =>
    (not_lt_of_ge hi) (hlarge.trans_le (by gcongr))

private theorem eventually_forall_of_sequences
    {l : Ultrafilter ℕ} {P Q : ℕ → ℂ → ℕ → ℕ → Prop}
    (h : ∀ (x : ℕ → ℂ) (k s : ℕ → ℕ),
      (∀ᶠ i in l.toFilter, P i (x i) (k i) (s i)) →
      ∀ᶠ i in l.toFilter, Q i (x i) (k i) (s i)) :
    ∀ᶠ i in l.toFilter, ∀ x k s, P i x k s → Q i x k s := by
  classical
  by_contra hn
  have hbad : ∀ᶠ i in l.toFilter, ∃ x k s, P i x k s ∧ ¬ Q i x k s :=
    (Ultrafilter.eventually_not.mpr hn).mono fun i hi => by push Not at hi; exact hi
  let tuple (i : ℕ) : ℂ × ℕ × ℕ :=
    if hi : ∃ t : ℂ × ℕ × ℕ, P i t.1 t.2.1 t.2.2 ∧ ¬ Q i t.1 t.2.1 t.2.2
    then hi.choose else (0, 0, 0)
  have ht : ∀ᶠ i in l.toFilter, P i (tuple i).1 (tuple i).2.1 (tuple i).2.2 ∧
      ¬ Q i (tuple i).1 (tuple i).2.1 (tuple i).2.2 := by
    filter_upwards [hbad] with i hi
    have hex : ∃ t : ℂ × ℕ × ℕ, P i t.1 t.2.1 t.2.2 ∧ ¬ Q i t.1 t.2.1 t.2.2 := by
      obtain ⟨x, k, s, h⟩ := hi
      exact ⟨(x, k, s), h⟩
    simpa only [tuple, dite_eq_left hex] using hex.choose_spec
  have hgood := h (fun i => (tuple i).1) (fun i => (tuple i).2.1)
    (fun i => (tuple i).2.2) (ht.mono fun _ hi => hi.1)
  exact (ht.and hgood).exists.elim fun _ hi => hi.1.2 hi.2

open Specs.YeChenExp.CDepthDef (depthAngle depthDelta depthHalfPlane depthLogChart)
open Specs.YeChenExp.L213 (StretchNeighborhood)


open private stretch_neighborhood_segment logLift_equations from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.L213
private theorem chart_of_stretch {param z x : ℂ} {s : ℕ} {D W : Set ℂ}
    {φ ψ J : ℂ → ℂ} {M : ℝ}
    (hφ : D12Complex.BiholomorphicPair D unitDisk φ ψ)
    (hhalf : W ⊆ depthHalfPlane) (hseg : Complex.ofReal '' Icc (1 : ℝ) M ⊆ W)
    (hδ : 0 < depthDelta φ z) (hone : J 1 = x) (hun : Specs.YeChenExp.Base.UnivalentOn W J)
    (heq : EqOn (((Specs.YeChenExp.Exp.f param)^[s]) ∘ J) (depthLogChart φ ψ z) W) :
    ∃ C : CLiftChart M (((Specs.YeChenExp.Exp.f param)^[s]) ⁻¹' D)
      (φ ∘ ((Specs.YeChenExp.Exp.f param)^[s])) x, C.J = J := by
  have h := logLift_equations hφ hhalf hδ heq
  exact ⟨⟨depthAngle φ z, depthDelta φ z, hδ, W, J, hseg, hun,
    h.1, hone, h.2⟩, rfl⟩


private theorem area_vanishes_from_lifted_stretches
    {l : Ultrafilter ℕ} {param : ℂ} {A D : ℕ → Set ℂ}
    {φ ψ : ℕ → ℂ → ℂ} {R : ℝ}
    (hA : ∀ i, NullMeasurableSet (A i) planeArea)
    (hR : ∀ i, A i ⊆ disk 0 R)
    (hD : ∀ᶠ i in l.toFilter, D12Complex.BiholomorphicPair (D i) unitDisk (φ i) (ψ i))
    (hfirst : ∀ᶠ i in l.toFilter, ∀ x ∈ A i,
      ∃ s, ((Specs.YeChenExp.Exp.f param)^[s]) x ∈ D i ∧
        ∀ j < s, ((Specs.YeChenExp.Exp.f param)^[j]) x ∉ D i)
    (hseq : ∀ (x : ℕ → ℂ) (s : ℕ → ℕ),
      (∀ᶠ i in l.toFilter, x i ∈ A i ∧
        ((Specs.YeChenExp.Exp.f param)^[s i]) (x i) ∈ D i ∧
        ∀ j < s i, ((Specs.YeChenExp.Exp.f param)^[j]) (x i) ∉ D i) →
      let f := Specs.YeChenExp.Exp.f param
      let z := fun i => (f^[s i]) (x i)
      ∃ J : ℕ → ℂ → ℂ,
        (∀ᶠ i in l.toFilter, 0 < depthDelta (φ i) (z i)) ∧
        (∀ W, StretchNeighborhood W → ∀ᶠ i in l.toFilter,
          J i 1 = x i ∧ Specs.YeChenExp.Base.UnivalentOn W (J i) ∧
          EqOn ((f^[s i]) ∘ J i) (depthLogChart (φ i) (ψ i) (z i)) W) ∧
        ∀ M : ℝ, 1 < M →
          (∀ᶠ i in l.toFilter, ∀ j < s i, (f^[j]) (J i (M : ℂ)) ∉ D i) ∧
          Tendsto (fun i => J i (M : ℂ) - x i) l.toFilter (𝓝 0) ∧
          (∃ F : ℕ → ℂ → ℂ,
            (∀ᶠ i in l.toFilter, Specs.YeChenExp.Base.Jac (F i) (x i) =
              M * ‖deriv (J i) (M : ℂ) / deriv (J i) 1‖ ^ 2) ∧
            Tendsto (fun i => Specs.YeChenExp.Base.Jac (F i) (x i)) l.toFilter (𝓝 M))) :
    Tendsto (fun i => planeArea (A i)) l.toFilter (𝓝 0) := by
  classical
  let f := Specs.YeChenExp.Exp.f param
  let First (i : ℕ) (x : ℂ) (s : ℕ) :=
    (f^[s]) x ∈ D i ∧ ∀ j < s, (f^[j]) x ∉ D i
  apply area_tendsto_zero_of_stretch_bound (B := disk 0 (R + 1))
    (show planeArea (disk 0 (R + 1)) ≠ ∞ from measure_ball_ne_top)
  intro L hL
  let M := L + 1
  have hM : 1 < M := by dsimp [M]; linarith
  let W := {w : ℂ | (1 / 2 : ℝ) < w.re} ∩ Metric.ball 0 (M + 1)
  obtain ⟨hW, _, hseg⟩ := stretch_neighborhood_segment (d := 1 / 2) (B := M + 1)
    hM (by norm_num) (by norm_num) (by linarith)
  let Good (i : ℕ) (x : ℂ) (s : ℕ) :=
    ∃ C : CLiftChart M ((f^[s]) ⁻¹' D i) (φ i ∘ (f^[s])) x,
      (∀ j < s, (f^[j]) (C.J (M : ℂ)) ∉ D i) ∧
      C.J (M : ℂ) ∈ disk 0 (R + 1) ∧
      L ≤ M * ‖deriv C.J (M : ℂ) / deriv C.J 1‖ ^ 2
  have hunif := eventually_forall_of_sequences (l := l)
    (P := fun i x (_ : ℕ) s => x ∈ A i ∧ First i x s)
    (Q := fun i x (_ : ℕ) s => Good i x s) (by
      intro x _ s hx
      obtain ⟨J, hδ, hJ, hN⟩ := hseq x s hx
      obtain ⟨hentry, hnear, F, hjac, hconv⟩ := hN M hM
      have hnorm : ∀ᶠ i in l.toFilter, ‖J i (M : ℂ) - x i‖ < 1 :=
        (hnear.eventually (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)).mono
          fun i hi => mem_ball_zero_iff.mp hi
      have hjacLower : ∀ᶠ i in l.toFilter, L < Specs.YeChenExp.Base.Jac (F i) (x i) :=
        hconv.eventually (Ioi_mem_nhds (by dsimp [M]; linarith))
      filter_upwards [hδ, hJ W hW, hD, hentry, hx, hnorm, hjac, hjacLower]
        with i hδi hJi hDi hentryi hxi hni hji hli
      have hhalf : W ⊆ depthHalfPlane := subset_closure.trans hW.2.2.2
      obtain ⟨C, hC⟩ := chart_of_stretch hDi hhalf hseg hδi hJi.1 hJi.2.1 hJi.2.2
      refine ⟨C, ?_⟩
      rw [hC]
      refine ⟨hentryi, ?_, (hji ▸ hli).le⟩
      change J i (M : ℂ) ∈ Metric.ball 0 (R + 1)
      rw [mem_ball_zero_iff]
      have hxiR : ‖x i‖ < R := mem_ball_zero_iff.mp (hR i hxi.1)
      calc
        ‖J i (M : ℂ)‖ = ‖(J i (M : ℂ) - x i) + x i‖ := by rw [sub_add_cancel]
        _ ≤ ‖J i (M : ℂ) - x i‖ + ‖x i‖ := norm_add_le _ _
        _ < R + 1 := by linarith)
  filter_upwards [hD, hfirst, hunif] with i hDi hsi hui
  have hex (x : A i) : ∃ s, First i x s := hsi x x.property
  let s := fun x => (hex x).choose
  have hs (x : A i) : First i x (s x) := (hex x).choose_spec
  have hgood (x : A i) : Good i x (s x) := hui x 0 (s x) ⟨x.property, hs x⟩
  choose C hentry htarget hlower using hgood
  exact area_of_lift_charts hM (hA i) hDi.1 hDi.2.2.1 s hs C hentry htarget hlower


open Specs.YeChenExp LReturns Limits LComponentData CPuzzleDef LLiftData L213
open CDepthDef CReturnDef CAnnulusDef LInnerKernel LLiftNormalization

open private band_depth_coordinates from
  MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LFixedLift

/-- Assemble the two frozen dynamical premises in the supplied translation
coordinates. The rotation comparison must apply to the very disk and
coordinate selected by the first-entry premise. -/
private theorem fixed_disk_vanishing_area_in_chart
    (lift : LFixedLift.fixed_disk_first_entry_lift_type)
    (same : LSameEntry.fixed_disk_same_entry_type)
    {param : ℂ} {μ : ℂ → ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ}
    {d : ℕ → ℕ} {mark : ℂ} {Γ E : Set ℂ} {R : ℝ}
    (hd : LComponentData param μ U r d mark) (hΓ : PuzzleBoundary param Γ)
    (hR : E ⊆ disk 0 R) (hE : NullMeasurableSet E planeArea)
    (hLeb : LiftLebesgueSet μ E)
    {G : AddSubgroup (SignedTime U)}
    (hG : (G : Set (SignedTime U)) = signedReturnTimes param U r (returnComponent param U r d mark))
    {P Q : ℂ → ℂ} {β : G →+ ℝ}
    (hP : D12Complex.BiholomorphicPair depthHalfPlane (returnComponent param U r d mark) P Q)
    (hβ : Function.Injective β) (hnd : ¬ DiscreteTopology (range β))
    (htrans : ∀ t : G,
      EqOn (Q ∘ LAut.toPlaneMap (returnAutomorphism param U r (returnComponent param U r d mark) t) ∘ P)
        (fun Z => Z + (β t : ℂ) * Complex.I) depthHalfPlane) :
    ∀ w ∈ returnComponent param U r d mark, ∃ (V : Set ℂ) (η : ℝ),
      IsOpen V ∧ w ∈ V ∧ IsCompact (closure V) ∧
      closure V ⊆ returnComponent param U r d mark ∧
      0 < η ∧ η < ‖w‖ ∧
      let A := fun i => {x | ∃ k, QualifyingVisit param E V (r i) w η x k}
      (∀ i, NullMeasurableSet (A i) planeArea) ∧
      Tendsto (fun i => planeArea (A i)) (freeFilter U) (𝓝 0) := by
  intro w hw
  let f := Specs.YeChenExp.Exp.f param
  let Z := Q w
  have hZ : 0 < Z.re := hP.2.2.2.1 hw
  have hPw : P Z = w := hP.2.2.2.2.2 hw
  let X := Z.re / 4
  let Xminus := Z.re / 8
  let Xplus := 3 * Z.re / 4
  have hm : 0 < Xminus := by dsimp [Xminus]; positivity
  have hmx : Xminus < X := by dsimp [Xminus, X]; linarith
  have hxp : X < Xplus := by dsimp [X, Xplus]; linarith
  have hpZ : Xplus < Z.re := by dsimp [Xplus]; linarith
  have hgap : X < Xplus - X := by dsimp [X, Xplus]; linarith
  obtain ⟨basis, p, q, V, W, center, φ, ψ, η, O,
    hb₀, hb₁, hp, hq, ha, hb, hirr, _, hret, hann, hη, hηw, hO, hwO, hcomp, hcl,
    hentries, _, hLift⟩ :=
    lift hd hΓ hLeb G hG P Q β hP hβ hnd htrans Z Xminus X Xplus hm hmx hxp hpZ hgap
  let a := β (basis 0)
  let b := -β (basis 1)
  let D := fun y i => annulusInnerDisk
    (annulusPhi f (fun z => (r i : ℂ) * P z) (V i) (W i) (p i) (q i) a b) y
  let A := fun i => {x | ∃ k, QualifyingVisit param E O (r i) w η x k}
  have hmeas i : NullMeasurableSet (A i) planeArea := qualifyingVisits_nullMeasurable hE hO
  refine ⟨O, η, hO, hPw ▸ hwO, hcomp, ?_, hη, hPw ▸ hηw, hmeas, ?_⟩
  · apply hcl.trans
    rintro _ ⟨z, hz, rfl⟩
    exact hP.2.2.1 ((hm.trans hmx).trans (hxp.trans hz))
  obtain ⟨_, _, _, _, _, hH, hHpos, hrotate⟩ :=
    band_depth_coordinates (U := U) (V := V) (W := W) hret (hm.trans hmx) hxp hann
  have hrot := hrotate center φ ψ
    (hentries.mono fun _ hi => ⟨hi.2.2.1, hi.2.2.2.2.1⟩)
  have hcoord : ∀ᶠ i in freeFilter U, D12Complex.BiholomorphicPair (D X i) unitDisk (φ i) (ψ i) :=
    hentries.mono fun _ hi => hi.2.2.1.2.1
  apply area_vanishes_from_lifted_stretches (l := U.1) (A := A) hmeas
    (fun _ _ hx => hR hx.choose_spec.1) hcoord
  · filter_upwards [hentries] with i hi x hx
    obtain ⟨k, hk⟩ := hx
    rw [← hPw] at hk
    obtain ⟨_, s, _, _, hs⟩ := hi.2.2.2.2.2 x k hk
    exact ⟨s, hs.2.1, fun j hj => (hs.2.2 j hj).1⟩
  · intro x s hsource
    classical
    let k (i : ℕ) : ℕ := if hx : x i ∈ A i then hx.choose else 0
    have hchoice : ∀ᶠ i in freeFilter U,
        (QualifyingVisit param E O (r i) (P Z) η (x i) (k i) ∧
          IsFirstLiftEntry param (D X i) (r i) (‖P Z‖ - η) (x i) (s i) ((f^[s i]) (x i))) ∧
          ∀ j < s i, (f^[j]) (x i) ∉ closure (D Xminus i) \ D Xplus i := by
      filter_upwards [hentries, hsource] with i hi hxi
      have hk : QualifyingVisit param E O (r i) (P Z) η (x i) (k i) := by
        rw [hPw]
        simpa only [k, dite_eq_left hxi.1] using hxi.1.choose_spec
      obtain ⟨hband, t, ht₀, _, ht⟩ := hi.2.2.2.2.2 _ _ hk
      have he : t = s i := le_antisymm
        (le_of_not_gt fun h => (ht.2.2 _ h).1 hxi.2.1)
        (le_of_not_gt fun h => hxi.2.2 _ h ht.2.1)
      subst t
      exact ⟨⟨hk, ht⟩, fun j hj => hband j (hj.le.trans ht₀)⟩
    obtain ⟨κ, hκ, hlim, hδ, hδpos, J, hJ, hJN⟩ :=
      hLift x k s (hchoice.mono fun _ hn => hn.1)
    have hbefore : ∀ᶠ i in freeFilter U,
        0 < depthDelta (φ i) ((f^[s i]) (x i)) ∧ x i ∈ E ∧ (f^[s i]) (x i) ∈ D X i ∧
        ∀ j < s i, (f^[j]) (x i) ∉ D X i ∧
          (f^[j]) (x i) ∉ closure (D Xminus i) \ D Xplus i := by
      filter_upwards [hδpos, hchoice] with i hδi ⟨⟨hv, ht⟩, hband⟩
      exact ⟨hδi.1, hv.1, ht.2.1, fun j hj => ⟨(ht.2.2 j hj).1, hband j hj⟩⟩
    refine ⟨J, hδpos.mono (fun _ hi => hi.1),
      fun B hB => (hJ B hB).mono fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1⟩, ?_⟩
    intro M hM
    have hsame := same hd hΓ hLeb G hG P Q β hP hβ hnd htrans basis p q
      hb₀ hb₁ hp hq ha hb hirr V W Xminus X Xplus hm hmx hxp hgap hret hann φ ψ
      (hcoord.and hHpos) hH hrot M hM x s J κ hκ hlim.2.1 hδ hbefore hJ
    obtain ⟨hnear, F, hF, hconv⟩ := hJN M hM
    exact ⟨hsame.mono (fun _ hi => hi.2), hnear, F, hF.mono (fun _ hi => hi.2.2.2.1), hconv⟩


-- The centralizer now supplies a single chart for the whole group.
open private upper_to_right from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.DiskAut
open private translation_chart commute_conjugate from
  MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LGroupCharts
open D12Complex.HalfplaneAutomorphisms (pair_comp pair_symm)

/-- The parabolic centralizer gives a single coordinate and an additive
displacement function on any group of signed times acting isomorphically. -/
private theorem parabolic_signed_time_chart
    {A : Set ℂ} {G : Subgroup (Aut A)} {S : Type*} [AddGroup S]
    (e : Multiplicative S ≃* G)
    (hcomm : ∀ g k : G, g * k = k * g)
    (hnd : ¬ DiscreteTopology G)
    (hpara : ∀ g : G, g ≠ 1 → Specs.YeChenExp.L221.IsParabolic (g : Aut A)) :
    ∃ (P Q : ℂ → ℂ) (β : S →+ ℝ),
      D12Complex.BiholomorphicPair depthHalfPlane A P Q ∧
      Function.Injective β ∧ ¬ DiscreteTopology (range β) ∧
      ∀ t : S, EqOn (Q ∘ LAut.toPlaneMap (e (Multiplicative.ofAdd t) : Aut A) ∘ P)
        (fun z => z + (β t : ℂ) * Complex.I) depthHalfPlane := by
  classical
  have hne : ∃ g : G, g ≠ 1 := by
    by_contra! h
    let : Subsingleton G := ⟨fun g k => (h g).trans (h k).symm⟩
    exact hnd inferInstance
  obtain ⟨g, hg⟩ := hne
  obtain ⟨P, Q, b, hb, hPQ, hPg⟩ := hpara g hg
  let ℍ := D12Complex.upperHalfPlane
  let U : ℂ → ℂ := fun z => Complex.I * Q z
  let V : ℂ → ℂ := fun z => P (-Complex.I * z)
  have hUV : D12Complex.BiholomorphicPair A ℍ U V :=
    pair_comp (pair_symm hPQ) (pair_symm upper_to_right)
  obtain ⟨C, _, _, hconj⟩ := MAutomorphism.chart_conjugacy hUV
  have hbase : EqOn (LAut.toPlaneMap (C (g : Aut A))) (fun z => z + ((-b : ℝ) : ℂ)) ℍ := by
    apply (hconj (g : Aut A) _).1
    intro x hx
    have hq := hPQ.2.2.2.1 hx
    have hq' : Q x + (b : ℂ) * Complex.I ∈ depthHalfPlane := by
      change 0 < (Q x + (b : ℂ) * Complex.I).re
      change 0 < (Q x).re at hq
      simpa [Complex.mul_re] using hq
    have hgx := hPg (Q x) hq
    rw [hPQ.2.2.2.2.2 hx] at hgx
    change Complex.I * Q (LAut.toPlaneMap (g : Aut A) x) =
      Complex.I * Q x + ((-b : ℝ) : ℂ)
    rw [hgx, hPQ.2.2.2.2.1 hq', Complex.ofReal_neg]
    calc
      Complex.I * (Q x + (b : ℂ) * Complex.I) =
          Complex.I * Q x + (b : ℂ) * (Complex.I * Complex.I) := by ring
      _ = _ := by simp
  have hfam (k : G) : ∃ a : ℝ, EqOn (Q ∘ LAut.toPlaneMap (k : Aut A))
      (fun z => Q z + (a : ℂ) * Complex.I) A := by
    obtain ⟨a, ha⟩ := (MAutomorphism.parabolic_centralizer _ _ (-b)
      (neg_ne_zero.mpr hb) hbase).mp (commute_conjugate hcomm C k g)
    have hx := (hconj (k : Aut A) (fun z => z + (a : ℂ))).mpr ha
    refine ⟨-a, fun z hz => ?_⟩
    have hc : Complex.I * Q (LAut.toPlaneMap (k : Aut A) z) =
        Complex.I * Q z + (a : ℂ) := hx hz
    change Q (LAut.toPlaneMap (k : Aut A) z) = Q z + ((-a : ℝ) : ℂ) * Complex.I
    apply mul_left_cancel₀ Complex.I_ne_zero
    rw [hc, Complex.ofReal_neg]
    calc
      _ = Complex.I * Q z + (a : ℂ) * (Complex.I * Complex.I) * (-1) := by simp
      _ = _ := by ring
  have hS : depthHalfPlane.Nonempty := ⟨1, by change 0 < (1 : ℂ).re; simp⟩
  obtain ⟨β, hi, hn, hβ⟩ := translation_chart (pair_symm hPQ) hS hnd hfam e
  exact ⟨P, Q, β, hPQ, hi, hn, hβ⟩


-- The choice of chart precedes the choice of the marked disk.
/-- Closing the signed-time and fixed-section inputs gives the original
Proposition 22.1 statement, with the chart chosen from parabolicity. -/
private theorem fixed_disk_area_with_return_laws
    (lift : LFixedLift.fixed_disk_first_entry_lift_type)
    (same : LSameEntry.fixed_disk_same_entry_type)
    {param μ U r d mark Γ E R} :
    LComponentData param μ U r d mark → PuzzleBoundary param Γ →
    (∀ g : returnGroup param U r (returnComponent param U r d mark), g ≠ 1 →
      L221.IsParabolic (g : LAut.Aut (returnComponent param U r d mark))) →
    E ⊆ disk 0 R → NullMeasurableSet E planeArea → LiftLebesgueSet μ E →
    ∀ w ∈ returnComponent param U r d mark, ∃ (V : Set ℂ) (η : ℝ),
      IsOpen V ∧ w ∈ V ∧ IsCompact (closure V) ∧ closure V ⊆ returnComponent param U r d mark ∧
      0 < η ∧ η < ‖w‖ ∧
      (∀ n, NullMeasurableSet {x | ∃ k, QualifyingVisit param E V (r n) w η x k} planeArea) ∧
      Tendsto (fun n => planeArea {x | ∃ k, QualifyingVisit param E V (r n) w η x k})
        (Limits.freeFilter U) (𝓝 0) := by
  intro hData hΓ hpara hR hE hLeb
  let A := returnComponent param U r d mark
  have hA := returnComponent_isDomain hData.2.2.2.2.1
  obtain ⟨⟨G, hG, e, he⟩, hcomm, _⟩ :=
    signedReturnTimes_group hData.1 hData.2.1 hA.2.1 hA.1
  obtain ⟨P, Q, β, hPQ, hβ, hβnd, hconj⟩ :=
    parabolic_signed_time_chart e hcomm hData.2.2.2.2.2.2.2.2.2.2.1 hpara
  have htrans (t : G) :
      EqOn (Q ∘ LAut.toPlaneMap (returnAutomorphism param U r A t) ∘ P)
        (fun z => z + (β t : ℂ) * Complex.I) depthHalfPlane := by
    change EqOn (Q ∘ LAut.toPlaneMap
      (LReturns.returnAutomorphism param U r (LReturns.returnComponent param U r d mark) t) ∘ P)
      (fun z => z + (β t : ℂ) * Complex.I) depthHalfPlane
    simpa only [he t] using hconj t
  exact fixed_disk_vanishing_area_in_chart lift same hData hΓ hR hE hLeb hG hPQ hβ hβnd htrans
/-- Proposition 22.1 follows from the signed return-time group and the
first-entry lift and preservation laws on the parabolic component. -/
theorem fixed_disk_vanishing_area_conditional
    (lift : LFixedLift.fixed_disk_first_entry_lift_type)
    (same : LSameEntry.fixed_disk_same_entry_type) :
    Specs.YeChenExp.L221.fixed_disk_vanishing_area_type := by
  intro param μ U r d mark Γ E R hData hΓ A hpara hR hE hLeb w hw
  exact fixed_disk_area_with_return_laws lift same hData hΓ hpara hR hE hLeb w hw

end YeChenExp

theorem _root_.«YeChenExp».«fixed_disk_vanishing_area» : _root_.«Specs».«YeChenExp».«L221».«fixed_disk_vanishing_area_type» :=
  @_root_.«YeChenExp».«fixed_disk_vanishing_area_conditional» (@_root_.«YeChenExp».«fixed_disk_first_entry_lift») (@_root_.«YeChenExp».«fixed_disk_same_entry»)

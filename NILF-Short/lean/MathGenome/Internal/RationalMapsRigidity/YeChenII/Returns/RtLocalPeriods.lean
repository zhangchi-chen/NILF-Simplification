import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtLocalPeriods
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Topology.Algebra.Module.FiniteDimension

open Set Filter
open scoped Topology

namespace YeChenII

private theorem step_into_cell {g : ℝ → ℂ} {ε x : ℝ}
    (hε' : ε < 1 / 4) (hx : x ∈ Ioo (-ε) (1 + ε))
    (hstep : ∀ t ∈ Ioo (-ε) (1 + ε), t + 1 ∈ Ioo (-ε) (1 + ε) →
      g (t + 1) = g t) :
    ∃ t ∈ Icc (0 : ℝ) 1, g t = g x := by
  obtain ⟨hl, hr⟩ := hx
  rcases lt_or_ge x 0 with h | h
  · refine ⟨x + 1, ⟨by linarith, by linarith⟩, ?_⟩
    exact hstep x ⟨hl, hr⟩ ⟨by linarith, by linarith⟩
  rcases le_or_gt x 1 with h' | h'
  · exact ⟨x, ⟨h, h'⟩, rfl⟩
  · refine ⟨x - 1, ⟨by linarith, by linarith⟩, ?_⟩
    simpa using (hstep (x - 1) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩).symm

theorem eqOn_const_of_local_periods :
    RtLocalPeriodsSpec.eqOn_const_of_local_periods_type := by
  classical
  intro U f ξ A B ε hU hf hind hε hε' P hPU hA hB
  let b := basisOfLinearIndependentOfCardEqFinrank hind
    (by simp [Complex.finrank_real_complex])
  let e : ℂ ≃L[ℝ] (Fin 2 → ℝ) := b.equivFun.toContinuousLinearEquiv
  let p (u v : ℝ) := ξ + u • A + v • B
  have hp (u v : ℝ) : ξ + e.symm ![u, v] = p u v := by
    have hb : ⇑b = ![A, B] := coe_basisOfLinearIndependentOfCardEqFinrank _ _
    change ξ + b.equivFun.symm ![u, v] = p u v
    simp [Module.Basis.equivFun_symm_apply, Fin.sum_univ_two, hb, p, add_assoc]
  let J := Ioo (-ε) (1 + ε)
  have hpP {u v : ℝ} (hu : u ∈ J) (hv : v ∈ J) : p u v ∈ P :=
    ⟨u, v, hu, hv, rfl⟩
  have hcoord (u v : ℝ) : e (p u v - ξ) = ![u, v] := by
    rw [← hp, add_sub_cancel_left, e.apply_symm_apply]
  have hcoords (z : ℂ) : p (e (z - ξ) 0) (e (z - ξ) 1) = z := by
    have hvec (x : Fin 2 → ℝ) : ![x 0, x 1] = x := by
      funext i
      fin_cases i <;> rfl
    rw [← hp, hvec, e.symm_apply_apply, add_sub_cancel]
  have hP : P = (fun z => e (z - ξ) 0) ⁻¹' J ∩ (fun z => e (z - ξ) 1) ⁻¹' J := by
    ext z
    constructor
    · rintro ⟨u, v, hu, hv, rfl⟩
      change e (p u v - ξ) 0 ∈ J ∧ e (p u v - ξ) 1 ∈ J
      rw [hcoord]
      exact ⟨hu, hv⟩
    · rintro ⟨hu, hv⟩
      exact ⟨_, _, hu, hv, (hcoords z).symm⟩
  have hPopen : IsOpen P := by
    rw [hP]
    exact (isOpen_Ioo.preimage ((continuous_apply 0).comp
      (e.continuous.comp (continuous_id.sub continuous_const)))).inter
      (isOpen_Ioo.preimage ((continuous_apply 1).comp
        (e.continuous.comp (continuous_id.sub continuous_const))))
  have hJ {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : u ∈ J :=
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  let K := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  let q (uv : ℝ × ℝ) := p uv.1 uv.2
  have hq : Continuous q :=
    (continuous_const.add (continuous_fst.smul continuous_const)).add
      (continuous_snd.smul continuous_const)
  have hKP : q '' K ⊆ P := by
    rintro z ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    exact hpP (hJ hu) (hJ hv)
  have hwrap : ∀ z ∈ P, ∃ w ∈ q '' K, f w = f z := by
    rintro _ ⟨u, v, hu, hv, rfl⟩
    obtain ⟨a, ha, ea⟩ := step_into_cell (g := fun t => f (p t v)) hε' hu (by
      intro t ht ht'
      have hs : p (t + 1) v = p t v + A := by
        simp only [p, add_smul, one_smul]
        abel
      rw [hs]
      exact hA _ (hpP ht hv) (hs ▸ hpP ht' hv))
    obtain ⟨b', hb, eb⟩ := step_into_cell (g := fun t => f (p a t)) hε' hv (by
      intro t ht ht'
      have hs : p a (t + 1) = p a t + B := by simp only [p, add_smul, one_smul, add_assoc]
      rw [hs]
      exact hB _ (hpP (hJ ha) ht) (hs ▸ hpP (hJ ha) ht'))
    exact ⟨p a b', ⟨(a, b'), ⟨ha, hb⟩, rfl⟩, eb.trans ea⟩
  have hξP : ξ ∈ P := by
    have hz : (0 : ℝ) ∈ J := hJ (left_mem_Icc.mpr zero_le_one)
    simpa [p] using hpP hz hz
  have hd : DifferentiableOn ℂ f U := fun x hx => (hf.2 x hx).differentiableWithinAt
  have hcomp : IsCompact (q '' K) := (isCompact_Icc.prod isCompact_Icc).image hq
  have hne : (q '' K).Nonempty := by
    obtain ⟨w, hw, _⟩ := hwrap ξ hξP
    exact ⟨w, hw⟩
  obtain ⟨z, hz, hmax⟩ := hcomp.exists_isMaxOn hne (hd.continuousOn.norm.mono (hKP.trans hPU))
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hPopen z (hKP hz)
  have hm : IsMaxOn (norm ∘ f) (Metric.ball z r) z := by
    intro x hx
    obtain ⟨w, hw, he⟩ := hwrap x (hsub hx)
    change ‖f x‖ ≤ ‖f z‖
    rw [← he]
    exact hmax hw
  have hball : z ∈ Metric.ball z r := Metric.mem_ball_self hr
  have hc := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
    (convex_ball z r).isPreconnected Metric.isOpen_ball (hd.mono (hsub.trans hPU)) hball hm
  have heq : EqOn f (fun _ => f z) U :=
    (hd.analyticOnNhd hU.2.1).eqOn_of_preconnected_of_eventuallyEq
      analyticOnNhd_const hU.2.2 (hPU (hKP hz))
      (mem_of_superset (Metric.isOpen_ball.mem_nhds hball) fun _ hx => hc hx)
  exact fun _ hx => (heq hx).trans (heq (hPU hξP)).symm

end YeChenII

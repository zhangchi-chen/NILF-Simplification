import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LRecoverLabels
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.L252
import Mathlib.Analysis.Normed.Module.Connected

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.L252
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LSelectedStretch
open Filter Function Set
open scoped ENNReal Topology

namespace YeChenExp

open Specs.YeChenExp
open Limits LCompetition L213 LRecoverLabels

open private stretchExhaustion stretchExhaustion_data from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LSelectedStretch

private theorem stretchDomain {N : ℝ} (hN : 1 < N) :
    ∃ R : Set ℂ, StretchNeighborhood R ∧ D12Complex.IsDomain R ∧
      Complex.ofReal '' Icc 1 N ⊆ R := by
  obtain ⟨hR, hconv, hEnd⟩ := stretchExhaustion_data hN 0
  refine ⟨stretchExhaustion N 0, hR, ⟨⟨1, hR.2.1⟩, hR.1, hconv.isPreconnected⟩, ?_⟩
  have hc := (hconv.linear_preimage Complex.ofRealCLM.toLinearMap).ordConnected
  have hstart : ((1 : ℝ) : ℂ) ∈ stretchExhaustion N 0 := by simpa using hR.2.1
  refine image_subset_iff.mpr ?_
  exact hc.out (x := (1 : ℝ)) (y := N) hstart hEnd

open private competitionEntryKey_injective from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LCompetition

private theorem recoverSource {N : ℝ} (hN : 1 < N) {U : Set ℂ}
    {G Jx Jy P : ℂ → ℂ} {x y : ℂ}
    (hx : Jx 1 = x)
    (hlocal : LocalRadialStretch N U G Jy P y)
    (hrev : ReverseRadialRecovery N U G Jx x)
    (hrev' : ReverseRadialRecovery N U G Jy y)
    (heq : Jx (N : ℂ) = Jy (N : ℂ))
    (hcont : ContinuousOn (fun t : ℝ => Jy (t : ℂ)) (Icc 1 N)) : x = y := by
  obtain ⟨W, K, h1, hy, hpair, _, htrace⟩ := hlocal
  have hyW : y ∈ Jy '' W := ⟨1, h1, hy⟩
  have hKy : K y = 1 := hy ▸ hpair.2.2.2.2.1 h1
  have hpath (t : ℝ) (ht : t ∈ Icc 1 N) :
      Jy (t : ℂ) ∈ U ∧ G (Jy (t : ℂ)) = CLiftLocal.radialStretch t (G y) := by
    simpa [hKy, CLiftLocal.horizontalStretch] using (htrace y hyW).2 t ht
  obtain ⟨_, hunique⟩ := hrev
  obtain ⟨hstart', _⟩ := hrev'
  have hGy : G y = CLiftLocal.radialStretch N⁻¹ (G (Jx (N : ℂ))) := by
    simpa only [heq] using hstart'
  have h := hunique (fun t : ℝ => Jy (t : ℂ)) hcont
    (fun t ht => (hpath t ht).1) heq.symm
    (fun t ht => by simpa only [hGy] using (hpath t ht).2)
    1 (left_mem_Icc.mpr hN.le)
  simpa only [Complex.ofReal_one, hx, hy] using h.symm

private theorem labels_at_depth {c : ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ}
    {α : ℝ} {E Γ : Set ℂ} {ν : MeasureTheory.ProbabilityMeasure ℂ} {h m : ℕ}
    (F : CompetitionFamily c U r α E ν h Γ m) (δ : ℝ) (n : ℕ)
    (W : Fin F.M → Set ℂ) (X : ℂ → ℂ) (K : ℝ) :
    let S := LCompetition.competitionSource F δ n
    let f := Exp.f c
    let D := fun i => LCompetition.competitionDisk F i n (W i)
    let d := fun i => LCompetition.competitionDepth F i n (W i)
    let T := fun i => F.T i n
    let label := LCompetition.competitionLabel F n W
    (∀ x ∈ S, ∃ a, label x = some a) →
    (∀ x ∈ S, ∀ a, label x = some a →
      ENNReal.ofReal K < d a.2 ((f^[a.1]) (X x))) →
    (∀ x ∈ S, ∀ b, label x = some b → ∀ (k : ℕ) (u : Fin F.M),
      k + T u ≤ b.1 + T b.2 → (f^[k]) x ∉ D u → (f^[k]) (X x) ∈ D u →
      d u ((f^[k]) (X x)) ≤ ENNReal.ofReal K) →
    ∀ x ∈ S, ∀ y ∈ S, X x = X y → label x = label y := by
  intro S f D d T label hlabels hdeep hbound
  have compare {x y : ℂ} (hx : x ∈ S) (hy : y ∈ S) {a b : ℕ × Fin F.M}
      (ha : label x = some a) (hb : label y = some b) (he : X x = X y) :
      LCompetition.competitionEntryKey T b ≤ LCompetition.competitionEntryKey T a := by
    by_cases hm : (f^[a.1]) y ∈ D a.2
    · exact (YeChenExp.selectCompetitionEntry_eq_some.mp hb).2 a hm
    apply le_of_not_gt
    intro hlt
    rw [LCompetition.competitionEntryKey, LCompetition.competitionEntryKey,
      Prod.Lex.toLex_lt_toLex'] at hlt
    have hd := hdeep x hx a ha
    rw [he] at hd
    apply hd.not_ge
    refine hbound y hy b hb a.1 a.2 hlt.1 hm ?_
    by_contra hn
    have hz : d a.2 ((f^[a.1]) (X y)) = 0 := by
      change CDepthDef.depth (D a.2) _ _ ((f^[a.1]) (X y)) = 0
      simp [CDepthDef.depth, hn]
    exact hd.not_ge (hz.le.trans zero_le)
  intro x hx y hy he
  obtain ⟨a, ha⟩ := hlabels x hx
  obtain ⟨b, hb⟩ := hlabels y hy
  have hab : a = b := competitionEntryKey_injective T
    (le_antisymm (compare hy hx hb ha he.symm) (compare hx hy ha hb he))
  exact ha.trans ((congrArg some hab).trans hb.symm)

/-- Conditional derivation of the injective stretch in Section 25.4. -/
theorem competitionRecoversLabels_conditional
    (crossing : L252.competitionCrossingDepth_type)
    (stretch : LSelectedStretch.competitionSelectedStretch_type) :
    competitionRecoversLabels_type := by
  intro c Γ E μ U r α ν V A hreg hΓ hr hE hα hν hA hlim m
  obtain ⟨F, δ, W, hmeas, hsupport, hcoord, hAnn, hSlice, hSection, hS, hStretch⟩ :=
    stretch V hreg hΓ hr hE hα hν hA hlim m
  refine ⟨F, δ, W, hmeas, hsupport, hcoord, hAnn, hSlice, hSection, hS, ?_⟩
  intro N hN
  obtain ⟨J, P, hchart, hlocal, happrox, hdeep⟩ := hStretch N hN
  refine ⟨J, P, hchart, hlocal, happrox, hdeep, ?_⟩
  obtain ⟨R, hR, hdom, hseg⟩ := stretchDomain hN
  have hcharts := hchart R hR
  obtain ⟨K, _, hbound⟩ :=
    crossing V hreg hΓ hr hE hα hν hlim F δ W N R J hN hR hdom hseg
      hAnn hSlice hSection
      (hcharts.mono fun j hj x hx a ha =>
        let hc := hj x hx a ha
        ⟨hc.1, hc.2.1, hc.2.2.2⟩)
  filter_upwards [hS, hcharts, hlocal, hdeep K, hbound] with j hj hchartj hlocalj hdeepj hboundj
  intro x hx y hy heq
  have same := labels_at_depth (F j.1) (δ j.1) j.2 (W j) (fun z => J j z (N : ℂ)) K
    hj.2 hdeepj hboundj x hx y hy heq
  obtain ⟨a, ha⟩ := hj.2 x hx
  have hb := same.symm.trans ha
  refine ⟨same, ?_⟩
  have hxchart := hchartj x hx a ha
  have hychart := hchartj y hy a hb
  have hxlocal := hlocalj x hx a ha
  have hylocal := hlocalj y hy a hb
  apply recoverSource hN hxchart.1 hylocal.1 hxlocal.2.2.2 hylocal.2.2.2 heq
  exact (show ContinuousOn (J j y) R from fun z hz =>
    (hychart.2.1.1.2 z hz).continuousAt.continuousWithinAt).comp
      Complex.continuous_ofReal.continuousOn (fun t ht => hseg (mem_image_of_mem _ ht))

end YeChenExp

theorem _root_.«YeChenExp».«competitionRecoversLabels» : _root_.«Specs».«YeChenExp».«LRecoverLabels».«competitionRecoversLabels_type» :=
  @_root_.«YeChenExp».«competitionRecoversLabels_conditional» (@_root_.«YeChenExp».«competitionCrossingDepth») (@_root_.«YeChenExp».«competitionSelectedStretch»)

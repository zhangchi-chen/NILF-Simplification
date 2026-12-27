import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CPropagate
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LRecordPair
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LRecordZeros
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch09.Rouche
import Mathlib.Analysis.Complex.LocallyUniformLimit

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LRecordZeros
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LThreshold
noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology

namespace YeChenExp

open Specs.YeChenExp
open Base CPuzzleDef CWidthDef LEntries LMarkedBranches Limits Scales LRecordCommute
open LRecordZeros

open private near_identity_disk_coverage from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CPropagate

private theorem forward_limit_of_inverse {F : Filter (ℕ × ℕ)} {R : ℝ}
    {G A : (ℕ × ℕ) → ℂ → ℂ} (hR : 0 < R)
    (hG : CompactConvergesOn F (fun _ => disk 0 R) (disk 0 R) G id)
    (hinv : ∀ᶠ p in F, D12Complex.HolomorphicOn (disk 0 R) (G p) ∧
      EqOn (A p ∘ G p) id (disk 0 R)) :
    CompactConvergesOn F (fun _ => disk 0 (R / 4)) (disk 0 (R / 4)) A id := by
  classical
  intro K hK hKs
  refine ⟨Eventually.of_forall fun _ => hKs, Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  intro ε hε
  have hsub : closedBall (0 : ℂ) (R / 2) ⊆ disk 0 R :=
    closedBall_subset_ball (half_lt_self hR)
  have hb := Metric.tendstoUniformlyOn_iff.mp
    (hG (isCompact_closedBall 0 (R / 2)) hsub).2 (min ε (R / 2 / 100))
      (lt_min hε (by positivity))
  filter_upwards [hinv, hb] with p hp he w hw
  have hs : ball (0 : ℂ) (R / 2) ⊆ disk 0 R := ball_subset_closedBall.trans hsub
  have hd : DifferentiableOn ℂ (G p) (ball 0 (R / 2)) :=
    fun z hz => (hp.1.2 z (hs hz)).differentiableWithinAt
  have hi : LeftInvOn (A p) (G p) (ball 0 (R / 2)) := fun _ hz => hp.2 (hs hz)
  have hc := near_identity_disk_coverage (half_pos hR) (hd.analyticOnNhd isOpen_ball)
    hi.injOn (fun z hz => by
      rw [← dist_eq_norm, dist_comm]
      exact (he z (ball_subset_closedBall hz)).le.trans (min_le_right _ _))
  obtain ⟨z, hz, rfl⟩ := hc (ball_subset_ball (show R / 4 ≤ 7 * (R / 2) / 8 by linarith)
    (hKs hw))
  rw [id_eq, hi hz, dist_comm]
  exact (he z (ball_subset_closedBall hz)).trans_le (min_le_left _ _)

open private identity_of_marked_exchange from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LRecordZeros

private theorem width_and_distance
    (commutes : closestReturnCommutes_type)
    (threshold : LThreshold.closestReturnThreshold_type) :
  ∀ {c : ℂ} {Γ E : Set ℂ} {μ : ℂ → ℂ} {U : FreeUltrafilter}
    {r : ℕ → ℝ} {α : ℝ} {ν : ProbabilityMeasure ℂ},
    MRegime.MRegime c μ → PuzzleBoundary c Γ → IsScale U r →
    FirstEntrySource c Γ μ E → IsEntryRadius c U r α →
    IsEntryDistributionLimit c U r α E ν →
    ∀ (m : ℕ) {w : ℂ} {x : ℕ → ℂ},
      IsMarkedEntrySequence c U r α E ν w x →
      ∀ (V : FreeUltrafilter) (l : ℕ × ℕ → ℕ) (u : ℕ × ℕ → ℝ),
      let F := jointFilter (freeFilter V) (freeFilter U)
      let Q n := orbitFirstEntryTime c r α n (x n)
      let a n := rescaledFirstEntry c r α n (x n)
      let Δ n j := ‖rescaledLagPoint c (x n) (r n) (Q n) j - a n‖
      let e (p : ℕ × ℕ) := relativeWidth c Γ (x p.2) (Q p.2) m (l p)
      (∀ h, (fun n => l (h, n)) ∈ effectiveTimes c U r ∧
        ∀ᶠ n in freeFilter U, 1 ≤ l (h, n) ∧ l (h, n) ≤ Q n ∧
          ∀ j, 1 ≤ j → j < l (h, n) → Δ n (l (h, n)) < Δ n j) →
      Tendsto (fun p => Δ p.2 (l p)) F (𝓝 0) →
      (∀ᶠ p in F, 0 < u p ∧ Δ p.2 (l p) ≤ u p ∧
        ∀ j, 1 ≤ j → j < l p → u p ≤ Δ p.2 j) →
      Tendsto u F (𝓝 0) ∧
      Tendsto (fun p => (Exp.b c (l p)).toReal / r p.2) F (𝓝 0) ∧
      Tendsto e F (𝓝 0) ∧ Tendsto (fun p => u p / e p) F (𝓝 0) ∧
      LRecordPair.WidthReturn c Γ U V r x Q a m l := by
  intro c Γ E μ U r α ν hreg hΓ hr hsource hα hν m w x hx V l u F Q a Δ e hrecords hΔ hu
  obtain ⟨_, hb, he, _, _, _, hsmall, hue⟩ :=
    threshold hreg hΓ hr hsource hα hν m hx V l u hrecords hΔ hu
  refine ⟨hsmall, hb, he, hue, ?_⟩
  obtain ⟨ρ, h, d, R, s, M, g, hs, hsR, _, hh, hdomains, hzero, hhol,
      hG, hGd, hAd, hcomm⟩ :=
    commutes hreg hΓ hr hsource hα hν m hx V l u hrecords hΔ hu
  let G (p : ℕ × ℕ) := recordInverse (r p.2) (e p) (a p.2) (h p.2)
  have hR : 0 < R := hs.trans_le hsR
  have hg : Set.EqOn g id (disk 0 R) :=
    identity_of_marked_exchange (V := V) (a := a) (Q := Q) (e := e)
      (l := l) (d := d) (M := M) (x := x) (g := g) hreg hr
      (fun n => rescaledLagPoint_firstEntry c r α n (x n))
      hs hsR hh hrecords hdomains hzero hhol hG hGd hAd
      (hcomm.mono fun _ hp z hz => (hp.2.1 hz).trans (hp.2.2 hz).symm)
  have hGid : CompactConvergesOn F (fun _ => disk 0 R) (disk 0 R) (fun p => G p (l p)) id := by
    intro K hK hsub
    exact ⟨Eventually.of_forall fun _ => hsub, (hG hK hsub).2.congr_right fun z hz => hg (hsub hz)⟩
  have hAl := forward_limit_of_inverse hR hGid
    (hdomains.mono fun _ hp => ⟨hp.2.2.2.1.1, hp.2.2.2.2.2⟩)
  have hsub : disk (0 : ℂ) (R / 4) ⊆ disk 0 R := ball_subset_ball (by linarith)
  refine ⟨ρ, h, R / 4, by positivity, hh, ?_, ?_, hAl⟩
  · filter_upwards [hdomains] with p hp
    exact ⟨hp.1, ⟨⟨isOpen_ball, fun z hz => hp.2.2.2.1.1.2 z (hsub hz)⟩,
      hp.2.2.2.1.2.mono hsub⟩, hp.2.2.2.2.2.mono hsub⟩
  · intro K hK hKs
    exact ⟨Eventually.of_forall fun _ => hKs, (hGid hK (hKs.trans hsub)).2⟩

private theorem width_of_commuting
    (commutes : closestReturnCommutes_type)
    (threshold : LThreshold.closestReturnThreshold_type) :
    L233.closestReturnWidth_type := by
  intro c Γ E μ U r α ν hreg hΓ hr hsource hα hν m w x hx V l u F Q a Δ e hrecords hΔ hu
  exact (width_and_distance commutes threshold hreg hΓ hr hsource hα hν m hx V l u
    hrecords hΔ hu).2

theorem closestReturnWidth_conditional
    (zeroControl : closestReturnZeroControl_type)
    (threshold : LThreshold.closestReturnThreshold_type) :
    L233.closestReturnWidth_type := by
  refine width_of_commuting ?_ threshold
  intro c Γ E μ U r α ν hreg hΓ hr hE hα hν m w x hx V l u F Q a Δ e hl hdisp hu
  obtain ⟨ρ, h, d, R, s, M, g, hs, hsR, hM, hh, hg, hz, hhg, hG, hD, hA, hcomm, _⟩ :=
    zeroControl hreg hΓ hr hE hα hν m hx V l u hl hdisp hu
  exact ⟨ρ, h, d, R, s, M, g, hs, hsR, hM, hh, hg, hz, hhg, hG, hD, hA, hcomm⟩

end YeChenExp

theorem _root_.«YeChenExp».«closestReturnWidth» : _root_.«Specs».«YeChenExp».«L233».«closestReturnWidth_type» :=
  @YeChenExp.width_of_commuting (@YeChenExp.closestReturnCommutes) (@YeChenExp.closestReturnThreshold)

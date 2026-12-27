import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.L235
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CWidthLoss
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LEntryBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Complex.OpenMapping

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LCommonContinuation
noncomputable section

open Filter Function MeasureTheory Set Metric Asymptotics Specs.YeChenExp
open scoped Asymptotics Topology BigOperators

namespace YeChenExp

open Base CPuzzleDef LCommonShift LEntries Limits
  LMarkedBranches Scales

open private relative_width_antitone from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.L191

open private rescaled_inverse_eqOn from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.M152
private theorem littleO_mem_disk {ι : Type} {F : Filter ι} {a : ι → ℂ} {w : ℂ}
    {e : ι → ℝ} {ρ : ℝ} (hρ : 0 < ρ) (he : ∀ᶠ p in F, 0 < e p)
    (ha : (fun p => a p - w) =o[F] e) :
    ∀ᶠ p in F, a p ∈ Base.disk w (ρ * e p) := by
  filter_upwards [ha.bound (half_pos hρ), he] with p hp hep
  change dist (a p) w < ρ * e p
  rw [dist_eq_norm]
  rw [Real.norm_eq_abs, abs_of_pos hep] at hp
  exact hp.trans_lt (mul_lt_mul_of_pos_right (by linarith) hep)

private def WindowMatch (c : ℂ) (r : ℕ → ℝ) (p : ℕ × ℕ) (t q : ℕ)
    (w a y z v : ℂ) : Prop :=
  t ≤ q ∧ ∀ (R : ℝ) (J : ℂ → ℂ),
    a ∈ Base.disk w R → z ∈ Base.disk w R → ContinuousOn J (Base.disk w R) →
    J a = y → EqOn (pairIterate c r p t ∘ J) id (Base.disk w R) → v = J z

private theorem window_of_branch {c : ℂ} {r : ℕ → ℝ} {p : ℕ × ℕ} {t q : ℕ}
    {w a y z v : ℂ} {δ : ℝ} {G : ℂ → ℂ}
    (hc : c ≠ 0) (hr : r p.2 ≠ 0) (ht : t ≤ q)
    (ha : a ∈ Base.disk w δ) (hz : z ∈ Base.disk w δ)
    (hu : Base.UnivalentOn (Base.disk w δ) G) (hm : G a = y)
    (hi : EqOn (pairIterate c r p t ∘ G) id (Base.disk w δ)) (hv : v = G z) :
    WindowMatch c r p t q w a y z v := by
  refine ⟨ht, ?_⟩
  intro R J ha' hz' hJ hmark hinv
  have heq : EqOn G J (Base.disk w δ ∩ Base.disk w R) :=
    rescaled_inverse_eqOn (r := r) (i := p.2) (l := fun _ => t)
      hc hr ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
      (x := a) ⟨ha, ha'⟩
      (fun u h => (hu.1.2 u h.1).continuousAt.continuousWithinAt)
      (hJ.mono inter_subset_right) (hi.mono inter_subset_left) (hinv.mono inter_subset_right)
      (hm.trans hmark.symm)
  exact hv.trans (heq ⟨hz, hz'⟩)

private theorem matches_at_marks
    (input : L235.commonInverseBranch_type ∨ LCommonContinuation.commonContinuation_type)
    {c : ℂ} {Γ E : Set ℂ} {μ : ℂ → ℂ} {U V : FreeUltrafilter}
    {r : ℕ → ℝ} {α : ℝ} {ν : ProbabilityMeasure ℂ}
    (hreg : MRegime.MRegime c μ) (hΓ : PuzzleBoundary c Γ) (hr : IsScale U r)
    (hE : FirstEntrySource c Γ μ E) (hα : IsEntryRadius c U r α)
    (hν : IsEntryDistributionLimit c U r α E ν)
    (m : ℕ) {w : ℂ} {x : ℕ → ℂ} (hx : IsMarkedEntrySequence c U r α E ν w x)
    (T : ℕ × ℕ → ℕ) (s : ℕ → ℝ) :
    let l := freeFilter U
    let F := jointFilter (freeFilter V) l
    let Q (p : ℕ × ℕ) := orbitFirstEntryTime c r α p.2 (x p.2)
    let Y (p : ℕ × ℕ) := LMarkedBranches.rescaledLagPoint c (x p.2) (r p.2) (Q p)
    let W (p : ℕ × ℕ) := CWidthDef.relativeWidth c Γ (x p.2) (Q p) m
    let e p := W p (T p)
    let Z (p : ℕ × ℕ) (q : ℕ) (x' : ℂ) := LMarkedBranches.rescaledLagPoint c x' (r p.2) q
    let Lower (p : ℕ × ℕ) (q : ℕ) (x' : ℂ) (b : ℝ) :=
      ∀ j ≤ q, b * r p.2 ≤ ‖lagPoint c x' q j‖
    let Matches (p : ℕ × ℕ) (q : ℕ) (x' : ℂ) :=
      WindowMatch c r p (T p) q w (Y p 0) (Y p (T p)) (Z p q x' 0) (Z p q x' (T p))
    (∀ h, (fun n => T (h,n)) ∈ effectiveTimes c U r ∧
      ∀ᶠ n in l, 1 ≤ T (h,n) ∧ T (h,n) ≤ Q (h,n)) →
    (∀ h, 0 < s h) → Tendsto s atTop (𝓝 0) →
    Tendsto e F (𝓝 0) → Tendsto (fun p => s p.1 / e p) F (𝓝 0) →
    (∀ᶠ p in F, 0 < e p) →
    (∀ (q : ℕ × ℕ → ℕ) (x' : ℕ × ℕ → ℂ) (b : ℝ),
      (∀ p, x' p ∈ E) → 0 < b →
      (fun p => Z p (q p) (x' p) 0 - w) =o[F] e →
      (∀ᶠ p in F, Lower p (q p) (x' p) b) →
      ∀ᶠ p in F, Matches p (q p) (x' p)) ∧
    ∀ (C b : ℝ), 0 < b → ∀ᶠ p in F, ∀ q x', x' ∈ E →
      ‖Z p q x' 0 - w‖ ≤ C * s p.1 → Lower p q x' b → Matches p q x' := by
  classical
  intro l F Q Y W e Z Lower Matches hT hs hsz he hsrat hepos
  have hsSmall : (fun p : ℕ × ℕ => s p.1) =o[F] e :=
    isLittleO_of_tendsto' (hepos.mono fun _ hp hzero => (hp.ne' hzero).elim) hsrat
  have hsecond : ∀ (q : (ℕ × ℕ) → ℕ) (x' : (ℕ × ℕ) → ℂ) (b : ℝ),
      (∀ p, x' p ∈ E) → 0 < b →
      (fun p => Z p (q p) (x' p) 0 - w) =o[F] e →
      (∀ᶠ p in F, Lower p (q p) (x' p) b) →
      ∀ᶠ p in F, Matches p (q p) (x' p) := by
    intro q x' b hx' hb hclose hlower
    rcases input with common | continuation
    · obtain ⟨_, G, _, hG, hseq, _⟩ :=
        common (V := V) hreg hΓ hr hE hα hν m hx T s hT hs hsz he hsrat
      filter_upwards [hG, hseq q x' b hx' hb hclose hlower] with p hg hz
      exact window_of_branch (r := r) (p := p) (t := T p) (q := q p) hΓ.1 (hr.1 p.2).ne' hz.1 hg.1 hz.2.1 hg.2.1
        hg.2.2.1 hg.2.2.2.2 hz.2.2
    obtain ⟨I₁, D₁, I₂, D₂, g, g', σ, hσ, hcross, hcross', hcommon, _, _, hratio⟩ :=
      continuation (V := V) hreg hΓ hr hE hα hν m hx T hT he q x' b hx' hb hclose hlower
    have hratio' : ∀ᶠ p in F, (3 / 4 : ℝ) <
        CWidthDef.relativeWidth c Γ (x' p) (q p) m (min (I₁ p) (I₂ p)) / W p (min (I₁ p) (I₂ p)) :=
      hratio (Ioi_mem_nhds (by norm_num : (3 / 4 : ℝ) < 1))
    filter_upwards [hcross.1, hcross'.1, hcommon, hratio',
      littleO_mem_disk hσ hepos hclose] with p h₁ h₂ hc hrat haσ
    let k := min (I₁ p) (I₂ p)
    have hk₁ : k ≤ I₁ p + D₁ p := (min_le_left _ _).trans (Nat.le_add_right ..)
    have hk₂ : k ≤ I₂ p + D₂ p := (min_le_right _ _).trans (Nat.le_add_right ..)
    rcases h₁ with ⟨_, _, hq₁, _, _, _, _, _, _, _, ha₁, hzero, hlag⟩
    rcases h₂ with ⟨_, _, hq₂, _, _, _, _, _, _, _, _, _, hlag'⟩
    rcases hc with ⟨hp, _, _, hw, _, hmin, hEq, _⟩
    have hwpos : 0 < W p k := (by linarith : 0 < e p / 4).trans_le hw
    have hwlt : W p k < e p := by
      rcases min_le_iff.mp hmin with hm | hm
      · linarith
      have hh := (lt_div_iff₀ hwpos).mp hrat
      linarith
    have hTk : T p ≤ k := by
      by_contra! h
      exact hwlt.not_ge (relative_width_antitone c Γ (x p.2) (Q p) m h.le)
    obtain ⟨hu, hmark, _, hinv⟩ := hlag (T p) (hTk.trans hk₁)
    have hinv' : EqOn (pairIterate c r p (T p) ∘ g p (T p)) id
        (Base.disk w (σ * e p)) := by
      simpa only [Nat.sub_zero, hzero] using hinv 0 (Nat.zero_le _)
    exact window_of_branch (r := r) (p := p) (t := T p) (q := q p) hΓ.1 (hr.1 p.2).ne' (hTk.trans (hk₂.trans hq₂))
      ha₁ haσ hu hmark hinv' (((hlag' (T p) (hTk.trans hk₂)).2.1).symm.trans
        (hEq (T p) hTk haσ).symm)
  refine ⟨hsecond, ?_⟩
  intro C b hb
  by_contra hfail
  let Bad (p : ℕ × ℕ) (q : ℕ) (x' : ℂ) :=
    x' ∈ E ∧ ‖Z p q x' 0 - w‖ ≤ C * s p.1 ∧ Lower p q x' b ∧ ¬ Matches p q x'
  have hbad : ∀ᶠ p in F, ∃ q x', Bad p q x' := by
    have hf : ∃ᶠ p in (jointUltrafilter V.1 U.1).toFilter,
        ¬ ∀ q x', x' ∈ E → ‖Z p q x' 0 - w‖ ≤ C * s p.1 →
          Lower p q x' b → Matches p q x' := not_eventually.mp hfail
    exact hf.eventually.mono fun p hp => by
      push Not at hp
      exact hp
  have hpick : ∀ p, ∃ q x', x' ∈ E ∧ ((∃ q' x'', Bad p q' x'') → Bad p q x') := by
    intro p
    by_cases h : ∃ q' x'', Bad p q' x''
    · obtain ⟨q, x', hq⟩ := h
      exact ⟨q, x', hq.1, fun _ => hq⟩
    · exact ⟨Q p, x p.2, hx.2.1 _, fun hn => (h hn).elim⟩
  choose q x' hmem hpick using hpick
  have hbad' := hbad.mono fun p hp => hpick p hp
  have hclose : (fun p => Z p (q p) (x' p) 0 - w) =o[F] e := by
    apply IsLittleO.of_bound
    intro d hd
    have hsmall := (hsSmall.const_mul_left C).bound hd
    filter_upwards [hbad', hsmall] with p hp hsp
    exact hp.2.1.trans ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hsp))
  have hconcl := hsecond q x' b hmem hb hclose (hbad'.mono fun _ hp => hp.2.2.1)
  have : NeBot F := (jointUltrafilter V.1 U.1).neBot
  obtain ⟨p, hp, hm⟩ := (hbad'.and hconcl).exists
  exact hp.2.2.2 hm

/-- Conditional derivation of Lemma 23.5 from continuation at the common width. -/
theorem commonInverseBranch_conditional (continuation : LCommonContinuation.commonContinuation_type) :
    L235.commonInverseBranch_type := by
  classical
  intro c Γ E μ U V r α ν hreg hΓ hr hE hα hν m w x hx T s
  dsimp only
  intro hT hs hsz he hsrat
  let l := freeFilter U
  let F := jointFilter (freeFilter V) l
  let Q (p : ℕ × ℕ) := orbitFirstEntryTime c r α p.2 (x p.2)
  let Y (p : ℕ × ℕ) := _root_.«Specs».«YeChenExp».«LMarkedBranches».«rescaledLagPoint» c (x p.2) (r p.2) (Q p)
  let W (p : ℕ × ℕ) := CWidthDef.relativeWidth c Γ (x p.2) (Q p) m
  let e (p : ℕ × ℕ) := W p (T p)
  change Tendsto e F (𝓝 0) at he
  change Tendsto (fun p => s p.1 / e p) F (𝓝 0) at hsrat
  have liftInner {P : ℕ → Prop} (h : ∀ᶠ n in l, P n) : ∀ᶠ p in F, P p.2 :=
    show ∀ᶠ _ in freeFilter V, ∀ᶠ n in l, P n from Eventually.of_forall fun _ => h
  have hTlim : ∀ᶠ p in F, 1 ≤ T p ∧ T p ≤ Q p :=
    show ∀ᶠ h in freeFilter V, ∀ᶠ n in l, 1 ≤ T (h, n) ∧ T (h, n) ≤ Q (h, n) from
      Eventually.of_forall fun h => (hT h).2
  obtain ⟨_, c₀, _, _, hc₀, _, hbounds⟩ :=
    markedRescaledBranchBounds c μ Γ E m U r α ν w hreg hΓ hE hr hα
  let Good (p : ℕ × ℕ) (J : ℂ → ℂ) :=
    let B := Base.disk (Y p 0) (c₀ * min 1 (e p))
    Base.UnivalentOn B J ∧ J (Y p 0) = Y p (T p) ∧
      MapsTo (fun z => (r p.2 : ℂ) * J z) B
        (lagPiece c Γ (x p.2) (Q p) m (T p)) ∧
      EqOn (pairIterate c r p (T p) ∘ J) id B
  have hraw : ∀ᶠ p in F, 0 < e p ∧ ∃ J, Good p J := by
    filter_upwards [liftInner (hbounds x hx), hTlim] with p hp ht
    obtain ⟨_, h, hb, _⟩ := hp
    obtain ⟨_, hR, _, hu, hm, hi, hmap, _, _⟩ := hb.2.2 (T p) ht.1 ht.2
    change 0 < c₀ * min 1 (e p) at hR
    exact ⟨(lt_min_iff.mp (pos_of_mul_pos_right hR hc₀.le)).2,
      rescaledHistoryBranch (r p.2) (Y p 0) h (T p), hu, hm, hmap, hi⟩
  have hepos : ∀ᶠ p in F, 0 < e p := hraw.mono fun _ h => h.1
  have hsSmall : (fun p : ℕ × ℕ => s p.1) =o[F] e :=
    isLittleO_of_tendsto' (hepos.mono fun _ hp hzero => (hp.ne' hzero).elim) hsrat
  have haSmall : (fun p => Y p 0 - w) =o[F] e := by
    refine (show (fun p => Y p 0 - w) =o[F] (fun p => s p.1) from ?_).trans hsSmall
    apply IsLittleO.of_bound
    intro d hd
    change ∀ᶠ h in freeFilter V, ∀ᶠ n in l, ‖Y (h, n) 0 - w‖ ≤ d * ‖s h‖
    refine Eventually.of_forall fun h => ?_
    have hnear := (Metric.tendsto_nhds.mp hx.2.2) (d * s h) (mul_pos hd (hs h))
    filter_upwards [hnear] with n hn
    rw [Real.norm_eq_abs, abs_of_pos (hs h), ← dist_eq_norm]
    exact hn.le
  let ρ := c₀ / 2
  have hρ : 0 < ρ := half_pos hc₀
  let γ (p : ℕ × ℕ) := if h : ∃ J, Good p J then h.choose else id
  have hγ : ∀ᶠ p in F,
      let B := Base.disk w (ρ * e p)
      Y p 0 ∈ B ∧ Base.UnivalentOn B (γ p) ∧ γ p (Y p 0) = Y p (T p) ∧
      MapsTo (fun z => (r p.2 : ℂ) * γ p z) B
        (lagPiece c Γ (x p.2) (Q p) m (T p)) ∧
      EqOn (pairIterate c r p (T p) ∘ γ p) id B := by
    filter_upwards [hraw, he.eventually_lt_const zero_lt_one,
      littleO_mem_disk hρ hepos haSmall] with p hp hs ha
    have hg : Good p (γ p) := by
      simpa only [γ, dite_eq_left hp.2] using hp.2.choose_spec
    obtain ⟨hu, hm, hmapped, hi⟩ := hg
    have hsub : Base.disk w (ρ * e p) ⊆
        Base.disk (Y p 0) (c₀ * min 1 (e p)) := by
      intro z hz
      rw [min_eq_right hs.le]
      refine mem_ball.mpr ((dist_triangle z w (Y p 0)).trans_lt ?_)
      rw [dist_comm w (Y p 0)]
      have h₁ := mem_ball.mp hz
      have h₂ := mem_ball.mp ha
      dsimp only [ρ] at h₁ h₂
      linarith
    exact ⟨ha, ⟨⟨isOpen_ball, fun z hz => hu.1.2 z (hsub hz)⟩, hu.2.mono hsub⟩,
      hm, hmapped.mono_left hsub, hi.mono hsub⟩
  obtain ⟨hseq, huniform⟩ :=
    matches_at_marks (.inr continuation) (V := V) hreg hΓ hr hE hα hν m hx T s
      hT hs hsz he hsrat hepos
  have finish (p : ℕ × ℕ) {q : ℕ} {z v : ℂ}
      (hm : WindowMatch c r p (T p) q w (Y p 0) (Y p (T p)) z v)
      (hg : Y p 0 ∈ Base.disk w (ρ * e p) ∧ Base.UnivalentOn (Base.disk w (ρ * e p)) (γ p) ∧
        γ p (Y p 0) = Y p (T p) ∧ MapsTo (fun u => (r p.2 : ℂ) * γ p u)
          (Base.disk w (ρ * e p)) (lagPiece c Γ (x p.2) (Q p) m (T p)) ∧
        EqOn (pairIterate c r p (T p) ∘ γ p) id (Base.disk w (ρ * e p)))
      (hz : z ∈ Base.disk w (ρ * e p)) :
      T p ≤ q ∧ z ∈ Base.disk w (ρ * e p) ∧ v = γ p z :=
    ⟨hm.1, hz, hm.2 _ _ hg.1 hz (fun u hu => (hg.2.1.1.2 u hu).continuousAt.continuousWithinAt)
      hg.2.2.1 hg.2.2.2.2⟩
  refine ⟨ρ, γ, hρ, hγ, ?_, ?_⟩
  · intro q x' b hx' hb hclose hlower
    filter_upwards [hseq q x' b hx' hb hclose hlower, hγ,
      littleO_mem_disk hρ hepos hclose] with p hm hg hz
    exact finish p hm hg hz
  · intro C b hb
    filter_upwards [huniform C b hb, hγ, hepos, (hsSmall.const_mul_left C).bound (half_pos hρ)]
      with p hm hg hp hs' q x' hx' hnear hlower
    apply finish p (hm q x' hx' hnear hlower) hg
    change dist (LMarkedBranches.rescaledLagPoint c x' (r p.2) q 0) w < _
    rw [dist_eq_norm]
    have hsmall : |C * s p.1| ≤ ρ / 2 * e p := by
      simpa only [Real.norm_eq_abs, abs_of_pos hp] using hs'
    exact hnear.trans_lt ((le_abs_self _).trans_lt
      (hsmall.trans_lt (mul_lt_mul_of_pos_right (half_lt_self hρ) hp)))

end YeChenExp

theorem _root_.«YeChenExp».«commonInverseBranch» : _root_.«Specs».«YeChenExp».«L235».«commonInverseBranch_type» :=
  @_root_.«YeChenExp».«commonInverseBranch_conditional» (@_root_.«YeChenExp».«commonContinuation»)

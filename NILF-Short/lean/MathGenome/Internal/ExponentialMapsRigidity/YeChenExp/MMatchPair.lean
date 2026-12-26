import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MMatchPair
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.M153
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MTimeSum
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MDoubling
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Ultra
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LAut
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch06.DiskAutomorphisms
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CLocalWidth
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MRegime
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.InverseLimit
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MImages
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MRegularLaw
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.M131
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.M152
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Lebesgue
import Mathlib.MeasureTheory.Function.Egorov
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.LocallyUniformLimit
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Hyperbolic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.SingularIntegrals.MaximalWeakBound

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MMatchApproach
open Filter Set
open scoped Topology

namespace YeChenExp

open Specs.YeChenExp
open Specs.YeChenExp.Limits (FreeUltrafilter freeFilter)

/-- Select a row at each inner index, retaining strict lag order and both
uniform limits on a fixed test set. -/
private theorem diagonal_matching_rows
    (U : FreeUltrafilter) (q : ℕ → ℕ) (f : ℕ → ℕ → ℂ → ℂ)
    (K : Set ℂ) (G : ℂ → ℂ)
    (hrows : ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in freeFilter U, ∃ i j : ℕ, i < j ∧ j < q n ∧
        ∀ z ∈ K, dist (G z) (f n i z) < ε ∧ dist (G z) (f n j z) < ε) :
    ∃ a b : ℕ → ℕ, (∀ᶠ n in freeFilter U, a n < b n ∧ b n < q n) ∧
      TendstoUniformlyOn (fun n => f n (a n)) G (freeFilter U) K ∧
      TendstoUniformlyOn (fun n => f n (b n)) G (freeFilter U) K := by
  classical
  let ε (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  have hpos (k : ℕ) : 0 < ε k := one_div_pos.mpr (by positivity)
  have hanti : Antitone ε := fun j k hjk =>
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hjk 1)
  let P (k n i j : ℕ) : Prop := i < j ∧ j < q n ∧
    ∀ z ∈ K, dist (G z) (f n i z) < ε k ∧ dist (G z) (f n j z) < ε k
  let A (k : ℕ) : Set ℕ := {n | ∃ i j, P k n i j}
  let d := diagonalIndex A
  have hd : Tendsto d (freeFilter U) atTop :=
    tendsto_diagonalIndex U A (fun k _ => hrows (ε k) (hpos k))
  have hmem : ∀ᶠ n in freeFilter U, ∃ i j, P (d n) n i j :=
    (hd.eventually_ge_atTop 1).mono fun n hn =>
      (diagonalIndex_greatest A n).1.2 (d n) hn le_rfl
  have hex (n : ℕ) : ∃ p : ℕ × ℕ,
      (∃ i j, P (d n) n i j) → P (d n) n p.1 p.2 := by
    by_cases hn : ∃ i j, P (d n) n i j
    · obtain ⟨i, j, hij⟩ := hn
      exact ⟨(i, j), fun _ => hij⟩
    · exact ⟨(0, 0), fun h => (hn h).elim⟩
  choose p hp using hex
  have hp' : ∀ᶠ n in freeFilter U, P (d n) n (p n).1 (p n).2 :=
    hmem.mono fun n hn => hp n hn
  refine ⟨fun n => (p n).1, fun n => (p n).2, hp'.mono fun _ hn => ⟨hn.1, hn.2.1⟩,
    Metric.tendstoUniformlyOn_iff.mpr ?_, Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  all_goals
    intro δ hδ
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
    filter_upwards [hp', hd.eventually_ge_atTop k] with n hn hkn
    intro z hz
    have hε : ε (d n) < δ := (hanti hkn).trans_lt hk
    first
    | exact (hn.2.2 z hz).1.trans hε
    | exact (hn.2.2 z hz).2.trans hε

/-- Convergence of the two ordered rows gives the matching lags after one
diagonal choice along the original filter. -/
theorem matching_lags_of_converging_rows
    (U : FreeUltrafilter) (q : ℕ → ℕ) (f : ℕ → ℕ → ℂ → ℂ)
    (K : Set ℂ) (G : ℂ → ℂ) (k : ℕ → ℕ → ℕ) (F : ℕ → ℂ → ℂ)
    (hbound : ∀ j, ∀ᶠ n in freeFilter U, k j n < q n)
    (hdistinct : ∀ j, ∀ᶠ n in freeFilter U, k j n ≠ k (j + 1) n)
    (hinner : ∀ j, TendstoUniformlyOn (fun n => f n (k j n)) (F j) (freeFilter U) K)
    (houter : TendstoUniformlyOn F G atTop K) :
    ∃ a b : ℕ → ℕ, (∀ᶠ n in freeFilter U, a n < b n ∧ b n < q n) ∧
      TendstoUniformlyOn (fun n => f n (a n)) G (freeFilter U) K ∧
      TendstoUniformlyOn (fun n => f n (b n)) G (freeFilter U) K := by
  apply diagonal_matching_rows U q f K G
  intro ε hε
  have hhalf : 0 < ε / 2 := by positivity
  obtain ⟨j, hj⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp houter _ hhalf)
  have hclose (i : ℕ) (hi : j ≤ i) :
      ∀ᶠ n in freeFilter U, ∀ z ∈ K, dist (G z) (f n (k i n) z) < ε := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hinner i) _ hhalf] with n hn
    intro z hz
    calc
      dist (G z) (f n (k i n) z) ≤ dist (G z) (F i z) + dist (F i z) (f n (k i n) z) :=
        dist_triangle _ _ _
      _ < ε := by linarith [hj i hi z hz, hn z hz]
  filter_upwards [hbound j, hbound (j + 1), hdistinct j,
    hclose j le_rfl, hclose (j + 1) (Nat.le_succ j)] with n hjq hsq hne h1 h2
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨k j n, k (j + 1) n, h, hsq, fun z hz => ⟨h1 z hz, h2 z hz⟩⟩
  · exact ⟨k (j + 1) n, k j n, h, hjq, fun z hz => ⟨h2 z hz, h1 z hz⟩⟩

open Base (unitDisk)
open LAut (Aut toPlaneMap)
open Metric
open _root_.D12Complex (DiskPhi HolomorphicOn)

private theorem unitDisk_zero : (0 : ℂ) ∈ unitDisk := mem_ball_self zero_lt_one

/-- Vanishing center displacement yields a subsequential rotation limit.
This version also composes the automorphisms with the terminal map. -/
private theorem matching_rotation_limit
    (G : ℂ → ℂ) (hG : ContinuousOn G unitDisk) (T : ℕ → Aut unitDisk)
    (hcenter : Tendsto (fun j => toPlaneMap (T j) 0) atTop (𝓝 0)) :
    ∃ (u : ℂ) (s : ℕ → ℕ), ‖u‖ = 1 ∧ StrictMono s ∧
      TendstoLocallyUniformlyOn (fun j => G ∘ toPlaneMap (T (s j)))
        (fun z => G (u * z)) atTop unitDisk := by
  have hparams (j : ℕ) : ∃ (a v : ℂ), a ∈ unitDisk ∧ ‖v‖ = 1 ∧
      EqOn (toPlaneMap (T j)) (fun z => v * DiskPhi a z) unitDisk := by
    obtain ⟨⟨a, v⟩, hav, _⟩ := _root_.D12Complex.DiskAutomorphisms.classification
      (toPlaneMap (T j)) ⟨_, Aut.biholomorphicPair isOpen_ball (T j)⟩
    exact ⟨a, v, hav⟩
  choose a v ha hv he using hparams
  have hnorm (j : ℕ) : ‖toPlaneMap (T j) 0‖ = ‖a j‖ := by
    rw [he j unitDisk_zero]
    simp [DiskPhi, hv]
  have ha0 : Tendsto a atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [norm_zero, hnorm] using hcenter.norm
  obtain ⟨u, hu, s, hs, hvs⟩ :=
    (isCompact_sphere (0 : ℂ) 1).tendsto_subseq
      (fun j => mem_sphere_zero_iff_norm.mpr (hv j))
  have hu' : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
  refine ⟨u, s, hu', hs, isOpen_ball.tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr ?_⟩
  intro x hx
  let l := (atTop : Filter ℕ) ×ˢ 𝓝 x
  have hats : Tendsto (fun t : ℕ × ℂ => a (s t.1)) l (𝓝 0) :=
    (ha0.comp hs.tendsto_atTop).comp tendsto_fst
  have hvts : Tendsto (fun t : ℕ × ℂ => v (s t.1)) l (𝓝 u) :=
    hvs.comp tendsto_fst
  have hxt : Tendsto (fun t : ℕ × ℂ => t.2) l (𝓝 x) := tendsto_snd
  have hden : Tendsto (fun t : ℕ × ℂ => 1 - star (a (s t.1)) * t.2) l (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (hats.star.mul hxt)
  have hphi : Tendsto (fun t : ℕ × ℂ => v (s t.1) * DiskPhi (a (s t.1)) t.2)
      l (𝓝 (u * x)) := by
    simpa [DiskPhi] using hvts.mul ((hxt.sub hats).div hden one_ne_zero)
  have harg : Tendsto (fun t : ℕ × ℂ => toPlaneMap (T (s t.1)) t.2)
      l (𝓝 (u * x)) := by
    apply hphi.congr'
    exact (tendsto_snd.eventually (isOpen_ball.mem_nhds hx)).mono fun t ht =>
      (he (s t.1) ht).symm
  have hux : u * x ∈ unitDisk := by
    change x ∈ ball (0 : ℂ) 1 at hx
    change u * x ∈ ball (0 : ℂ) 1
    rwa [mem_ball_zero_iff, norm_mul, hu', one_mul, ← mem_ball_zero_iff]
  have hg : ContinuousAt G (u * x) := (hG _ hux).continuousAt (isOpen_ball.mem_nhds hux)
  have hleft : Tendsto (fun t : ℕ × ℂ => G (u * t.2)) l (𝓝 (G (u * x))) :=
    hg.tendsto.comp (tendsto_const_nhds.mul hxt)
  have hright := hg.tendsto.comp harg
  intro A hA
  exact (hleft.prodMk_nhds hright) (nhds_le_uniformity _ hA)

open MImages (SourceDiskData sourceImage)
open MMatchLifts (IsMatchingLift)

private theorem distinct_matching_lag
    {c : ℂ} {μ : ℂ → ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ} {H : SourceDiskData}
    {w : ℂ} {G : ℂ → ℂ} {i j : ℕ → ℕ} {S T : Aut unitDisk}
    (hi : IsMatchingLift c μ U r H w G i S) (hj : IsMatchingLift c μ U r H w G j T)
    (hne : G (toPlaneMap S 0) ≠ G (toPlaneMap T 0)) :
    ∀ᶠ n in freeFilter U, i n ≠ j n := by
  let _ : (freeFilter U).NeBot := inferInstanceAs U.1.toFilter.NeBot
  have h := hi.2.2.1.tendsto_at unitDisk_zero
  have h' := hj.2.2.1.tendsto_at unitDisk_zero
  change ∀ᶠ n in U.1, i n ≠ j n
  apply Ultrafilter.eventually_not.mpr
  intro hij
  exact hne (tendsto_nhds_unique (h.congr' (hij.mono fun n hn => by rw [hn])) h')

private theorem center_fixing_lift_is_rotation {T : Aut unitDisk}
    (hz : toPlaneMap T 0 = 0) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ EqOn (toPlaneMap T) (fun z => u * z) unitDisk := by
  obtain ⟨⟨p, u⟩, ⟨_, hu, he⟩, _⟩ := _root_.D12Complex.DiskAutomorphisms.classification
    (toPlaneMap T) ⟨_, Aut.biholomorphicPair isOpen_ball T⟩
  have hp : p = 0 := by
    have he0 := he unitDisk_zero
    rw [hz] at he0
    have hne : u ≠ 0 := fun h => by simp [h] at hu
    simpa [DiskPhi, hne] using he0.symm
  exact ⟨u, hu, fun _ hx => by simpa [hp, DiskPhi] using he hx⟩

/-- Local injectivity rules out a nonidentity matching lift at lag zero
if it fixes the center. -/
private theorem matching_lift_eq_one_of_eventually_zero
    {c : ℂ} {μ : ℂ → ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ} {H : SourceDiskData}
    {w : ℂ} {G : ℂ → ℂ} {k : ℕ → ℕ} {T : Aut unitDisk} {ρ : ℝ}
    (hlim : TendstoLocallyUniformlyOn (fun n => sourceImage c r H n 0) G
      (freeFilter U) unitDisk)
    (hM : IsMatchingLift c μ U r H w G k T)
    (hk : k =ᶠ[freeFilter U] (fun _ => 0)) (hT : toPlaneMap T 0 = 0)
    (hρ : 0 < ρ) (hinj : InjOn G (closedBall 0 ρ)) : T = 1 := by
  let _ : (freeFilter U).NeBot := inferInstanceAs U.1.toFilter.NeBot
  obtain ⟨u, hu, he⟩ := center_fixing_lift_is_rotation hT
  have hEq : EqOn G (G ∘ toPlaneMap T) unitDisk := by
    intro z hz
    exact tendsto_nhds_unique
      ((hlim.tendsto_at hz).congr' (hk.mono fun n hn => by rw [hn]))
      (hM.2.2.1.tendsto_at hz)
  let z : ℂ := (min (ρ / 2) (1 / 2) : ℝ)
  have hzpos : 0 < min (ρ / 2) (1 / 2) := lt_min (half_pos hρ) (by norm_num)
  have hznorm : ‖z‖ = min (ρ / 2) (1 / 2) :=
    (Complex.norm_real _).trans (Real.norm_of_nonneg hzpos.le)
  have hz0 : z ≠ 0 := norm_pos_iff.mp (hznorm.symm ▸ hzpos)
  have hz : z ∈ unitDisk := mem_ball_zero_iff.mpr (hznorm.trans_lt
    ((min_le_right (ρ / 2) (1 / 2)).trans_lt (by norm_num)))
  have hzu : toPlaneMap T z = u * z := he hz
  have hzK : z ∈ closedBall 0 ρ :=
    mem_closedBall_zero_iff.mpr (hznorm.le.trans ((min_le_left _ _).trans (by linarith)))
  have hzTK : toPlaneMap T z ∈ closedBall 0 ρ := by
    rw [mem_closedBall_zero_iff, hzu, norm_mul, hu, one_mul]
    exact mem_closedBall_zero_iff.mp hzK
  have hu1 : u = 1 := by
    apply mul_right_cancel₀ hz0
    exact hzu.symm.trans ((hinj hzK hzTK (hEq hz)).symm.trans (one_mul z).symm)
  apply (Aut.ext_iff T 1).mpr
  intro x hx
  simpa [Aut.one_apply hx, hu1] using he hx

/-- Assemble a matching pair from nonzero displacements approaching zero
and local injectivity of the terminal map. -/
theorem matching_pair_of_small_nonzero_displacements
    {c : ℂ} {μ : ℂ → ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ} {H : SourceDiskData}
    {w : ℂ} {G₀ : ℂ → ℂ} {ρ : ℝ}
    (holo : HolomorphicOn unitDisk G₀) (hw : G₀ 0 = w)
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hinj : InjOn G₀ (closedBall 0 ρ))
    (hclose : ∀ ε : ℝ, 0 < ε → ∃ k T, IsMatchingLift c μ U r H w G₀ k T ∧
      0 < ‖toPlaneMap T 0‖ ∧ ‖toPlaneMap T 0‖ < ε) :
    ∃ (a b : ℕ → ℕ) (u : ℂ),
      (∀ᶠ n in freeFilter U, a n < b n ∧ b n < H.q n) ∧ ‖u‖ = 1 ∧
      let D := ball (0 : ℂ) ρ
      let G := fun z => G₀ (u * z)
      HolomorphicOn D G ∧ InjOn G D ∧ G 0 = w ∧
      TendstoLocallyUniformlyOn (fun n => sourceImage c r H n (a n)) G (freeFilter U) D ∧
      TendstoLocallyUniformlyOn (fun n => sourceImage c r H n (b n)) G (freeFilter U) D := by
  classical
  choose lag aut hm hpos hlt using
    (fun (e : ℝ) (he : 0 < e) => hclose e he)
  let e (j : ℕ) := 1 / ((j : ℝ) + 1)
  have he (j : ℕ) : 0 < e j := by dsimp [e]; positivity
  let t : ℕ → {x : ℝ // 0 < x} := Nat.rec ⟨min ρ (e 0), lt_min hρ (he 0)⟩
    (fun j p => ⟨min (e (j + 1)) ‖toPlaneMap (aut p.1 p.2) 0‖, lt_min (he _) (hpos _ _)⟩)
  let k (j : ℕ) := lag (t j).1 (t j).2
  let T (j : ℕ) := aut (t j).1 (t j).2
  have hM (j : ℕ) : IsMatchingLift c μ U r H w G₀ (k j) (T j) := hm _ _
  have hsmall (j : ℕ) : ‖toPlaneMap (T j) 0‖ < (t j).1 := hlt _ _
  have hanti : StrictAnti (fun j => ‖toPlaneMap (T j) 0‖) := by
    apply strictAnti_nat_of_succ_lt
    intro j
    exact (hsmall (j + 1)).trans_le (min_le_right _ _)
  have hc (j : ℕ) : toPlaneMap (T j) 0 ∈ closedBall 0 ρ := by
    rw [mem_closedBall_zero_iff]
    exact (hanti.antitone (Nat.zero_le j)).trans
      ((hsmall 0).le.trans (min_le_left _ _))
  have hcenter : Tendsto (fun j => toPlaneMap (T j) 0) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun j => norm_nonneg _) (fun j => ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    cases j with
    | zero => exact (hsmall 0).le.trans (min_le_right _ _)
    | succ j => exact (hsmall (j + 1)).le.trans (min_le_left _ _)
  have hcont : ContinuousOn G₀ unitDisk :=
    fun z hz => (holo.2 z hz).continuousAt.continuousWithinAt
  obtain ⟨u, s, hu, hs, hout⟩ := matching_rotation_limit G₀ hcont T hcenter
  let K := closedBall (0 : ℂ) ρ
  let G (z : ℂ) := G₀ (u * z)
  have hK : K ⊆ unitDisk := fun z hz =>
    mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz).trans_lt hρ1)
  have huniq (j : ℕ) : ∀ᶠ n in freeFilter U, k (s j) n ≠ k (s (j + 1)) n := by
    refine distinct_matching_lag (hM _) (hM _) fun hv => ?_
    exact (ne_of_gt (hanti (hs (Nat.lt_succ_self j)))) (congrArg norm (hinj (hc _) (hc _) hv))
  obtain ⟨a, b, hab, ha, hb⟩ :=
    matching_lags_of_converging_rows U H.q (sourceImage c r H) K G (k ∘ s)
      (fun j => G₀ ∘ toPlaneMap (T (s j))) (fun j => (hM (s j)).2.1) huniq
      (fun j => (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact (isCompact_closedBall (0 : ℂ) ρ)).mp
        ((hM (s j)).2.2.1.mono hK))
      ((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact (isCompact_closedBall (0 : ℂ) ρ)).mp
        (hout.mono hK))
  have hrot (z : ℂ) (hz : z ∈ ball 0 ρ) : u * z ∈ K := by
    rw [mem_closedBall_zero_iff, norm_mul, hu, one_mul]
    exact (mem_ball_zero_iff.mp hz).le
  refine ⟨a, b, u, hab, hu, ⟨isOpen_ball, fun z hz => ?_⟩, ?_, ?_,
    (ha.mono ball_subset_closedBall).tendstoLocallyUniformlyOn,
    (hb.mono ball_subset_closedBall).tendstoLocallyUniformlyOn⟩
  · exact (holo.2 _ (hK (hrot z hz))).comp z ((differentiableAt_const (c := u)).mul differentiableAt_id)
  · intro x hx y hy hxy
    exact mul_left_cancel₀ (fun h => by simp [h] at hu) (hinj (hrot x hx) (hrot y hy) hxy)
  · simpa [G] using hw

open scoped ENNReal
open MMatchApproach (source_matching_approach_type)
open MMatchPair (source_matching_pair_type)

private theorem disk_displacement_controls_norm
    {z : ℂ} (hz : z ∈ unitDisk) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    (h : Geometry.hyperbolicDistance unitDisk z 0 < ENNReal.ofReal (2 * Real.artanh δ)) :
    ‖z‖ < δ := by
  have hnorm : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  rw [hyperbolicDistance_unitDisk hz unitDisk_zero] at h
  simp only [DiskPhi, zero_sub, mul_zero, sub_zero, div_one, norm_neg] at h
  have ha : 0 ≤ Real.artanh ‖z‖ :=
    Real.artanh_nonneg (norm_nonneg _)
  exact (Real.artanh_lt_artanh_iff ⟨by linarith [norm_nonneg z], hnorm⟩
    ⟨by linarith, hδ1⟩).mp (by linarith [(ENNReal.ofReal_lt_ofReal_iff_of_nonneg
      (show 0 ≤ 2 * Real.artanh ‖z‖ by positivity)).mp h])

/-- The displacement conclusion gives positive displacements approaching zero
unless the same history admits a nonidentity lift fixing the center. -/
theorem positive_center_approach_or_center_fixing
    {c : ℂ} {μ : ℂ → ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ}
    {H : SourceDiskData} {w : ℂ} {G₀ : ℂ → ℂ}
    (hsmall : ∀ ε : ℝ≥0∞, 0 < ε → ∃ k T,
      IsMatchingLift c μ U r H w G₀ k T ∧ T ≠ 1 ∧
        Geometry.hyperbolicDistance unitDisk (toPlaneMap T 0) 0 < ε) :
    (∀ ε : ℝ, 0 < ε → ∃ k T, IsMatchingLift c μ U r H w G₀ k T ∧
      0 < ‖toPlaneMap T 0‖ ∧ ‖toPlaneMap T 0‖ < ε) ∨
    (∃ k T, IsMatchingLift c μ U r H w G₀ k T ∧ T ≠ 1 ∧ toPlaneMap T 0 = 0) := by
  by_cases hfixed : ∃ k T, IsMatchingLift c μ U r H w G₀ k T ∧
      T ≠ 1 ∧ toPlaneMap T 0 = 0
  · exact Or.inr hfixed
  · left
    intro ε hε
    let δ := min ε (1 / 2)
    have hd : 0 < δ := lt_min hε (by norm_num)
    have hd1 : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
    obtain ⟨k, T, hM, hne, hdist⟩ := hsmall (ENNReal.ofReal (2 * Real.artanh δ))
      (ENNReal.ofReal_pos.mpr (mul_pos (by norm_num) (Real.artanh_pos ⟨hd, hd1⟩)))
    refine ⟨k, T, hM, norm_pos_iff.mpr (fun hz => hfixed ⟨k, T, hM, hne, hz⟩), ?_⟩
    exact (disk_displacement_controls_norm (Aut.mapsTo T unitDisk_zero) hd hd1 hdist).trans_le
      (min_le_left _ _)

open private terminal_chart relative_ratio_bounds from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CLocalWidth
open private iterate_lagPoint from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CHeightDef
open private f_differentiable from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CStep

/-- Local uniform convergence, the width bound, and the nonzero terminal mark
give a nonzero derivative at the center. -/
private theorem terminal_limit_regular
    {c : ℂ} {μ : ℂ → ℂ} {Γ : Set ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ}
    {m : ℕ} {H : SourceDiskData} {w : ℂ} {G₀ : ℂ → ℂ}
    (hh : MMatchData.MatchingHypotheses c μ Γ U r m H w)
    (hlim : TendstoLocallyUniformlyOn (fun n => sourceImage c r H n 0)
      G₀ (freeFilter U) unitDisk) :
    HolomorphicOn unitDisk G₀ ∧ deriv G₀ 0 ≠ 0 := by
  let _ : (freeFilter U).NeBot := U.1.neBot
  obtain ⟨G, hG, hhol, hne⟩ := (source_image_limits c μ Γ U r m H hh.1).1
  have he : EqOn G₀ G unitDisk := fun _ hz =>
    tendsto_nhds_unique (hlim.tendsto_at hz) (hG.tendsto_at hz)
  have he' (z : ℂ) (hz : z ∈ unitDisk) : G₀ =ᶠ[𝓝 z] G :=
    (isOpen_ball.eventually_mem hz).mono fun _ hv => he hv
  refine ⟨⟨isOpen_ball, fun z hz =>
    (hhol.2 z hz).congr_of_eventuallyEq (he' z hz)⟩, ?_⟩
  rw [(he' 0 unitDisk_zero).deriv_eq]
  exact (hne 0 unitDisk_zero).2

private theorem terminal_limit_injective_disk
    {c : ℂ} {μ : ℂ → ℂ} {Γ : Set ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ}
    {m : ℕ} {H : SourceDiskData} {w : ℂ} {G₀ : ℂ → ℂ}
    (hh : MMatchData.MatchingHypotheses c μ Γ U r m H w)
    (hlim : TendstoLocallyUniformlyOn (fun n => sourceImage c r H n 0)
      G₀ (freeFilter U) unitDisk) :
    HolomorphicOn unitDisk G₀ ∧
      ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ InjOn G₀ (closedBall 0 ρ) := by
  obtain ⟨hhol, hder⟩ := terminal_limit_regular hh hlim
  have hdiff : DifferentiableOn ℂ G₀ unitDisk :=
    fun z hz => (hhol.2 z hz).differentiableWithinAt
  have han : AnalyticAt ℂ G₀ 0 := hdiff.analyticAt (isOpen_ball.mem_nhds unitDisk_zero)
  have hinv := han.hasStrictDerivAt.eventually_left_inverse hder
  obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.mp hinv
  let ρ := min (ε / 2) (1 / 2)
  have hρ : 0 < ρ := lt_min (by positivity) (by norm_num)
  have hρ1 : ρ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hinj : InjOn G₀ (closedBall 0 ρ) := by
    have hsub : closedBall (0 : ℂ) ρ ⊆ ball (0 : ℂ) ε :=
      closedBall_subset_ball ((min_le_left _ _).trans_lt (by linarith))
    intro x hx y hy hxy
    have h₁ := hεsub (hsub hx)
    have h₂ := hεsub (hsub hy)
    exact h₁.symm.trans ((congrArg _ hxy).trans h₂)
  exact ⟨hhol, ρ, hρ, hρ1, hinj⟩

/-- A nonidentity matching lift fixing the center must represent a positive
lag along the ultrafilter. -/
theorem center_fixing_matching_lag_eventually_pos
    {c : ℂ} {μ : ℂ → ℂ} {Γ : Set ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ}
    {m : ℕ} {H : SourceDiskData} {w : ℂ} {G₀ : ℂ → ℂ}
    (hh : MMatchData.MatchingHypotheses c μ Γ U r m H w)
    (hlim : TendstoLocallyUniformlyOn (fun n => sourceImage c r H n 0)
      G₀ (freeFilter U) unitDisk)
    {k : ℕ → ℕ} {T : Aut unitDisk}
    (hM : IsMatchingLift c μ U r H w G₀ k T)
    (hT : T ≠ 1) (hz : toPlaneMap T 0 = 0) :
    ∀ᶠ n in freeFilter U, 0 < k n := by
  obtain ⟨_, ρ, hρ, _, hinj⟩ := terminal_limit_injective_disk hh hlim
  have hnot_zero : ¬ (k =ᶠ[freeFilter U] (fun _ => 0)) := fun hk =>
    hT (matching_lift_eq_one_of_eventually_zero hlim hM hk hz hρ hinj)
  have hpos : ∀ᶠ n in U.1, k n ≠ 0 := Ultrafilter.eventually_not.mpr hnot_zero
  exact hpos.mono fun _ hn => Nat.pos_of_ne_zero hn

private theorem locally_uniform_eval {l : Filter ℕ} {D : Set ℂ}
    {f : ℕ → ℂ → ℂ} {F : ℂ → ℂ} (hD : IsOpen D)
    (h : TendstoLocallyUniformlyOn f F l D) {x : ℂ} (hx : x ∈ D)
    (hF : ContinuousAt F x) :
    Tendsto (fun p : ℕ × ℂ => f p.1 p.2) (l ×ˢ 𝓝 x) (𝓝 (F x)) := by
  exact (hF.tendsto.comp tendsto_snd).congr_uniformity
    (hD.tendstoLocallyUniformlyOn_iff_forall_tendsto.mp h x hx)

private theorem locally_uniform_comp {l : Filter ℕ} {D E : Set ℂ}
    {f g : ℕ → ℂ → ℂ} {F G : ℂ → ℂ}
    (hD : IsOpen D) (hE : IsOpen E)
    (hf : TendstoLocallyUniformlyOn f F l D)
    (hg : TendstoLocallyUniformlyOn g G l E)
    (hF : ContinuousOn F D) (hG : ContinuousOn G E) (hm : MapsTo G E D) :
    TendstoLocallyUniformlyOn (fun n => f n ∘ g n) (F ∘ G) l E := by
  apply hE.tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr
  intro x hx
  have hFx := (hF _ (hm hx)).continuousAt (hD.mem_nhds (hm hx))
  have hGx := (hG _ hx).continuousAt (hE.mem_nhds hx)
  have hi := locally_uniform_eval hE hg hx hGx
  have ho := locally_uniform_eval hD hf (hm hx) hFx
  have hright := ho.comp (tendsto_fst.prodMk hi)
  have hleft := (hFx.comp hGx).tendsto.comp
    (tendsto_snd : Tendsto Prod.snd (l ×ˢ 𝓝 x) (𝓝 x))
  exact (hleft.prodMk_nhds hright).mono_right (nhds_le_uniformity _)

private theorem holomorphicConvergesOn_of_locally_uniform
    {l : Filter ℕ} {D : Set ℂ} {f : ℕ → ℂ → ℂ} {F : ℂ → ℂ}
    (hF : HolomorphicOn D F) (hf : ∀ᶠ n in l, HolomorphicOn D (f n))
    (h : TendstoLocallyUniformlyOn f F l D) :
    Limits.HolomorphicConvergesOn l (fun _ => D) D f F :=
  ⟨hF, hf, fun _ hK hsub => ⟨Eventually.of_forall fun _ => hsub,
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp (h.mono hsub)⟩⟩

private theorem locally_uniform_of_holomorphicConvergesOn
    {l : Filter ℕ} {O : ℕ → Set ℂ} {D : Set ℂ} {f : ℕ → ℂ → ℂ} {F : ℂ → ℂ}
    (h : Limits.HolomorphicConvergesOn l O D f F) :
    TendstoLocallyUniformlyOn f F l D :=
  (tendstoLocallyUniformlyOn_iff_forall_isCompact h.1.1).mpr
    fun _ hsub hK => (h.2.2 hK hsub).2

private theorem holomorphicOn_sourceImage_eventually
    {c : ℂ} {μ : ℂ → ℂ} {Γ : Set ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ}
    {m : ℕ} {H : SourceDiskData}
    (hh : MImages.IsSourceDiskHistory c μ Γ U r m H) (k : ℕ → ℕ) :
    ∀ᶠ n in freeFilter U, HolomorphicOn unitDisk (sourceImage c r H n (k n)) := by
  filter_upwards [hh.2.2.2.1] with n hn
  refine ⟨isOpen_ball, fun z hz => ?_⟩
  exact ((((f_differentiable c).iterate _ _).comp z
      ((hn.2.2 _ le_rfl).1.1.2 z hz)).div_const _)

open private holomorphic_rescaled from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MRegularLaw

/-- At a center-fixing matching lift, the lag iterates converge to the local
transition from the rotated terminal chart to the terminal chart. -/
private theorem center_fixing_lag_germ
    {c : ℂ} {μ : ℂ → ℂ} {Γ : Set ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ}
    {m : ℕ} {H : SourceDiskData} {w : ℂ} {G₀ : ℂ → ℂ}
    (hh : MMatchData.MatchingHypotheses c μ Γ U r m H w)
    (hlim : TendstoLocallyUniformlyOn (fun n => sourceImage c r H n 0)
      G₀ (freeFilter U) unitDisk)
    (hw : G₀ 0 = w)
    {k : ℕ → ℕ} {T : Aut unitDisk}
    (hM : IsMatchingLift c μ U r H w G₀ k T) (hz : toPlaneMap T 0 = 0) :
    ∃ (u : ℂ) (ρ σ : ℝ) (J : ℂ → ℂ),
      ‖u‖ = 1 ∧ EqOn (toPlaneMap T) (fun z => u * z) unitDisk ∧ 0 < σ ∧
      InjOn G₀ (ball 0 ρ) ∧ HolomorphicOn (ball w σ) J ∧
      MapsTo J (ball w σ) (ball 0 ρ) ∧ J w = 0 ∧
      RightInvOn J (fun z => G₀ (u * z)) (ball w σ) ∧
      Limits.HolomorphicConvergesOn (freeFilter U) (fun _ => univ) (ball w σ)
        (Scales.rescaledIterate c r k) (G₀ ∘ J) := by
  let _ : (freeFilter U).NeBot := inferInstanceAs U.1.toFilter.NeBot
  obtain ⟨u, hu, he⟩ := center_fixing_lift_is_rotation hz
  obtain ⟨hholo, hder⟩ := terminal_limit_regular hh hlim
  let G (z : ℂ) := G₀ (u * z)
  have hGu : MapsTo (fun z : ℂ => u * z) unitDisk unitDisk := by
    intro z hz'
    simpa only [← he hz'] using Aut.mapsTo T hz'
  have hGder {z : ℂ} (hz' : z ∈ unitDisk) :
      HasDerivAt G (deriv G₀ (u * z) * u) z :=
    ((hholo.2 _ (hGu hz')).hasDerivAt.comp z ((hasDerivAt_id z).const_mul u)).congr_deriv
      (by simp)
  have hGw : G 0 = w := by simpa [G] using hw
  have hGder0 : deriv G 0 ≠ 0 := by
    rw [(hGder unitDisk_zero).deriv, mul_zero]
    exact mul_ne_zero hder (fun h => by simp [h] at hu)
  have hG : HolomorphicOn unitDisk G :=
    ⟨isOpen_ball, fun _ hx => (hGder hx).differentiableAt⟩
  have hcon := holomorphicConvergesOn_of_locally_uniform hG
    (holomorphicOn_sourceImage_eventually hh.1 k)
    (hM.2.2.1.congr_right fun _ hx => congrArg G₀ (he hx))
  obtain ⟨ρ, σ, _, hσ, hsub, J, Jn, hUniv, hmap, hright, hJw, hn, hJ, _⟩ :=
    regularInverseGermConvergence (freeFilter U) (fun _ => unitDisk) unitDisk
      (fun n => sourceImage c r H n (k n)) G 0 unitDisk
      hcon unitDisk_zero hGder0 isOpen_ball unitDisk_zero
  rw [hGw] at hmap hright hJw hn hJ
  have hsub' : ball (0 : ℂ) ρ ⊆ unitDisk :=
    fun _ hx => (hsub (ball_subset_closedBall hx)).1
  have hGinj : InjOn G₀ (ball 0 ρ) := by
    intro x hx y hy hxy
    have hu0 : u ≠ 0 := fun h => by simp [h] at hu
    have hix : u⁻¹ * x ∈ ball (0 : ℂ) ρ := by
      rwa [mem_ball_zero_iff, norm_mul, norm_inv, hu, inv_one, one_mul, ← mem_ball_zero_iff]
    have hiy : u⁻¹ * y ∈ ball (0 : ℂ) ρ := by
      rwa [mem_ball_zero_iff, norm_mul, norm_inv, hu, inv_one, one_mul, ← mem_ball_zero_iff]
    have heq := hUniv.2 hix hiy (show G (u⁻¹ * x) = G (u⁻¹ * y) by
      simpa [G, ← mul_assoc, mul_inv_cancel₀ hu0] using hxy)
    simpa [← mul_assoc, mul_inv_cancel₀ hu0] using congrArg (fun z => u * z) heq
  have hcomp := locally_uniform_comp isOpen_ball isOpen_ball hlim
    (locally_uniform_of_holomorphicConvergesOn hJ)
    (fun z hz' => (hholo.2 z hz').continuousAt.continuousWithinAt)
    (fun z hz' => (hJ.1.2 z hz').continuousAt.continuousWithinAt) (fun _ hx => hsub' (hmap hx))
  have hactual : TendstoLocallyUniformlyOn (Scales.rescaledIterate c r k)
      (G₀ ∘ J) (freeFilter U) (ball w σ) := by
    apply hcomp.congr_inseparable
    filter_upwards [hn, hM.2.1] with n hi hkn z hz'
    apply Inseparable.of_eq
    have heq := congrFun (sourceImage_factor c r H n (k n) (hh.1.2.2.1.1 n).ne' hkn.le)
      (Jn n z)
    exact heq.trans (congrArg _ (hi.2.2.2 hz'))
  refine ⟨u, ρ, σ, J, hu, he, hσ, hGinj, hJ.1, hmap, hJw, hright, ?_⟩
  have hH : HolomorphicOn (ball w σ) (G₀ ∘ J) := ⟨isOpen_ball, fun z hz' =>
    (hholo.2 _ (hsub' (hmap hz'))).comp z (hJ.1.2 z hz')⟩
  exact ⟨hH, Eventually.of_forall (holomorphic_rescaled c r k),
    fun K hK hKE => ⟨Eventually.of_forall fun _ => subset_univ K,
      (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp
        (hactual.mono hKE)⟩⟩

open MeasureTheory
open scoped ENNReal
open private normalized_source_field image_field_of_limit
  from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MImageField

/-- Transport the normalized source field to the terminal mark. -/
theorem matching_terminal_mem_regularLocus
    {c : ℂ} {μ : ℂ → ℂ} {Γ : Set ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ}
    {m : ℕ} {H : SourceDiskData} {w : ℂ} {G₀ : ℂ → ℂ}
    (hh : MMatchData.MatchingHypotheses c μ Γ U r m H w)
    (hlim : TendstoLocallyUniformlyOn (fun n => sourceImage c r H n 0)
      G₀ (freeFilter U) unitDisk)
    (hw : G₀ 0 = w) :
    w ∈ MRegular.regularLocus U r μ := by
  obtain ⟨hG, hd⟩ := terminal_limit_regular hh hlim
  obtain ⟨χ, ω, _, hχ, _, _, hω, hf⟩ := normalized_source_field hh hlim hG
  have hnc : ∃ z ∈ unitDisk, ∃ v ∈ unitDisk, G₀ z ≠ G₀ v := by
    by_contra! he
    have hconst : G₀ =ᶠ[𝓝 0] fun _ => G₀ 0 :=
      mem_of_superset (isOpen_ball.mem_nhds unitDisk_zero)
        fun v hv => he v hv 0 unitDisk_zero
    exact hd (by simpa using hconst.deriv_eq)
  exact (image_field_of_limit hh.1 hχ hω hf (fun _ => 0) G₀ hlim hnc).1
    ⟨0, unitDisk_zero, hw⟩

/-- A matching lift fixing the center yields an involution germ at the
terminal mark. The rescaled iterates at twice its lag converge to the identity. -/
private theorem center_fixing_rotation_and_doubled_limit
    {c : ℂ} {μ : ℂ → ℂ} {Γ : Set ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ}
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
  obtain ⟨u, ρ, σ, J, hu, he, hσ, hinj, hJ, hJmap, hJw, hJinv, hconv⟩ :=
    center_fixing_lag_germ hh hlim hw hM hz
  have hreg := matching_terminal_mem_regularLocus hh hlim hw
  let Q := G₀ ∘ J
  have hwσ := mem_ball_self hσ (x := w)
  have hQw : Q w = w := by simp [Q, hJw, hw]
  obtain ⟨hG, _⟩ := terminal_limit_regular hh hlim
  have hJd := (hJ.2 w hwσ).hasDerivAt
  have hGJd : HasDerivAt G₀ (deriv G₀ 0) (J w) := by
    rw [hJw]
    exact (hG.2 _ unitDisk_zero).hasDerivAt
  have hQd : deriv Q w = deriv G₀ 0 * deriv J w := (hGJd.comp w hJd).deriv
  have hmulJ := hJd.const_mul u
  have hGmulJ : HasDerivAt G₀ (deriv G₀ 0) (u * J w) := by
    rw [hJw, mul_zero]
    exact (hG.2 _ unitDisk_zero).hasDerivAt
  have hInvd : HasDerivAt id (deriv G₀ 0 * (u * deriv J w)) w :=
    (hGmulJ.comp w hmulJ).congr_of_eventuallyEq
      ((isOpen_ball.eventually_mem hwσ).mono fun z hz' => (hJinv hz').symm)
  have hInvd' : deriv G₀ 0 * (u * deriv J w) = 1 :=
    hInvd.deriv.symm.trans (hasDerivAt_id w).deriv
  have hunit : u * deriv Q w = 1 := by
    rw [hQd, mul_left_comm, hInvd']
  have hQd0 : deriv Q w ≠ 0 := by
    intro h
    simp [h] at hunit
  have hQnorm : ‖deriv Q w‖ = 1 := by
    simpa only [norm_mul, hu, one_mul, norm_one] using congrArg norm hunit
  have hQnonconst : ∃ x ∈ ball w σ, ∃ y ∈ ball w σ, Q x ≠ Q y := by
    by_contra! hc
    apply hQd0
    have heq : Q =ᶠ[𝓝 w] (fun _ => Q w) :=
      (isOpen_ball.eventually_mem hwσ).mono fun z hz' => hc z hz' w hwσ
    simp [heq.deriv_eq]
  have hDomain : _root_.D12Complex.IsDomain (ball w σ) :=
    ⟨⟨w, hwσ⟩, isOpen_ball, (convex_ball _ _).isPreconnected⟩
  have hStanding := hh.1.1.1
  have hscale := hh.1.2.2.1
  have hfield := rescaledIterate_preserves_regularField c U r k
    (Julia.J c) (ball w σ) μ Q hStanding.1 hscale hStanding.2.2.2
    hDomain hQnonconst hconv
  let ν := MRegular.regularField U r μ
  have hν0 : ν w ≠ 0 := by
    have hν := (regularField_properties U r μ).2.2 w hreg
    intro hzero
    change ‖ν w‖ = 1 at hν
    simp [hzero] at hν
  have heq := hfield.2.2 (show w ∈ ball w σ ∩ MRegular.regularLocus U r μ from ⟨hwσ, hreg⟩)
  change ν (Q w) * (starRingEnd ℂ (deriv Q w) / deriv Q w) = ν w at heq
  rw [hQw] at heq
  have hre := (div_eq_iff hQd0).mp
    (mul_left_cancel₀ hν0 (heq.trans (mul_one _).symm))
  have hQsq : deriv Q w * deriv Q w = 1 := by
    simpa [hre, hQnorm] using Complex.mul_conj' (deriv Q w)
  have huQ : u = deriv Q w := mul_right_cancel₀ hQd0 (hunit.trans hQsq.symm)
  have huu : u * u = 1 := huQ.symm ▸ hQsq
  have hrotation : T = 1 ∨ EqOn (toPlaneMap T) (fun z => -z) unitDisk := by
    have hroots : (u - 1) * (u + 1) = 0 := by
      linear_combination huu
    rcases mul_eq_zero.mp hroots with hp | hm
    · have happ := sub_eq_zero.mp hp
      exact Or.inl ((Aut.ext_iff T 1).mpr fun z hz' => by
        simpa only [happ, one_mul, Aut.one_apply hz'] using he hz')
    · have happ : u = -1 := eq_neg_of_add_eq_zero_left hm
      exact Or.inr fun z hz' => by simpa only [happ, neg_one_mul] using he hz'
  have hQcont : ContinuousAt Q w := (hconv.1.2 _ hwσ).continuousAt
  have hpre : Q ⁻¹' ball w σ ∈ 𝓝 w :=
    hQcont.preimage_mem_nhds (by simpa only [hQw] using ball_mem_nhds (Q w) hσ)
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp (inter_mem (ball_mem_nhds w hσ) hpre)
  have hδleft : ball w δ ⊆ ball w σ := fun _ hx => (hδsub hx).1
  have hδright : MapsTo Q (ball w δ) (ball w σ) := fun _ hx => (hδsub hx).2
  have hrot : MapsTo (fun z : ℂ => u * z) (ball 0 ρ) (ball 0 ρ) := by
    intro z hx
    rwa [mem_ball_zero_iff, norm_mul, hu, one_mul, ← mem_ball_zero_iff]
  have hQid : EqOn (Q ∘ Q) id (ball w δ) := by
    intro z hz'
    have hQz := hδright hz'
    have hinner : u * J (Q z) = J z :=
      hinj (hrot (hJmap hQz)) (hJmap (hδleft hz')) (hJinv hQz)
    have hJQ : J (Q z) = u * J z := by
      simpa [← mul_assoc, huu] using congrArg (fun x => u * x) hinner
    calc
      (Q ∘ Q) z = G₀ (u * J z) := congrArg G₀ hJQ
      _ = z := hJinv (hδleft hz')
  have hbase := locally_uniform_of_holomorphicConvergesOn hconv
  have hcont : ContinuousOn Q (ball w σ) :=
    fun z hx => (hconv.1.2 z hx).continuousAt.continuousWithinAt
  have hcompose := (locally_uniform_comp isOpen_ball isOpen_ball
    hbase (hbase.mono hδleft) hcont (hcont.mono hδleft) hδright).congr_right hQid
  have htwice := hcompose.congr (fun n _ _ => (congrFun
    (rescaledIterate_add c r k k n (hscale.1 n).ne') _).symm)
  refine ⟨hrotation, δ, hδ, holomorphicConvergesOn_of_locally_uniform
    ⟨isOpen_ball, fun _ _ => differentiableAt_id⟩ ?_ htwice⟩
  exact Eventually.of_forall fun n => ⟨isOpen_ball, fun z _ =>
    (holomorphic_rescaled c r (fun i => k i + k i) n).2 z (mem_univ z)⟩

/-- Doubling a matching lag that fixes the terminal mark yields the local
identity limit. -/
theorem doubled_center_fixing_lag_converges_to_identity
    {c : ℂ} {μ : ℂ → ℂ} {Γ : Set ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ}
    {m : ℕ} {H : SourceDiskData} {w : ℂ} {G₀ : ℂ → ℂ}
    (hh : MMatchData.MatchingHypotheses c μ Γ U r m H w)
    (hlim : TendstoLocallyUniformlyOn (fun n => sourceImage c r H n 0)
      G₀ (freeFilter U) unitDisk)
    (hw : G₀ 0 = w)
    {k : ℕ → ℕ} {T : Aut unitDisk}
    (hM : IsMatchingLift c μ U r H w G₀ k T) (hz : toPlaneMap T 0 = 0) :
    ∃ δ : ℝ, 0 < δ ∧
      Limits.HolomorphicConvergesOn (freeFilter U) (fun _ => ball w δ) (ball w δ)
        (Scales.rescaledIterate c r (fun n => k n + k n)) id :=
  (center_fixing_rotation_and_doubled_limit hh hlim hw hM hz).2

/-- Two distinct lags that induce nonidentity center-fixing lifts already
give the matching pair. Both lifts act as the half-turn. -/
theorem matching_pair_of_distinct_center_fixing_lags
    {c : ℂ} {μ : ℂ → ℂ} {Γ : Set ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ}
    {m : ℕ} {H : SourceDiskData} {w : ℂ} {G₀ : ℂ → ℂ}
    (hh : MMatchData.MatchingHypotheses c μ Γ U r m H w)
    (hlim : TendstoLocallyUniformlyOn (fun n => sourceImage c r H n 0)
      G₀ (freeFilter U) unitDisk)
    (hw : G₀ 0 = w)
    {i j : ℕ → ℕ} {S T : Aut unitDisk}
    (hi : IsMatchingLift c μ U r H w G₀ i S) (hj : IsMatchingLift c μ U r H w G₀ j T)
    (hS : S ≠ 1) (hT : T ≠ 1) (hS0 : toPlaneMap S 0 = 0) (hT0 : toPlaneMap T 0 = 0)
    (hdistinct : ¬ i =ᶠ[freeFilter U] j) :
    ∃ (a b : ℕ → ℕ) (ρ : ℝ),
      (∀ᶠ n in freeFilter U, a n < b n ∧ b n < H.q n) ∧
      0 < ρ ∧ ρ < 1 ∧
      let D := ball (0 : ℂ) ρ
      let G := fun z => G₀ (-z)
      HolomorphicOn D G ∧ InjOn G D ∧ G 0 = w ∧
      TendstoLocallyUniformlyOn (fun n => sourceImage c r H n (a n)) G (freeFilter U) D ∧
      TendstoLocallyUniformlyOn (fun n => sourceImage c r H n (b n)) G (freeFilter U) D := by
  let _ : (freeFilter U).NeBot := U.1.neBot
  obtain ⟨hhol, ρ, hρ, hρ1, hinj⟩ := terminal_limit_injective_disk hh hlim
  let D := ball (0 : ℂ) ρ
  let G := fun z => G₀ (-z)
  have hD : D ⊆ unitDisk := ball_subset_ball hρ1.le
  have hneg : MapsTo (fun z : ℂ => -z) D D := by
    intro z hz
    simpa [D, mem_ball_zero_iff] using hz
  have hG : HolomorphicOn D G ∧ InjOn G D ∧ G 0 = w := by
    refine ⟨⟨isOpen_ball, fun z hz => (hhol.2 _ (hD (hneg hz))).comp z
      differentiableAt_id.neg⟩, ?_, by simpa [G] using hw⟩
    intro z hz v hv he
    exact neg_injective (hinj (ball_subset_closedBall (hneg hz))
      (ball_subset_closedBall (hneg hv)) he)
  have hrow {k V} (hk : IsMatchingLift c μ U r H w G₀ k V)
      (hne : V ≠ 1) (hfix : toPlaneMap V 0 = 0) :
      TendstoLocallyUniformlyOn (fun n => sourceImage c r H n (k n)) G (freeFilter U) D := by
    have hrot := (center_fixing_rotation_and_doubled_limit hh hlim hw hk hfix).1.resolve_left hne
    exact (hk.2.2.1.congr_right (fun z hz => congrArg G₀ (hrot hz))).mono hD
  by_cases hord : ∀ᶠ n in freeFilter U, i n < j n
  · exact ⟨i, j, ρ, hord.and hj.2.1, hρ, hρ1, hG.1, hG.2.1, hG.2.2,
      hrow hi hS hS0, hrow hj hT hT0⟩
  · have hge : ∀ᶠ n in U.1, ¬ i n < j n := Ultrafilter.eventually_not.mpr hord
    have hne : ∀ᶠ n in U.1, i n ≠ j n := Ultrafilter.eventually_not.mpr hdistinct
    have hgt : ∀ᶠ n in freeFilter U, j n < i n :=
      (hge.and hne).mono fun _ hn => lt_of_le_of_ne (le_of_not_gt hn.1) hn.2.symm
    exact ⟨j, i, ρ, hgt.and hi.2.1, hρ, hρ1, hG.1, hG.2.1, hG.2.2,
      hrow hj hT hT0, hrow hi hS hS0⟩

/-- The matching-pair conclusion for one history and one terminal limit,
given matching lifts of arbitrarily small positive center displacement. -/
private theorem matching_pair_of_positive_norm_approach
    {c : ℂ} {μ : ℂ → ℂ} {Γ : Set ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ}
    {m : ℕ} {H : SourceDiskData} {w : ℂ} {G₀ : ℂ → ℂ}
    (hh : MMatchData.MatchingHypotheses c μ Γ U r m H w)
    (hlim : TendstoLocallyUniformlyOn
      (fun n => sourceImage c r H n 0) G₀ (freeFilter U) unitDisk)
    (hw : G₀ 0 = w)
    (hclose : ∀ ε : ℝ, 0 < ε → ∃ k T, IsMatchingLift c μ U r H w G₀ k T ∧
      0 < ‖toPlaneMap T 0‖ ∧ ‖toPlaneMap T 0‖ < ε) :
    ∃ (a b : ℕ → ℕ) (ρ : ℝ) (u : ℂ),
      (∀ᶠ n in freeFilter U, a n < b n ∧ b n < H.q n) ∧
      0 < ρ ∧ ρ < 1 ∧ ‖u‖ = 1 ∧
      let D := ball (0 : ℂ) ρ
      let G := fun z => G₀ (u * z)
      HolomorphicOn D G ∧ InjOn G D ∧ G 0 = w ∧
      TendstoLocallyUniformlyOn (fun n => sourceImage c r H n (a n)) G (freeFilter U) D ∧
      TendstoLocallyUniformlyOn (fun n => sourceImage c r H n (b n)) G (freeFilter U) D := by
  obtain ⟨hhol, ρ, hρ, hρ1, hinj⟩ := terminal_limit_injective_disk hh hlim
  obtain ⟨a, b, u, hab, hu, htail⟩ :=
    matching_pair_of_small_nonzero_displacements hhol hw hρ hρ1 hinj hclose
  exact ⟨a, b, ρ, u, hab, hρ, hρ1, hu, htail⟩

/-- If a history has no matching pair, its nonidentity center-fixing lifts
represent a single lag up to eventual equality. All nonzero center
displacements are bounded away from zero in that history. -/
theorem center_fixing_obstruction_of_no_matching_pair
    {c : ℂ} {μ : ℂ → ℂ} {Γ : Set ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ}
    {m : ℕ} {H : SourceDiskData} {w : ℂ} {G₀ : ℂ → ℂ}
    (hh : MMatchData.MatchingHypotheses c μ Γ U r m H w)
    (hlim : TendstoLocallyUniformlyOn (fun n => sourceImage c r H n 0)
      G₀ (freeFilter U) unitDisk)
    (hw : G₀ 0 = w)
    (hsmall : ∀ ε : ℝ≥0∞, 0 < ε → ∃ k T,
      IsMatchingLift c μ U r H w G₀ k T ∧ T ≠ 1 ∧
      Geometry.hyperbolicDistance unitDisk (toPlaneMap T 0) 0 < ε)
    (hno : ¬ ∃ (a b : ℕ → ℕ) (ρ : ℝ) (u : ℂ),
      (∀ᶠ n in freeFilter U, a n < b n ∧ b n < H.q n) ∧
      0 < ρ ∧ ρ < 1 ∧ ‖u‖ = 1 ∧
      let D := ball (0 : ℂ) ρ
      let G := fun z => G₀ (u * z)
      HolomorphicOn D G ∧ InjOn G D ∧ G 0 = w ∧
      TendstoLocallyUniformlyOn (fun n => sourceImage c r H n (a n)) G (freeFilter U) D ∧
      TendstoLocallyUniformlyOn (fun n => sourceImage c r H n (b n)) G (freeFilter U) D) :
    ∃ k T, IsMatchingLift c μ U r H w G₀ k T ∧ T ≠ 1 ∧ toPlaneMap T 0 = 0 ∧
      (∀ j S, IsMatchingLift c μ U r H w G₀ j S → S ≠ 1 → toPlaneMap S 0 = 0 →
        j =ᶠ[freeFilter U] k) ∧
      ∃ η : ℝ, 0 < η ∧ ∀ j S, IsMatchingLift c μ U r H w G₀ j S →
        0 < ‖toPlaneMap S 0‖ → η ≤ ‖toPlaneMap S 0‖ := by
  classical
  have hbound : ∃ η : ℝ, 0 < η ∧ ∀ j S, IsMatchingLift c μ U r H w G₀ j S →
      0 < ‖toPlaneMap S 0‖ → η ≤ ‖toPlaneMap S 0‖ := by
    by_contra! h
    exact hno (matching_pair_of_positive_norm_approach hh hlim hw fun η hη => by
      obtain ⟨j, S, hj, hpos, hlt⟩ := h η hη
      exact ⟨j, S, hj, hpos, hlt⟩)
  rcases positive_center_approach_or_center_fixing hsmall with hclose | ⟨k, T, hk, hT, hT0⟩
  · exact (hno (matching_pair_of_positive_norm_approach hh hlim hw hclose)).elim
  refine ⟨k, T, hk, hT, hT0, ?_, hbound⟩
  intro j S hj hS hS0
  by_contra hne
  obtain ⟨a, b, ρ, hab, hρ, hρ1, hhol, hinj, hw', ha, hb⟩ :=
    matching_pair_of_distinct_center_fixing_lags hh hlim hw hj hk hS hT hS0 hT0 hne
  exact hno ⟨a, b, ρ, -1, hab, hρ, hρ1, by simp, by
    simpa only [neg_one_mul] using And.intro hhol (And.intro hinj (And.intro hw' (And.intro ha hb)))⟩

/-- The derivative scale of the source chart tends to zero. This uses
the finite rescaled terminal limit before any matching lags are chosen. -/
theorem matching_source_chart_deriv_tendsto_zero
    {c : ℂ} {μ : ℂ → ℂ} {Γ : Set ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ}
    {m : ℕ} {H : SourceDiskData} {w : ℂ} {G₀ : ℂ → ℂ}
    (hh : MMatchData.MatchingHypotheses c μ Γ U r m H w)
    (hlim : TendstoLocallyUniformlyOn (fun n => sourceImage c r H n 0)
      G₀ (freeFilter U) unitDisk) :
    Tendsto (fun n => deriv (H.chart n (H.q n)) 0) (freeFilter U) (𝓝 0) := by
  let l := freeFilter U
  let _ : l.NeBot := U.1.neBot
  have hD : _root_.D12Complex.IsDomain unitDisk :=
    ⟨⟨0, unitDisk_zero⟩, isOpen_ball, (convex_ball _ _).isPreconnected⟩
  let χ (n : ℕ) := H.chart n (H.q n)
  have hχ : ∀ᶠ n in l, Base.UnivalentOn unitDisk (χ n) ∧ χ n 0 = H.x n := by
    filter_upwards [hh.1.2.2.2.1] with n hn
    have h := hn.2.2 _ le_rfl
    exact ⟨⟨h.1.1, h.1.2.2.2.2.1.injOn⟩, by simpa [χ, CPuzzleDef.lagPoint] using h.2⟩
  have hhol := (terminal_limit_regular hh hlim).1
  have hvanish : TendstoLocallyUniformlyOn (fun n => (Exp.f c)^[H.q n] ∘ χ n)
      (fun _ => 0) l unitDisk := by
    apply isOpen_ball.tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr
    intro z hz
    have hx := locally_uniform_eval isOpen_ball hlim hz (hhol.2 z hz).continuousAt
    have hr : Tendsto (fun n => (r n : ℂ)) l (𝓝 0) := by
      simpa only [Complex.ofReal_zero, Function.comp_def] using
        (Complex.continuous_ofReal.tendsto 0).comp hh.1.2.2.1.2
    have hprod : Tendsto (fun p : ℕ × ℂ => sourceImage c r H p.1 0 p.2 * (r p.1 : ℂ))
        (l ×ˢ 𝓝 z) (𝓝 0) := by
      simpa only [mul_zero, Function.comp_apply] using
        hx.mul (hr.comp (tendsto_fst : Tendsto Prod.fst (l ×ˢ 𝓝 z) l))
    have hfact (n : ℕ) (y : ℂ) :
        sourceImage c r H n 0 y * (r n : ℂ) = (Exp.f c)^[H.q n] (χ n y) := by
      simpa only [MImages.sourceImage, Nat.sub_zero, χ] using
        div_mul_cancel₀ ((Exp.f c)^[H.q n] (χ n y))
          (Complex.ofReal_ne_zero.mpr (hh.1.2.2.1.1 n).ne')
    simpa only [hfact, mul_zero, Function.comp_apply] using
      (tendsto_const_nhds.prodMk_nhds hprod :
        Tendsto (fun p : ℕ × ℂ => ((0 : ℂ), sourceImage c r H p.1 0 p.2 * (r p.1 : ℂ)))
          (l ×ˢ 𝓝 z) (𝓝 (0, 0))) |>.mono_right
        (nhds_le_uniformity (0 : ℂ))
  obtain ⟨K, hK, _, hx⟩ := hh.2.2.2.2.1
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  exact chart_deriv_tendsto_zero l (fun _ => unitDisk) χ (fun _ => 0) H.q
    hh.1.1.1.1 hD unitDisk_zero (fun _ _ h => Eventually.of_forall fun _ => h)
    (hχ.mono fun _ h => h.1) tendsto_const_nhds
    (Eventually.of_forall fun _ => by rw [hh.1.1.1.2.1]; exact mem_univ _)
    ⟨R, hχ.mono fun n hn => hn.2 ▸ mem_closedBall_zero_iff.mp (hR (hx n))⟩
    ⟨unitDisk, isOpen_ball, unitDisk_zero, Or.inl hvanish⟩

open private pair_comp pair_symm from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Disk
open _root_.D12Complex (DiskPhiInv)
open CPuzzleDef (lagPoint lagPiece PuzzleAdmissible)
open CHeightDef (IsLagRiemannPair)
open private lagPiece_mapsTo_iterate from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CStep

/-- Mark the source chart at a new point and change coordinates at each lag.
At coordinate zero retain the given mark, including indices where the
history supplies no chart normalization. -/
noncomputable def recenteredSourceDisk (c : ℂ) (H : SourceDiskData) (p : ℕ → ℂ) :
    SourceDiskData :=
  let x := fun n => if p n = 0 then H.x n else H.chart n (H.q n) (p n)
  let a := fun n i => H.invChart n i (lagPoint c (x n) (H.q n) i)
  ⟨x, H.q, fun n i => H.chart n i ∘ DiskPhiInv (a n i),
    fun n i => DiskPhi (a n i) ∘ H.invChart n i⟩

private theorem recenteredSourceDisk_mark
    {c : ℂ} {Γ : Set ℂ} {m n : ℕ} {H : SourceDiskData} {p : ℕ → ℂ}
    (hχ : IsLagRiemannPair c Γ (H.x n) (H.q n) m (H.q n)
      (H.chart n (H.q n)) (H.invChart n (H.q n))) :
    (recenteredSourceDisk c H p).x n = H.chart n (H.q n) (p n) := by
  have hzero : H.chart n (H.q n) 0 = H.x n := by
    simpa [CPuzzleDef.lagPoint] using hχ.2
  change (if p n = 0 then H.x n else H.chart n (H.q n) (p n)) = _
  split
  · rename_i h
    rw [h, hzero]
  · rfl

theorem recenteredSourceDisk_charts
    {c : ℂ} {Γ : Set ℂ} {m n : ℕ} {H : SourceDiskData} {p : ℕ → ℂ}
    (hadm : PuzzleAdmissible c Γ (H.x n) (H.q n) m)
    (hχ : ∀ i ≤ H.q n, IsLagRiemannPair c Γ (H.x n) (H.q n) m i
      (H.chart n i) (H.invChart n i))
    (hp : p n ∈ unitDisk) :
    let H' := recenteredSourceDisk c H p
    (∀ i ≤ H.q n, lagPiece c Γ (H'.x n) (H.q n) m i = lagPiece c Γ (H.x n) (H.q n) m i) ∧
    PuzzleAdmissible c Γ (H'.x n) (H.q n) m ∧
    (∀ i ≤ H.q n, IsLagRiemannPair c Γ (H'.x n) (H.q n) m i (H'.chart n i) (H'.invChart n i)) ∧
    EqOn (H'.chart n (H.q n)) (H.chart n (H.q n) ∘ DiskPhiInv (p n)) unitDisk := by
  let H' := recenteredSourceDisk c H p
  have hmark : H'.x n = H.chart n (H.q n) (p n) := recenteredSourceDisk_mark (hχ _ le_rfl)
  have hx : H'.x n ∈ lagPiece c Γ (H.x n) (H.q n) m (H.q n) :=
    hmark.symm ▸ (hχ _ le_rfl).1.2.2.1 hp
  have hy (i : ℕ) (hi : i ≤ H.q n) :
      lagPoint c (H'.x n) (H.q n) i ∈ lagPiece c Γ (H.x n) (H.q n) m i := by
    exact lagPiece_mapsTo_iterate hadm hi le_rfl hx
  have heq (i : ℕ) (hi : i ≤ H.q n) :
      lagPiece c Γ (H'.x n) (H.q n) m i = lagPiece c Γ (H.x n) (H.q n) m i :=
    (connectedComponentIn_eq (hy i hi)).symm
  refine ⟨heq, fun i hi => connectedComponentIn_subset _ _ (hy i hi), ?_, ?_⟩
  · intro i hi
    let y := lagPoint c (H'.x n) (H.q n) i
    let a := H.invChart n i y
    have ha : a ∈ unitDisk := (hχ i hi).1.2.2.2.1 (hy i hi)
    have hpair := _root_.D12Complex.DiskAutomorphisms.phi_biholomorphicPair a ha
    have hchange := pair_comp (hχ i hi).1 (pair_symm hpair)
    refine ⟨heq i hi ▸ hchange, ?_⟩
    change H.chart n i (DiskPhiInv a 0) = y
    rw [show DiskPhiInv a 0 = a by simp [DiskPhiInv]]
    exact (hχ i hi).1.2.2.2.2.2 (hy i hi)
  · intro z _
    have hp' : H.invChart n (H.q n) (lagPoint c (H'.x n) (H.q n) (H.q n)) = p n := by
      simpa only [CPuzzleDef.lagPoint, Nat.sub_self, Function.iterate_zero, id_eq, hmark]
        using (hχ _ le_rfl).1.2.2.2.2.1 hp
    change H.chart n (H.q n) (DiskPhiInv
      (H.invChart n (H.q n) (lagPoint c (H'.x n) (H.q n) (H.q n))) z) =
      H.chart n (H.q n) (DiskPhiInv (p n) z)
    rw [hp']

/-- Recentring changes each source image by the same inverse disk
coordinate map, including lags with no effectiveness assertion. -/
theorem recenteredSourceDisk_sourceImage
    {c : ℂ} {Γ : Set ℂ} {m n : ℕ} {r : ℕ → ℝ} {H : SourceDiskData} {p : ℕ → ℂ}
    (hadm : PuzzleAdmissible c Γ (H.x n) (H.q n) m)
    (hχ : ∀ i ≤ H.q n, IsLagRiemannPair c Γ (H.x n) (H.q n) m i
      (H.chart n i) (H.invChart n i))
    (hp : p n ∈ unitDisk) (i : ℕ) :
    EqOn (sourceImage c r H n i)
      (sourceImage c r (recenteredSourceDisk c H p) n i ∘ DiskPhi (p n)) unitDisk := by
  have hpair := _root_.D12Complex.DiskAutomorphisms.phi_biholomorphicPair (p n) hp
  have hech := (recenteredSourceDisk_charts hadm hχ hp).2.2.2
  intro z hz
  change (Exp.f c)^[H.q n - i] (H.chart n (H.q n) z) / (r n : ℂ) =
    (Exp.f c)^[H.q n - i] ((recenteredSourceDisk c H p).chart n (H.q n) (DiskPhi (p n) z)) / (r n : ℂ)
  rw [hech (hpair.2.2.1 hz), Function.comp_apply, hpair.2.2.2.2.1 hz]

open scoped BigOperators
open private iterateChart_deriv_zero lagComponent lagPoint_mem from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CLocalWidth

/-- The width ratio at a positive lag is the disk transition derivative
at the center. The product form also holds when the terminal width vanishes. -/
theorem source_relativeWidth_eq_transition_deriv_mul
    {c : ℂ} {Γ : Set ℂ} {m n i : ℕ} {H : SourceDiskData}
    (hΓ : CPuzzleDef.PuzzleBoundary c Γ)
    (hadm : PuzzleAdmissible c Γ (H.x n) (H.q n) m)
    (hi : 1 ≤ i) (hiq : i ≤ H.q n)
    (hχ : IsLagRiemannPair c Γ (H.x n) (H.q n) m (H.q n)
      (H.chart n (H.q n)) (H.invChart n (H.q n)))
    (hχi : IsLagRiemannPair c Γ (H.x n) (H.q n) m i (H.chart n i) (H.invChart n i)) :
    CWidthDef.relativeWidth c Γ (H.x n) (H.q n) m (H.q n) =
      CWidthDef.relativeWidth c Γ (H.x n) (H.q n) m i *
      ‖deriv (MImages.sourceTransition c H n i) 0‖ := by
  let q := H.q n
  let P := fun j => CLossDef.B (CHeightDef.lagHeight c Γ (H.x n) q m j).toReal
  let F := (Exp.f c)^[q - i] ∘ H.chart n q
  let ψ := MImages.sourceTransition c H n i
  obtain ⟨hψ, _, hψ0⟩ := sourceTransition_on_disk c Γ m H n i hiq hadm hχ hχi
  have hψ0' : ψ 0 = 0 := hψ0
  have hF : EqOn F (H.chart n i ∘ ψ) unitDisk := by
    intro z hz
    exact (hχi.1.2.2.2.2.2 (lagPiece_mapsTo_iterate hadm hiq le_rfl
      (hχ.1.2.2.1 hz))).symm
  have hFe : F =ᶠ[𝓝 (0 : ℂ)] H.chart n i ∘ ψ :=
    (isOpen_ball.eventually_mem unitDisk_zero).mono hF
  have hDf : deriv F 0 = deriv (H.chart n i ∘ ψ) 0 := hFe.deriv_eq
  have hψd : DifferentiableAt ℂ ψ 0 := hψ.2 _ unitDisk_zero
  have hchain : deriv (H.chart n i ∘ ψ) 0 = deriv (H.chart n i) 0 * deriv ψ 0 := by
    have hχd : DifferentiableAt ℂ (H.chart n i) (ψ 0) := by
      rw [hψ0']
      exact hχi.1.1.2 _ unitDisk_zero
    rw [deriv_comp 0 hχd hψd, hψ0']
  obtain ⟨hC, hCe⟩ := lagComponent hΓ hadm hiq (lagPoint_mem hadm hiq)
  have hrad := conformalRadius_eq_norm_deriv hC (hCe.symm ▸ hχi.1) hχi.2
  have hrpos : 0 < CHeightDef.lagRadius c Γ (H.x n) q m i := conformalRadius_pos hC
  have hprod : ‖deriv ψ 0‖ = ∏ j ∈ Finset.Ico i q, P j := by
    have h := iterateChart_deriv_zero hΓ hadm le_rfl hχ hiq
    change ‖deriv F 0‖ = _ at h
    rw [hDf, hchain, norm_mul, ← hrad] at h
    exact mul_left_cancel₀ hrpos.ne' h
  change _ * (∏ j ∈ Finset.Ico 1 q, P j) = _ * (∏ j ∈ Finset.Ico 1 i, P j) * ‖deriv ψ 0‖
  rw [hprod, mul_assoc, Finset.prod_Ico_consecutive P hi hiq]

open private sphere_dist sphereMetric from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.NormalUltra

/-- Near equality in Schwarz's derivative inequality gives a rotation
limit on the disk, on the given ultrafilter. -/
theorem disk_maps_tendsto_rotation_of_deriv_norm
    (U : FreeUltrafilter) (F : ℕ → ℂ → ℂ)
    (hF : ∀ᶠ n in freeFilter U, HolomorphicOn unitDisk (F n) ∧
      MapsTo (F n) unitDisk unitDisk ∧ F n 0 = 0)
    (hder : Tendsto (fun n => ‖deriv (F n) 0‖) (freeFilter U) (𝓝 1)) :
    ∃ u : ℂ, ‖u‖ = 1 ∧
      TendstoLocallyUniformlyOn F (fun z => u * z) (freeFilter U) unitDisk := by
  let _ : (freeFilter U).NeBot := U.1.neBot
  have hD : _root_.D12Complex.IsDomain unitDisk :=
    ⟨⟨0, unitDisk_zero⟩, isOpen_ball, (convex_ball _ _).isPreconnected⟩
  have hhol := hF.mono fun _ hn => hn.1
  obtain ⟨S, hS⟩ := spherical_ultralimit_of_bounded U (fun _ => unitDisk) unitDisk F hD
    hhol (fun K _ hKD => ⟨1, hF.mono fun _ hn => ⟨hKD,
      fun _ hz => (mem_ball_zero_iff.mp (hn.2.1 (hKD hz))).le⟩⟩)
  rcases finite_spherical_ultralimit U (fun _ => unitDisk) unitDisk F S hD hhol hS with
    ⟨_, hconv⟩ | hinfty
  · let G := _root_.D12Complex.scalarFinitePart S
    have h := locally_uniform_of_holomorphicConvergesOn hconv
    have hG0 : G 0 = 0 := tendsto_nhds_unique (h.tendsto_at unitDisk_zero)
      (tendsto_const_nhds.congr' (hF.mono fun _ hn => hn.2.2.symm))
    have hGmap : MapsTo G unitDisk unitDisk := by
      intro z hz
      have hle := le_of_tendsto (h.tendsto_at hz).norm (hF.mono fun n hn =>
        _root_.D12Complex.Schwarz.norm_le_norm (F n) hn.1 hn.2.1 hn.2.2 z hz)
      exact mem_ball_zero_iff.mpr (hle.trans_lt (mem_ball_zero_iff.mp hz))
    have hd := (h.deriv (hhol.mono fun n hn z hz => (hn.2 z hz).differentiableWithinAt)
      isOpen_ball).tendsto_at unitDisk_zero
    have hd' : ‖deriv G 0‖ = 1 := tendsto_nhds_unique hd.norm hder
    obtain ⟨u, hu, he⟩ := _root_.D12Complex.Schwarz.rotation_of_norm_deriv_eq_one
      G hconv.1 hGmap hG0 hd'
    exact ⟨u, hu, h.congr_right he⟩
  · let _ : MetricSpace Base.Sphere := sphereMetric
    have he0 := hinfty unitDisk_zero
    let x := _root_.D12Complex.sphereFinite 0
    have hx : (_root_.D12Complex.sphereInfty : Base.Sphere) ≠ x :=
      (OnePoint.coe_ne_infty (0 : ℂ)).symm
    obtain ⟨n, hn, h0⟩ := (((hS {0} (isCompact_singleton) (singleton_subset_iff.mpr unitDisk_zero)).2
      (dist _root_.D12Complex.sphereInfty x) (dist_pos.mpr hx)).and hF).exists
    have he := hn 0 (mem_singleton 0)
    change Base.chordal (S 0) (_root_.D12Complex.sphereFinite (F n 0)) <
      dist _root_.D12Complex.sphereInfty x at he
    rw [h0.2.2, he0, Base.chordal, ← sphere_dist] at he
    exact (lt_irrefl _ he).elim

/-- A fixed small displacement of the source coordinate preserves the
uniform lower modulus bound at all positive lags strictly below the source. -/
theorem matching_sourceImage_recenter_lower_bound
    {c : ℂ} {μ : ℂ → ℂ} {Γ : Set ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ}
    {m : ℕ} {H : SourceDiskData} {w : ℂ} {G₀ : ℂ → ℂ}
    (hh : MMatchData.MatchingHypotheses c μ Γ U r m H w)
    (hlim : TendstoLocallyUniformlyOn (fun n => sourceImage c r H n 0)
      G₀ (freeFilter U) unitDisk) :
    ∃ τ δ : ℝ, 0 < τ ∧ 0 < δ ∧ ∀ᶠ n in freeFilter U,
      ∀ i, 1 ≤ i → i < H.q n → ∀ z ∈ closedBall (0 : ℂ) τ,
        δ ≤ ‖sourceImage c r H n i z‖ := by
  let l := freeFilter U
  let _ : l.NeBot := U.1.neBot
  obtain ⟨hhol, hd⟩ := terminal_limit_regular hh hlim
  have hconv := holomorphicConvergesOn_of_locally_uniform hhol
    (holomorphicOn_sourceImage_eventually hh.1 (fun _ => 0)) hlim
  obtain ⟨R, _, hR, _, hRsub, _, _, _, _, _, _, huni, _, _⟩ :=
    regularInverseGermConvergence l (fun _ => unitDisk) unitDisk
      (fun n => sourceImage c r H n 0) G₀ 0 unitDisk
      hconv unitDisk_zero hd isOpen_ball unitDisk_zero
  obtain ⟨_, C, _, hC, hK⟩ := koebe_twoPoint (1 / 2) (by norm_num) (by norm_num)
  obtain ⟨δ, hδ, hlower⟩ := hh.1.2.2.2.2.2.1
  let τ := min (R / 2) (R / (8 * C))
  refine ⟨τ, δ / 2, lt_min (half_pos hR) (by positivity), half_pos hδ, ?_⟩
  filter_upwards [huni, hh.1.2.2.2.1, hlower] with n hn hchart hl i hi hiq z hz
  let g := sourceImage c r H n i
  have hr := hh.1.2.2.1.1 n
  have hD : ball (0 : ℂ) R ⊆ unitDisk := fun _ hy => (hRsub (ball_subset_closedBall hy)).1
  have hchartq := hchart.2.2 _ le_rfl
  have hg : Base.UnivalentOn (ball 0 R) g := by
    refine ⟨⟨isOpen_ball, fun x hx => ?_⟩, ?_⟩
    · exact ((((f_differentiable c).iterate _ _).comp x (hchartq.1.1.2 x (hD hx))).div_const _)
    · intro x hx y hy he
      apply hn.2.1.2 hx hy
      change MImages.sourceImage c r H n 0 x = MImages.sourceImage c r H n 0 y
      rw [sourceImage_factor c r H n i hr.ne' hiq.le]
      exact congrArg (Scales.rescaledIterate c r (fun _ => i) n) he
  have h0 : ∀ z : ℂ, g z ≠ 0 := fun y =>
    div_ne_zero (iterate_ne_zero hh.1.1.1.1 (show 0 < H.q n - i by omega) _)
      (Complex.ofReal_ne_zero.mpr hr.ne')
  have hnorm : δ ≤ ‖g 0‖ := by
    have hc : H.chart n (H.q n) 0 = H.x n := by
      simpa [CPuzzleDef.lagPoint] using hchartq.2
    change δ ≤ ‖(Exp.f c)^[H.q n - i] (H.chart n (H.q n) 0) / (r n : ℂ)‖
    rw [hc, norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le]
    exact (le_div_iff₀ hr).mpr (hl i hi hiq.le)
  have hquarter : R * ‖deriv g 0‖ / 4 ≤ ‖g 0‖ := by
    by_contra! ht
    have hz' : (0 : ℂ) ∈ ball (g 0) (R * ‖deriv g 0‖ / 4) := by
      simpa [mem_ball, dist_zero_left] using ht
    obtain ⟨y, _, hy⟩ := quarter g 0 R hR hg hz'
    exact h0 y hy
  by_cases hz0 : z = 0
  · simpa only [hz0] using (half_le_self hδ.le).trans hnorm
  have hsmall : ‖z‖ ≤ R / (8 * C) :=
    (mem_closedBall_zero_iff.mp hz).trans (min_le_right _ _)
  have hzK : z ∈ closedBall (0 : ℂ) ((1 / 2) * R) := by
    apply mem_closedBall_zero_iff.mpr
    exact (mem_closedBall_zero_iff.mp hz).trans ((min_le_left _ _).trans (by ring_nf; rfl))
  have h0K : (0 : ℂ) ∈ closedBall (0 : ℂ) ((1 / 2) * R) :=
    mem_closedBall_self (by positivity)
  have hquot := ((hK g 0 R hR hg 0 h0K z hzK).2 (Ne.symm hz0)).2
  rw [sub_zero, norm_div] at hquot
  have hdist := (div_le_iff₀ (norm_pos_iff.mpr hz0)).mp hquot
  have hdist' : ‖g z - g 0‖ ≤ ‖g 0‖ / 2 := by
    have h1 : C * ‖z‖ ≤ R / 8 := by
      calc
        C * ‖z‖ ≤ C * (R / (8 * C)) := mul_le_mul_of_nonneg_left hsmall hC.le
        _ = R / 8 := by field_simp
    calc
      ‖g z - g 0‖ ≤ (C * ‖z‖) * ‖deriv g 0‖ := by simpa only [mul_right_comm] using hdist
      _ ≤ (R / 8) * ‖deriv g 0‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ ≤ ‖g 0‖ / 2 := by linarith
  have htriangle := norm_sub_le (g z) (g z - g 0)
  rw [sub_sub_cancel] at htriangle
  linarith

/-- An old tail transition tested by the relative-width hypothesis
converges to a rotation on the common source disk. -/
theorem matching_tail_transition_tendsto_rotation
    {c : ℂ} {μ : ℂ → ℂ} {Γ : Set ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ}
    {m : ℕ} {H : SourceDiskData} {w : ℂ}
    (hh : MMatchData.MatchingHypotheses c μ Γ U r m H w)
    (i : ℕ → ℕ) (hi : ∀ᶠ n in freeFilter U, 1 ≤ i n ∧ i n ≤ H.q n)
    (hsmall : Tendsto (fun n => Exp.b c (i n) / ENNReal.ofReal (r n))
      (freeFilter U) (𝓝 0)) :
    ∃ u : ℂ, ‖u‖ = 1 ∧
      TendstoLocallyUniformlyOn (fun n => MImages.sourceTransition c H n (i n))
        (fun z => u * z) (freeFilter U) unitDisk := by
  have hmaps : ∀ᶠ n in freeFilter U,
      HolomorphicOn unitDisk (MImages.sourceTransition c H n (i n)) ∧
      MapsTo (MImages.sourceTransition c H n (i n)) unitDisk unitDisk ∧
      MImages.sourceTransition c H n (i n) 0 = 0 := by
    filter_upwards [hh.1.2.2.2.1, hi] with n hn hni
    exact sourceTransition_on_disk c Γ m H n (i n) hni.2 hn.2.1
      (hn.2.2 _ le_rfl) (hn.2.2 _ hni.2)
  obtain ⟨a, ha, haW⟩ := hh.1.2.2.2.2.2.2.2
  have hpos : ∀ᶠ n in freeFilter U,
      0 < CWidthDef.relativeWidth c Γ (H.x n) (H.q n) m (H.q n) :=
    haW.mono fun n hn => by
      exact pos_of_mul_pos_right (zero_lt_one.trans_le hn) ha.le
  have he : ∀ᶠ n in freeFilter U,
      CWidthDef.relativeWidth c Γ (H.x n) (H.q n) m (H.q n) /
        CWidthDef.relativeWidth c Γ (H.x n) (H.q n) m (i n) =
          ‖deriv (MImages.sourceTransition c H n (i n)) 0‖ := by
    filter_upwards [hh.1.2.2.2.1, hi, hpos] with n hn hni hW
    have heq := source_relativeWidth_eq_transition_deriv_mul hh.1.2.1 hn.2.1
      hni.1 hni.2 (hn.2.2 _ le_rfl) (hn.2.2 _ hni.2)
    have hne : CWidthDef.relativeWidth c Γ (H.x n) (H.q n) m (i n) ≠ 0 := by
      intro hz
      rw [hz, zero_mul] at heq
      exact hW.ne' heq
    apply (div_eq_iff hne).mpr
    simpa only [mul_comm] using heq
  exact disk_maps_tendsto_rotation_of_deriv_norm U _ hmaps
    ((hh.2.1 (i) hi hsmall).congr' he)

/-- The new transition is obtained by conjugating the old one by the
Möbius coordinates centered at the new source and target marks. -/
theorem recenteredSourceDisk_transition
    {c : ℂ} {Γ : Set ℂ} {m n i : ℕ} {H : SourceDiskData} {p : ℕ → ℂ}
    (hadm : PuzzleAdmissible c Γ (H.x n) (H.q n) m)
    (hχ : ∀ i ≤ H.q n, IsLagRiemannPair c Γ (H.x n) (H.q n) m i
      (H.chart n i) (H.invChart n i))
    (hp : p n ∈ unitDisk) :
    let ψ := MImages.sourceTransition c H n i
    EqOn (MImages.sourceTransition c (recenteredSourceDisk c H p) n i)
      (DiskPhi (ψ (p n)) ∘ ψ ∘ DiskPhiInv (p n)) unitDisk := by
  intro ψ z hz
  have hpair := _root_.D12Complex.DiskAutomorphisms.phi_biholomorphicPair (p n) hp
  have hech := (recenteredSourceDisk_charts hadm hχ hp).2.2.2
  have h := hech hz
  change (recenteredSourceDisk c H p).chart n (H.q n) z =
    H.chart n (H.q n) (DiskPhiInv (p n) z) at h
  change DiskPhi (H.invChart n i (lagPoint c ((recenteredSourceDisk c H p).x n) (H.q n) i))
      (H.invChart n i ((Exp.f c)^[H.q n - i] ((recenteredSourceDisk c H p).chart n (H.q n) z))) =
    DiskPhi (H.invChart n i (lagPoint c (H.chart n (H.q n) (p n)) (H.q n) i))
      (H.invChart n i ((Exp.f c)^[H.q n - i] (H.chart n (H.q n) (DiskPhiInv (p n) z))))
  rw [recenteredSourceDisk_mark (hχ _ le_rfl), h]

open private normalized normalized_deriv_norm
  from MathGenome.Internal.ComplexAnalysis.D12Complex.Ch06.SchwarzPick

/-- The tail condition persists under recentering as soon as the
recentered terminal width is eventually positive. -/
theorem recenteredSourceDisk_widthTailStable
    {c : ℂ} {μ : ℂ → ℂ} {Γ : Set ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ}
    {m : ℕ} {H : SourceDiskData} {w p : ℂ} {a : ℕ → ℂ}
    (hh : MMatchData.MatchingHypotheses c μ Γ U r m H w)
    (hp : p ∈ unitDisk) (ha : Tendsto a (freeFilter U) (𝓝 p))
    (hpos : ∀ᶠ n in freeFilter U,
      0 < CWidthDef.relativeWidth c Γ ((recenteredSourceDisk c H a).x n) (H.q n) m (H.q n)) :
    MWidthTail.WidthTailStable U c Γ true (recenteredSourceDisk c H a).x H.q (fun _ => m) r := by
  intro i hi hsmall
  let l := freeFilter U
  let H' := recenteredSourceDisk c H a
  let ψ n := MImages.sourceTransition c H n (i n)
  have had : ∀ᶠ n in l, a n ∈ unitDisk := ha.eventually (isOpen_ball.mem_nhds hp)
  have hmaps : ∀ᶠ n in l, HolomorphicOn unitDisk (ψ n) ∧ MapsTo (ψ n) unitDisk unitDisk := by
    filter_upwards [hh.1.2.2.2.1, hi] with n hn hni
    exact (sourceTransition_on_disk c Γ m H n (i n) hni.2 hn.2.1
      (hn.2.2 _ le_rfl) (hn.2.2 _ hni.2)).imp_right fun h => h.1
  obtain ⟨u, hu, hrot⟩ := matching_tail_transition_tendsto_rotation hh i hi hsmall
  have hval : Tendsto (fun n => ψ n (a n)) l (𝓝 (u * p)) :=
    (locally_uniform_eval isOpen_ball hrot hp (continuousAt_const.mul continuousAt_id)).comp
      (tendsto_id.prodMk ha)
  have hder := hrot.deriv (hmaps.mono fun _ hn z hz => (hn.1.2 z hz).differentiableWithinAt)
    isOpen_ball
  have hde (z : ℂ) : deriv (fun z => u * z) z = u := by
    simpa only [mul_one, id_eq] using ((hasDerivAt_id z).const_mul u).deriv
  have hder' : TendstoLocallyUniformlyOn (fun n => deriv (ψ n)) (fun _ => u) l unitDisk :=
    hder.congr_right fun z _ => hde z
  have hmul : Tendsto (fun n => deriv (ψ n) (a n)) l (𝓝 u) :=
    (locally_uniform_eval isOpen_ball hder' hp continuousAt_const).comp (tendsto_id.prodMk ha)
  have hgap : 1 - ‖u * p‖ ^ 2 ≠ 0 := by
    rw [norm_mul, hu, one_mul]
    have h : ‖p‖ < 1 := mem_ball_zero_iff.mp hp
    nlinarith [norm_nonneg p]
  have hmetric : Tendsto
      (fun n => ‖deriv (ψ n) (a n)‖ / (1 - ‖ψ n (a n)‖ ^ 2) * (1 - ‖a n‖ ^ 2))
      l (𝓝 1) := by
    have hconst : Tendsto (fun _ : ℕ => (1 : ℝ)) l (𝓝 1) := tendsto_const_nhds
    have h := ((hmul.norm.div (hconst.sub (hval.norm.pow 2)) hgap).mul
        (hconst.sub (ha.norm.pow 2)))
    rw [norm_mul, hu, one_mul] at h hgap
    simpa only [Pi.div_apply, one_div_mul_cancel hgap] using h
  apply hmetric.congr'
  filter_upwards [hh.1.2.2.2.1, hi, had, hmaps, hpos] with n hn hni ha' hmap hW
  have he := recenteredSourceDisk_transition (i := i n) hn.2.1 hn.2.2 ha'
  have he' : MImages.sourceTransition c H' n (i n) =ᶠ[𝓝 (0 : ℂ)] normalized (ψ n) (a n) :=
    (isOpen_ball.eventually_mem unitDisk_zero).mono he
  obtain ⟨_, hadm, hcharts, _⟩ := recenteredSourceDisk_charts hn.2.1 hn.2.2 ha'
  have hwidth := source_relativeWidth_eq_transition_deriv_mul hh.1.2.1 hadm hni.1 hni.2
    (hcharts _ le_rfl) (hcharts _ hni.2)
  rw [he'.deriv_eq, normalized_deriv_norm hmap.1 hmap.2 ha'] at hwidth
  change CWidthDef.relativeWidth c Γ (H'.x n) (H.q n) m (H.q n) =
    CWidthDef.relativeWidth c Γ (H'.x n) (H.q n) m (i n) * _ at hwidth
  have hne : CWidthDef.relativeWidth c Γ (H'.x n) (H.q n) m (i n) ≠ 0 := by
    intro h
    rw [h, zero_mul] at hwidth
    exact hW.ne' hwidth
  change _ = CWidthDef.relativeWidth c Γ (H'.x n) (H.q n) m (H.q n) /
    CWidthDef.relativeWidth c Γ (H'.x n) (H.q n) m (i n)
  symm
  apply (div_eq_iff hne).mpr
  simpa only [mul_comm] using hwidth

/-- A finite, locally conformal terminal limit at a nonzero mark supplies
the two-sided relative terminal width bound for the marked charts. -/
theorem relativeWidth_asymp_of_terminal_limit
    {c : ℂ} {Γ : Set ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ}
    {m : ℕ} {H : SourceDiskData} {G : ℂ → ℂ}
    (hb : CPuzzleDef.PuzzleBoundary c Γ) (hrec : Exp.Recurs c)
    (hr : Scales.IsScale U r)
    (hcharts : ∀ᶠ n in freeFilter U, 1 ≤ H.q n ∧
      PuzzleAdmissible c Γ (H.x n) (H.q n) m ∧
      ∀ i ≤ H.q n, IsLagRiemannPair c Γ (H.x n) (H.q n) m i (H.chart n i) (H.invChart n i))
    (hlim : TendstoLocallyUniformlyOn (fun n => sourceImage c r H n 0)
      G (freeFilter U) unitDisk)
    (hval : G 0 ≠ 0) (hderiv : deriv G 0 ≠ 0) :
    Limits.Asymp (freeFilter U)
      (fun n => CWidthDef.relativeWidth c Γ (H.x n) (H.q n) m (H.q n)) (fun _ => 1) := by
  let l := freeFilter U
  let _ : l.NeBot := U.1.neBot
  let y n := lagPoint c (H.x n) (H.q n) 0
  have hdiff : ∀ᶠ n in l, DifferentiableOn ℂ (sourceImage c r H n 0) unitDisk := by
    filter_upwards [hcharts] with n hn z hz
    exact ((((f_differentiable c).iterate _ _).comp z
      ((hn.2.2 _ le_rfl).1.1.2 z hz)).div_const _).differentiableWithinAt
  have hwlim : Tendsto (fun n => y n / (r n : ℂ)) l (𝓝 (G 0)) := by
    apply (hlim.tendsto_at unitDisk_zero).congr'
    filter_upwards [hcharts] with n hn
    change (Exp.f c)^[H.q n - 0] (H.chart n (H.q n) 0) / (r n : ℂ) = _
    rw [(hn.2.2 _ le_rfl).2]
    simp only [y, CPuzzleDef.lagPoint, Nat.sub_self, Function.iterate_zero, id_eq]
  have hy : Tendsto y l (𝓝 0) := by
    have hrC : Tendsto (fun n => (r n : ℂ)) l (𝓝 0) := by
      simpa only [l, Complex.ofReal_zero, Function.comp_def] using
        (Complex.continuous_ofReal.tendsto 0).comp hr.2
    have heq (n : ℕ) : (r n : ℂ) * (y n / (r n : ℂ)) = y n := by
      rw [mul_comm, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (hr.1 n).ne')]
    simpa only [zero_mul] using (hrC.mul hwlim).congr heq
  have hcentral_open : IsOpen (CPuzzleDef.centralPiece c Γ m) :=
    ((hb.2.2.1.preimage ((f_differentiable c).continuous.iterate m)).isOpen_compl
      ).connectedComponentIn
  have hcentral_mem : (0 : ℂ) ∈ CPuzzleDef.centralPiece c Γ m :=
    mem_connectedComponentIn (centralOrbitAvoids_of_recurs c Γ hb hrec m)
  have hcen : ∀ᶠ n in l, lagPiece c Γ (H.x n) (H.q n) m 0 = CPuzzleDef.centralPiece c Γ m :=
    (hy.eventually (hcentral_open.mem_nhds hcentral_mem)).mono fun n hn => by
      simpa [CPuzzleDef.lagPiece, CPuzzleDef.puzzlePiece, CPuzzleDef.centralPiece, y]
        using (connectedComponentIn_eq hn).symm
  obtain ⟨n, hn, hnc⟩ := (hcharts.and hcen).exists
  obtain ⟨φ, η, hφη, hφ⟩ := terminal_chart hb hn.2.1 hnc
  have hη0 : η 0 = 0 := by
    simpa only [hφ] using hφη.2.2.2.2.1 unitDisk_zero
  have hp : Tendsto (fun n => η (y n)) l (𝓝 0) := by
    rw [← hη0]
    exact ((hφη.2.1.2 0 hcentral_mem).continuousAt.tendsto).comp hy
  have hpnorm : Tendsto (fun n => ‖η (y n)‖) l (𝓝 0) := by
    simpa only [norm_zero] using hp.norm
  have hφinj : Base.UnivalentOn unitDisk φ := ⟨hφη.1, hφη.2.2.2.2.1.injOn⟩
  obtain ⟨A, B, _, hA, hB, _, hratio⟩ := relative_ratio_bounds
  let d := ‖deriv G 0‖
  let e := ‖G 0‖
  have hd : 0 < d := norm_pos_iff.mpr hderiv
  have he : 0 < e := norm_pos_iff.mpr hval
  have hdlim : Tendsto (fun n => ‖deriv (sourceImage c r H n 0) 0‖) l (𝓝 d) :=
    ((hlim.deriv hdiff isOpen_ball).tendsto_at unitDisk_zero).norm
  have hcoef : ∀ᶠ n in l, ∃ k : ℝ, e * A ≤ k ∧ k ≤ 4 * e * B ∧
      ‖deriv (sourceImage c r H n 0) 0‖ =
        k * CWidthDef.relativeWidth c Γ (H.x n) (H.q n) m (H.q n) := by
    filter_upwards [hcharts, hcen, hpnorm.eventually (Iio_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
      hwlim.norm.eventually (Ioo_mem_nhds (show e / 2 < e by linarith)
        (show e < 2 * e by linarith))] with n hc hce hsmall hyw
    let W := CWidthDef.relativeWidth c Γ (H.x n) (H.q n) m (H.q n)
    let χ := H.chart n (H.q n)
    let L := CWidthDef.relativeLagMap c (H.x n) (H.q n) (H.q n) χ
    let Q := ‖η (y n) * deriv φ (η (y n)) / φ (η (y n))‖
    obtain ⟨hpn, hder⟩ := relativeLagMap_deriv_zero hb hc.2.1 hc.1 le_rfl
      (hc.2.2 _ le_rfl) hce hφη hφ
    change ‖deriv L 0‖ = 2 * Q * W at hder
    have hp_pos : 0 < ‖η (y n)‖ := hpn.symm ▸ Real.exp_pos _
    obtain ⟨hlo, hhi, _⟩ := hratio φ hφinj hφ _ hp_pos hsmall.le
    have hL0 : L 0 = 0 := by
      change (Exp.f c)^[H.q n - 1] (H.chart n (H.q n) 0) - lagPoint c (H.x n) (H.q n) 1 = 0
      rw [(hc.2.2 _ le_rfl).2]
      exact sub_eq_zero.mpr (iterate_lagPoint c (H.x n) hc.1 le_rfl)
    have hLd : DifferentiableAt ℂ L 0 :=
      (((f_differentiable c).iterate _ _).comp 0
        ((hc.2.2 _ le_rfl).1.1.2 0 unitDisk_zero)).sub_const _
    have heq : sourceImage c r H n 0 = fun z => (y n / (r n : ℂ)) * Complex.exp (L z) := by
      funext z
      change (Exp.f c)^[H.q n - 0] (χ z) / (r n : ℂ) = _
      rw [Nat.sub_zero, relativeLagMap_exp hc.1 le_rfl (hc.2.2 _ le_rfl)]
      dsimp [CWidthDef.logarithmicTerminal, y, L]
      rw [div_mul_eq_mul_div]
    have hdz := (((Complex.hasDerivAt_exp (L 0)).comp 0 hLd.hasDerivAt).const_mul
      (y n / (r n : ℂ))).deriv
    rw [hL0, Complex.exp_zero, one_mul] at hdz
    refine ⟨2 * ‖y n / (r n : ℂ)‖ * Q, ?_, ?_, ?_⟩
    · calc
        e * A ≤ (2 * ‖y n / (r n : ℂ)‖) * A :=
          mul_le_mul_of_nonneg_right (by linarith [hyw.1]) hA.le
        _ ≤ _ := mul_le_mul_of_nonneg_left hlo (by positivity)
    · calc
        2 * ‖y n / (r n : ℂ)‖ * Q ≤ 2 * ‖y n / (r n : ℂ)‖ * B :=
          mul_le_mul_of_nonneg_left hhi (by positivity)
        _ ≤ 4 * e * B := mul_le_mul_of_nonneg_right (by linarith [hyw.2]) hB.le
    · rw [heq]
      change ‖deriv (fun z => (y n / (r n : ℂ)) * (Complex.exp ∘ L) z) 0‖ = _
      rw [hdz, norm_mul, hder]
      ring
  have hWbounds : ∀ᶠ n in l, d / (2 * (4 * e * B)) ≤
      CWidthDef.relativeWidth c Γ (H.x n) (H.q n) m (H.q n) ∧
      CWidthDef.relativeWidth c Γ (H.x n) (H.q n) m (H.q n) ≤ 2 * d / (e * A) := by
    filter_upwards [hcoef, hdlim.eventually (Ioo_mem_nhds (show d / 2 < d by linarith)
        (show d < 2 * d by linarith))] with n hn hd'
    obtain ⟨k, hlo, hhi, hk⟩ := hn
    rw [hk] at hd'
    have hkpos := (mul_pos he hA).trans_le hlo
    have hWpos := pos_of_mul_pos_right ((half_pos hd).trans hd'.1) hkpos.le
    constructor
    · apply (div_le_iff₀ (by positivity)).mpr
      have h := mul_le_mul_of_nonneg_right hhi hWpos.le
      nlinarith [hd'.1]
    · apply (le_div_iff₀ (by positivity)).mpr
      have h := mul_le_mul_of_nonneg_right hlo hWpos.le
      nlinarith [hd'.2]
  refine ⟨⟨2 * d / (e * A), by positivity, hWbounds.mono fun n hn => by simpa using hn.2⟩,
    ⟨2 * (4 * e * B) / d, by positivity, hWbounds.mono fun n hn => ?_⟩⟩
  have hp : 0 < 2 * (4 * e * B) := by positivity
  calc
    (1 : ℝ) ≤ (CWidthDef.relativeWidth c Γ (H.x n) (H.q n) m (H.q n) *
        (2 * (4 * e * B))) / d := (one_le_div hd).mpr ((div_le_iff₀ hp).mp hn.1)
    _ = _ := by ring

/-- The local maximal estimate used to choose a nearby Lebesgue mark.
Only the errors inside the enlarged ball contribute to the bound. -/
theorem measure_large_recentered_disk_errors_le
    (μ : ℂ → ℂ) (x : ℂ) (R s : ℝ) (a : ℝ≥0∞)
    (ha : a ≠ 0) (hat : a ≠ ∞) :
    Base.planeArea {y ∈ ball x R | ∃ t : ℝ, 0 < t ∧ t ≤ s ∧
      a < (∫⁻ z in ball y t, ‖μ z - μ x‖ₑ ∂Base.planeArea) /
        Base.planeArea (ball y t)} ≤
      25 * (∫⁻ z in ball x (R + s), ‖μ z - μ x‖ₑ ∂Base.planeArea) / a := by
  let g := (ball x (R + s)).indicator (fun z => ‖μ z - μ x‖ₑ)
  have hsub : {y ∈ ball x R | ∃ t : ℝ, 0 < t ∧ t ≤ s ∧
      a < (∫⁻ z in ball y t, ‖μ z - μ x‖ₑ ∂Base.planeArea) /
        Base.planeArea (ball y t)} ⊆
      {y | ∃ t : ℝ, 0 < t ∧ a < (∫⁻ z in ball y t, g z ∂Base.planeArea) /
        Base.planeArea (ball y t)} := by
    rintro y ⟨hy, t, ht, hts, ha'⟩
    refine ⟨t, ht, ?_⟩
    have hball : ball y t ⊆ ball x (R + s) := by
      intro z hz
      apply mem_ball.mpr
      exact (dist_triangle z y x).trans_lt
        (add_lt_add_of_lt_of_le
          (mem_ball.mp hz) (mem_ball.mp hy).le |>.trans_le (by linarith))
    have he : (∫⁻ z in ball y t, g z ∂Base.planeArea) =
        (∫⁻ z in ball y t, ‖μ z - μ x‖ₑ ∂Base.planeArea) := by
      apply setLIntegral_congr_fun measurableSet_ball
      intro z hz
      exact indicator_of_mem (hball hz) _
    rwa [he]
  have hb := ExpandedFA.SingularIntegrals.measure_goodBall_centers_le Base.planeArea g a ha hat
  rw [Complex.finrank_real_complex, show (5 : ℝ≥0∞) ^ 2 = 25 by norm_num] at hb
  exact (measure_mono hsub).trans (by simpa only [g, lintegral_indicator measurableSet_ball] using hb)

/-- A candidate set of sufficient area contains a point with controlled
local disk averages and any prescribed almost-everywhere property. -/
theorem exists_recentered_mark_with_small_disk_errors
    (μ : ℂ → ℂ) (x : ℂ) (R s : ℝ) (a : ℝ≥0∞)
    (ha : a ≠ 0) (hat : a ≠ ∞) {S : Set ℂ} (hS : S ⊆ ball x R)
    (harea : 25 * (∫⁻ z in ball x (R + s), ‖μ z - μ x‖ₑ ∂Base.planeArea) / a <
      Base.planeArea S)
    {P : ℂ → Prop} (hP : ∀ᵐ y ∂Base.planeArea, P y) :
    ∃ y ∈ S, P y ∧ ∀ t : ℝ, 0 < t → t ≤ s →
      (∫⁻ z in ball y t, ‖μ z - μ x‖ₑ ∂Base.planeArea) /
        Base.planeArea (ball y t) ≤ a := by
  classical
  let T := {y ∈ ball x R | ∃ t : ℝ, 0 < t ∧ t ≤ s ∧
    a < (∫⁻ z in ball y t, ‖μ z - μ x‖ₑ ∂Base.planeArea) / Base.planeArea (ball y t)}
  have hT : Base.planeArea T < Base.planeArea S :=
    (measure_large_recentered_disk_errors_le μ x R s a ha hat).trans_lt harea
  have hST : Base.planeArea (S \ T) ≠ 0 := by
    intro hzero
    have hle : Base.planeArea S ≤ Base.planeArea (T ∪ (S \ T)) :=
      measure_mono (show S ⊆ T ∪ (S \ T) from fun y hy => by
      by_cases hyT : y ∈ T
      · exact Or.inl hyT
      · exact Or.inr ⟨hy, hyT⟩)
    exact hT.not_ge (hle.trans ((measure_union_le T (S \ T)).trans (by rw [hzero, add_zero])))
  obtain ⟨y, hy, hyP⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hST (ae_restrict_of_ae hP)
  refine ⟨y, hy.1, hyP, fun t ht hts => le_of_not_gt fun hbad => hy.2 ?_⟩
  exact ⟨hS hy.1, t, ht, hts, hbad⟩

/-- Schwarz--Pick controls Euclidean motion from the image of the center
uniformly over all disk automorphisms. -/
private theorem disk_aut_dist_from_center (T : Aut unitDisk) {z : ℂ} (hz : z ∈ unitDisk) :
    dist (toPlaneMap T z) (toPlaneMap T 0) ≤ 2 * ‖z‖ := by
  have h := _root_.D12Complex.SchwarzPick.value_le (toPlaneMap T)
    (Aut.biholomorphicPair isOpen_ball T).1 (Aut.mapsTo T) 0 unitDisk_zero z hz
  let a := toPlaneMap T 0
  let b := toPlaneMap T z
  have ha : ‖a‖ < 1 := mem_ball_zero_iff.mp (Aut.mapsTo T unitDisk_zero)
  have hb : ‖b‖ < 1 := mem_ball_zero_iff.mp (Aut.mapsTo T hz)
  have hp : ‖star a * b‖ < 1 := by
    rw [norm_mul, norm_star]
    exact (mul_le_mul_of_nonneg_right ha.le (norm_nonneg b)).trans_lt (by simpa using hb)
  have hden : 1 - star a * b ≠ 0 := by
    intro he
    exact hp.ne (by rw [← sub_eq_zero.mp he, norm_one])
  have h' : ‖b - a‖ / ‖1 - star a * b‖ ≤ ‖z‖ := by
    simpa only [a, b, DiskPhi, norm_div, star_zero, zero_mul, sub_zero, div_one] using h
  rw [dist_eq_norm]
  calc
    ‖b - a‖ ≤ ‖z‖ * ‖1 - star a * b‖ := (div_le_iff₀ (norm_pos_iff.mpr hden)).mp h'
    _ ≤ ‖z‖ * 2 := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg z)
      exact (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
    _ = 2 * ‖z‖ := mul_comm _ _

/-- A nonidentity lift near a small displaced center yields a nonzero
displacement of the original center, unless the lift acts by the half-turn. -/
private theorem conjugated_lift_center_bound
    {A V : Aut unitDisk} {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ < 1)
    (hV : Geometry.hyperbolicDistance unitDisk (toPlaneMap V 0) 0 <
      ENNReal.ofReal (2 * Real.artanh δ)) :
    dist (toPlaneMap (A * V * A⁻¹) (toPlaneMap A 0)) (toPlaneMap A 0) < 2 * δ ∧
      ‖toPlaneMap (A * V * A⁻¹) 0‖ < 3 * ‖toPlaneMap A 0‖ + 2 * δ := by
  let S := A * V * A⁻¹
  let p := toPlaneMap A 0
  have hp : p ∈ unitDisk := Aut.mapsTo A unitDisk_zero
  have hS : toPlaneMap S p = toPlaneMap A (toPlaneMap V 0) := by
    have he : S * A = A * V := by simp [S, mul_assoc]
    simpa only [Aut.mul_apply _ _ unitDisk_zero, p] using
      congrArg (fun (B : Aut unitDisk) => toPlaneMap B 0) he
  have hdist : dist (toPlaneMap S p) p < 2 * δ := by
    rw [hS]
    exact (disk_aut_dist_from_center A (Aut.mapsTo V unitDisk_zero)).trans_lt
      (mul_lt_mul_of_pos_left
        (disk_displacement_controls_norm (Aut.mapsTo V unitDisk_zero) hδ hδ1 hV) (by norm_num))
  refine ⟨hdist, ?_⟩
  have hSp := disk_aut_dist_from_center S hp
  have h := dist_triangle4 (toPlaneMap S 0) (toPlaneMap S p) p (0 : ℂ)
  rw [dist_zero_right, dist_zero_right, dist_comm (toPlaneMap S 0) (toPlaneMap S p)] at h
  linarith

private theorem matching_lift_of_recentered_limit
    {c : ℂ} {μ : ℂ → ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ}
    {H H' : SourceDiskData} {w w' : ℂ} {G₀ G' : ℂ → ℂ}
    {A : Aut unitDisk} {B : ℕ → Aut unitDisk}
    (hG : ContinuousOn G' unitDisk)
    (hG' : EqOn G' (G₀ ∘ toPlaneMap A) unitDisk)
    (hB : TendstoLocallyUniformlyOn (fun n => toPlaneMap (B n)) (toPlaneMap A⁻¹)
      (freeFilter U) unitDisk)
    (hq : ∀ᶠ n in freeFilter U, H'.q n = H.q n)
    (hmap : ∀ᶠ n in freeFilter U, ∀ i, EqOn (sourceImage c r H n i)
      (sourceImage c r H' n i ∘ toPlaneMap (B n)) unitDisk)
    {k : ℕ → ℕ} {V : Aut unitDisk}
    (hM : IsMatchingLift c μ U r H' w' G' k V)
    (hcomp : connectedComponentIn (MRegular.regularLocus U r μ)
      (G₀ (toPlaneMap (A * V * A⁻¹) 0)) =
      connectedComponentIn (MRegular.regularLocus U r μ) w) :
    IsMatchingLift c μ U r H w G₀ k (A * V * A⁻¹) := by
  refine ⟨hM.1, ?_, ?_, hcomp⟩
  · filter_upwards [hM.2.1, hq] with n hn he
    exact he ▸ hn
  have hV := (Aut.biholomorphicPair isOpen_ball V).1
  have hF : ContinuousOn (G' ∘ toPlaneMap V) unitDisk :=
    hG.comp (fun z hz => (hV.2 z hz).continuousAt.continuousWithinAt) (Aut.mapsTo V)
  have hA := (Aut.biholomorphicPair isOpen_ball A⁻¹).1
  have h := locally_uniform_comp isOpen_ball isOpen_ball hM.2.2.1 hB hF
    (fun z hz => (hA.2 z hz).continuousAt.continuousWithinAt) (Aut.mapsTo A⁻¹)
  have h' : TendstoLocallyUniformlyOn (fun n => sourceImage c r H n (k n))
      ((G' ∘ toPlaneMap V) ∘ toPlaneMap A⁻¹) (freeFilter U) unitDisk := by
    apply h.congr_inseparable
    exact hmap.mono fun n hn z hz => Inseparable.of_eq ((hn (k n) hz).symm)
  apply h'.congr_right
  intro z hz
  simpa only [Function.comp_apply, Aut.mul_apply _ _ hz,
    Aut.mul_apply A V (Aut.mapsTo A⁻¹ hz)] using
    hG' (Aut.mapsTo V (Aut.mapsTo A⁻¹ hz))

/-- Recentring at sufficiently small nonzero disk points would turn the
frozen displacement premise into the matching pair. The change of charts
is written using the inverse coordinates from the original disk. -/
theorem source_matching_pair_of_recentered_histories
    (happroach : source_matching_approach_type)
    (hrecenter : ∀ c μ Γ U r m H w,
      MMatchData.MatchingHypotheses c μ Γ U r m H w →
      ∀ ε : ℝ, 0 < ε → ∃ (H' : SourceDiskData) (w' : ℂ)
        (A : Aut unitDisk) (B : ℕ → Aut unitDisk),
        MMatchData.MatchingHypotheses c μ Γ U r m H' w' ∧
        0 < ‖toPlaneMap A 0‖ ∧ ‖toPlaneMap A 0‖ < ε ∧
        TendstoLocallyUniformlyOn (fun n => toPlaneMap (B n)) (toPlaneMap A⁻¹)
          (freeFilter U) unitDisk ∧
        (∀ᶠ n in freeFilter U, H'.q n = H.q n) ∧
        (∀ᶠ n in freeFilter U, ∀ i, EqOn (sourceImage c r H n i)
          (sourceImage c r H' n i ∘ toPlaneMap (B n)) unitDisk)) :
    source_matching_pair_type := by
  classical
  intro c μ Γ U r m H w hh
  let _ : (freeFilter U).NeBot := U.1.neBot
  obtain ⟨G₀, hlim, hw, hsmall⟩ := happroach c μ Γ U r m H w hh
  refine ⟨G₀, ?_⟩
  by_contra hno
  have hnot : ¬ ∃ (a b : ℕ → ℕ) (ρ : ℝ) (u : ℂ),
      (∀ᶠ n in freeFilter U, a n < b n ∧ b n < H.q n) ∧
      0 < ρ ∧ ρ < 1 ∧ ‖u‖ = 1 ∧
      let D := ball (0 : ℂ) ρ
      let G := fun z => G₀ (u * z)
      HolomorphicOn D G ∧ InjOn G D ∧ G 0 = w ∧
      TendstoLocallyUniformlyOn (fun n => sourceImage c r H n (a n)) G (freeFilter U) D ∧
      TendstoLocallyUniformlyOn (fun n => sourceImage c r H n (b n)) G (freeFilter U) D := by
    rintro ⟨a, b, ρ, u, hab, hρ, hρ1, hu, htail⟩
    exact hno ⟨a, b, ρ, u, hlim, hw, hab, hρ, hρ1, hu, htail⟩
  obtain ⟨_, _, _, _, _, _, η, hη, hgap⟩ :=
    center_fixing_obstruction_of_no_matching_pair hh hlim hw hsmall hnot
  let C := connectedComponentIn (MRegular.regularLocus U r μ) w
  have hC : IsOpen C := (isOpen_regularLocus U r μ).connectedComponentIn
  have hwC : w ∈ C := mem_connectedComponentIn (matching_terminal_mem_regularLocus hh hlim hw)
  have hG₀ := (terminal_limit_regular hh hlim).1
  have hpre : G₀ ⁻¹' C ∈ 𝓝 0 := (hG₀.2 _ unitDisk_zero).continuousAt.preimage_mem_nhds
    (hC.mem_nhds (hw.symm ▸ hwC))
  obtain ⟨R, hR, hRC⟩ := Metric.mem_nhds_iff.mp hpre
  let ε := min (R / 5) (min (η / 5) 1)
  have hε : 0 < ε := lt_min (by positivity) (lt_min (by positivity) zero_lt_one)
  obtain ⟨H', w', A, B, hh', hp0, hpε, hB, hq, hmap⟩ := hrecenter c μ Γ U r m H w hh ε hε
  let p := toPlaneMap A 0
  have hp1 : ‖p‖ < 1 := hpε.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨G', hlim', hw', hsmall'⟩ := happroach c μ Γ U r m H' w' hh'
  have hG' := (terminal_limit_regular hh' hlim').1
  have hG'cont : ContinuousOn G' unitDisk :=
    fun z hz => (hG'.2 z hz).continuousAt.continuousWithinAt
  have hG₀comp : EqOn G' (G₀ ∘ toPlaneMap A) unitDisk := by
    have hA := (Aut.biholomorphicPair isOpen_ball A⁻¹).1
    have hConv := locally_uniform_comp isOpen_ball isOpen_ball hlim' hB hG'cont
      (fun z hz => (hA.2 z hz).continuousAt.continuousWithinAt) (Aut.mapsTo A⁻¹)
    have hsame : TendstoLocallyUniformlyOn (fun n => sourceImage c r H n 0)
        (G' ∘ toPlaneMap A⁻¹) (freeFilter U) unitDisk :=
      hConv.congr_inseparable (hmap.mono fun n hn z hz => Inseparable.of_eq ((hn 0 hz).symm))
    intro z hz
    have he := tendsto_nhds_unique (hsame.tendsto_at (Aut.mapsTo A hz))
      (hlim.tendsto_at (Aut.mapsTo A hz))
    simpa only [Function.comp_apply, ← Aut.mul_apply _ _ hz, inv_mul_cancel,
      Aut.one_apply hz] using he
  obtain ⟨k, V, hmatch, hV, hdispl⟩ := hsmall' (ENNReal.ofReal (2 * Real.artanh ‖p‖))
    (ENNReal.ofReal_pos.mpr (mul_pos (by norm_num) (Real.artanh_pos ⟨hp0, hp1⟩)))
  let S := A * V * A⁻¹
  obtain ⟨hmove, hS0⟩ := conjugated_lift_center_bound (A := A) hp0 hp1 hdispl
  have hnorm : ‖toPlaneMap S 0‖ < 5 * ‖p‖ := by
    change ‖toPlaneMap S 0‖ < 3 * ‖p‖ + 2 * ‖p‖ at hS0
    linarith
  have hdistR : ‖toPlaneMap S 0‖ < R := hnorm.trans (by
    have hpR := hpε.trans_le (min_le_left _ _)
    linarith)
  have hcomp : connectedComponentIn (MRegular.regularLocus U r μ)
      (G₀ (toPlaneMap S 0)) = C :=
    (connectedComponentIn_eq (hRC (mem_ball_zero_iff.mpr hdistR))).symm
  have hM := matching_lift_of_recentered_limit hG'cont hG₀comp hB hq hmap hmatch hcomp
  have hfix : toPlaneMap S 0 = 0 := by
    by_contra hne
    have hle := hgap _ _ hM (norm_pos_iff.mpr hne)
    have hpη := hpε.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have hS : S ≠ 1 := by
    intro he
    apply hV
    have h := congrArg (fun T : Aut unitDisk => A⁻¹ * T * A) he
    simpa [S, mul_assoc] using h
  have hhalf := (center_fixing_rotation_and_doubled_limit hh hlim hw hM hfix).1.resolve_left hS
  change dist (toPlaneMap S p) p < 2 * ‖p‖ at hmove
  rw [hhalf (Aut.mapsTo A unitDisk_zero), dist_eq_norm] at hmove
  change ‖-p - p‖ < 2 * ‖p‖ at hmove
  rw [show -p - p = -(2 * p) by ring, norm_neg, norm_mul, Complex.norm_ofNat] at hmove
  exact (lt_irrefl _ hmove)

/-- Möbius coordinate changes at converging interior disk marks converge
locally uniformly on the disk. -/
private theorem diskPhi_tendstoLocallyUniformlyOn
    {l : Filter ℕ} {a : ℕ → ℂ} {p : ℂ}
    (ha : Tendsto a l (𝓝 p)) (hp : p ∈ unitDisk) :
    TendstoLocallyUniformlyOn (fun n => DiskPhi (a n)) (DiskPhi p) l unitDisk := by
  apply isOpen_ball.tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr
  intro z hz
  have ha' := ha.comp (tendsto_fst : Tendsto Prod.fst (l ×ˢ 𝓝 z) l)
  have hz' : Tendsto (fun t : ℕ × ℂ => t.2) (l ×ˢ 𝓝 z) (𝓝 z) := tendsto_snd
  have hD : Tendsto (fun t : ℕ × ℂ => 1 - star (a t.1) * t.2)
      (l ×ˢ 𝓝 z) (𝓝 (1 - star p * z)) :=
    tendsto_const_nhds.sub (ha'.star.mul hz')
  have hd := _root_.D12Complex.DiskAutomorphisms.denominator_ne_zero p hp z hz
  have hf : Tendsto (fun t : ℕ × ℂ => DiskPhi (a t.1) t.2) (l ×ˢ 𝓝 z) (𝓝 (DiskPhi p z)) :=
    (hz'.sub ha').div hD hd
  have hg : Tendsto (fun t : ℕ × ℂ => DiskPhi p t.2) (l ×ˢ 𝓝 z) (𝓝 (DiskPhi p z)) :=
    ((_root_.D12Complex.DiskAutomorphisms.phi_biholomorphicPair p hp).1.2 z hz).continuousAt.tendsto.comp
      tendsto_snd
  exact (hg.prodMk_nhds hf).mono_right (nhds_le_uniformity _)

/-- The terminal mark of a recentered history is the old terminal limit
evaluated at the limiting source coordinate. -/
theorem recenteredSourceDisk_terminal_tendsto
    {c : ℂ} {μ : ℂ → ℂ} {Γ : Set ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ}
    {m : ℕ} {H : SourceDiskData} {w p : ℂ} {G₀ : ℂ → ℂ} {a : ℕ → ℂ}
    (hh : MMatchData.MatchingHypotheses c μ Γ U r m H w)
    (hlim : TendstoLocallyUniformlyOn (fun n => sourceImage c r H n 0)
      G₀ (freeFilter U) unitDisk)
    (hp : p ∈ unitDisk) (ha : Tendsto a (freeFilter U) (𝓝 p)) :
    Tendsto (fun n => lagPoint c ((recenteredSourceDisk c H a).x n) (H.q n) 0 / (r n : ℂ))
      (freeFilter U) (𝓝 (G₀ p)) := by
  have hcont : ContinuousAt G₀ p := ((terminal_limit_regular hh hlim).1.2 p hp).continuousAt
  have h := (locally_uniform_eval (D := unitDisk) isOpen_ball hlim hp hcont).comp
    (tendsto_id.prodMk ha)
  change Tendsto (fun n => sourceImage c r H n 0 (a n)) (freeFilter U) (𝓝 (G₀ p)) at h
  refine h.congr' ?_
  filter_upwards [hh.1.2.2.2.1] with n hn
  change _ = (Exp.f c)^[H.q n - 0] ((recenteredSourceDisk c H a).x n) / (r n : ℂ)
  rw [recenteredSourceDisk_mark (hn.2.2 _ le_rfl)]
  rfl

open private inv_hasDerivAt_zero from MathGenome.Internal.ComplexAnalysis.D12Complex.Ch06.SchwarzPick

/-- On a sufficiently small disk, recentering preserves all matching
hypotheses once the new source marks have the required uniform Lebesgue property. -/
theorem recenteredSourceDisk_matchingHypotheses
    {c : ℂ} {μ : ℂ → ℂ} {Γ : Set ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ}
    {m : ℕ} {H : SourceDiskData} {w : ℂ} {G₀ : ℂ → ℂ}
    (hh : MMatchData.MatchingHypotheses c μ Γ U r m H w)
    (hlim : TendstoLocallyUniformlyOn (fun n => sourceImage c r H n 0)
      G₀ (freeFilter U) unitDisk)
    (hw : G₀ 0 = w) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p ∈ ball (0 : ℂ) ε, ∀ a : ℕ → ℂ,
      Tendsto a (freeFilter U) (𝓝 p) →
      MMatchData.UniformUnitLebesgueSource μ (recenteredSourceDisk c H a).x →
      MMatchData.MatchingHypotheses c μ Γ U r m (recenteredSourceDisk c H a) (G₀ p) := by
  let l := freeFilter U
  let _ : l.NeBot := U.1.neBot
  obtain ⟨hhol, hd⟩ := terminal_limit_regular hh hlim
  have hcont : ContinuousOn G₀ unitDisk := fun z hz =>
    (hhol.2 z hz).continuousAt.continuousWithinAt
  have hval : ∀ᶠ z in 𝓝 (0 : ℂ), G₀ z ≠ 0 :=
    (hhol.2 0 unitDisk_zero).continuousAt.tendsto.eventually_ne (hw ▸ hh.2.2.1)
  have hdiff : DifferentiableOn ℂ G₀ unitDisk := fun z hz => (hhol.2 z hz).differentiableWithinAt
  have hdc := (hdiff.analyticAt (isOpen_ball.mem_nhds unitDisk_zero)).deriv.continuousAt
  have hdz : ∀ᶠ z in 𝓝 (0 : ℂ), deriv G₀ z ≠ 0 := hdc.tendsto.eventually_ne hd
  obtain ⟨τ, δ, hτ, hδ, hlower⟩ := matching_sourceImage_recenter_lower_bound hh hlim
  obtain ⟨ε, hε, hsmall⟩ :=
    Metric.mem_nhds_iff.mp (hval.and (hdz.and
      (inter_mem (ball_mem_nhds (0 : ℂ) zero_lt_one) (ball_mem_nhds 0 hτ))))
  refine ⟨ε, hε, ?_⟩
  intro p hp a ha hLeb
  obtain ⟨hpval, hpder, hpD, hpτ⟩ := hsmall hp
  let H' := recenteredSourceDisk c H a
  have hmov := ha.eventually (isOpen_ball.mem_nhds hpD)
  have hcharts : ∀ᶠ n in l, 1 ≤ H'.q n ∧ PuzzleAdmissible c Γ (H'.x n) (H'.q n) m ∧
      ∀ i ≤ H'.q n, IsLagRiemannPair c Γ (H'.x n) (H'.q n) m i (H'.chart n i) (H'.invChart n i) := by
    filter_upwards [hh.1.2.2.2.1, hmov] with n hn ha'
    obtain ⟨_, hP, hχ, _⟩ := recenteredSourceDisk_charts hn.2.1 hn.2.2 ha'
    exact ⟨hn.1, hP, hχ⟩
  have hInvEq (b : ℂ) : DiskPhiInv b = DiskPhi (-b) := by
    funext z
    simp [DiskPhiInv, DiskPhi]
  have hInv : TendstoLocallyUniformlyOn (fun n => DiskPhiInv (a n)) (DiskPhiInv p) l unitDisk := by
    simpa only [hInvEq] using diskPhi_tendstoLocallyUniformlyOn ha.neg
      (mem_ball_zero_iff.mpr (by simpa only [norm_neg] using mem_ball_zero_iff.mp hpD))
  have hpair := _root_.D12Complex.DiskAutomorphisms.phi_biholomorphicPair p hpD
  let G := G₀ ∘ DiskPhiInv p
  have hG : TendstoLocallyUniformlyOn (fun n => sourceImage c r H' n 0) G l unitDisk := by
    have h := locally_uniform_comp isOpen_ball isOpen_ball hlim hInv hcont
      (fun z hz => (hpair.2.1.2 z hz).continuousAt.continuousWithinAt) hpair.2.2.2.1
    apply h.congr_inseparable
    filter_upwards [hh.1.2.2.2.1, hmov] with n hn ha' z hz
    apply Inseparable.of_eq
    have hχ := (recenteredSourceDisk_charts hn.2.1 hn.2.2 ha').2.2.2 hz
    exact congrArg (fun x => (Exp.f c)^[H.q n - 0] x / (r n : ℂ)) hχ.symm
  have hInv0 : DiskPhiInv p 0 = p := by simp [DiskPhiInv]
  have hGval : G 0 ≠ 0 := by simpa only [G, Function.comp_apply, hInv0] using hpval
  have hpGap : 1 - star p * p ≠ 0 :=
    _root_.D12Complex.DiskAutomorphisms.denominator_ne_zero p hpD p hpD
  have hGder : deriv G 0 ≠ 0 := by
    have hpG : HasDerivAt G₀ (deriv G₀ p) (DiskPhiInv p 0) :=
      hInv0.symm ▸ (hhol.2 p hpD).hasDerivAt
    exact (((hpG.comp 0 (inv_hasDerivAt_zero p)).deriv).trans_ne (mul_ne_zero hpder hpGap))
  have hwidth := relativeWidth_asymp_of_terminal_limit hh.1.2.1 hh.1.1.2 hh.1.2.2.1
    hcharts hG hGval hGder
  have hWpos : ∀ᶠ n in l, 0 < CWidthDef.relativeWidth c Γ (H'.x n) (H.q n) m (H.q n) := by
    obtain ⟨C, hC, hCw⟩ := hwidth.2
    exact hCw.mono fun n hn => pos_of_mul_pos_right (zero_lt_one.trans_le hn) hC.le
  have hy := recenteredSourceDisk_terminal_tendsto hh hlim hpD ha
  have hasymp : Limits.Asymp l (fun n => ‖lagPoint c (H'.x n) (H.q n) 0‖) r := by
    let d := ‖G₀ p‖
    have hd : 0 < d := norm_pos_iff.mpr hpval
    have h := hy.norm.eventually (Ioo_mem_nhds (show d / 2 < d by linarith)
      (show d < 2 * d by linarith))
    refine ⟨⟨2 * d, by positivity, ?_⟩, ⟨2 / d, by positivity, ?_⟩⟩
    · filter_upwards [h] with n hn
      have hr := hh.1.2.2.1.1 n
      have hu := hn.2
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le] at hu
      exact (div_le_iff₀ hr).mp hu.le
    · filter_upwards [h] with n hn
      have hr := hh.1.2.2.1.1 n
      have hlo := hn.1
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le] at hlo
      have hlo' := (le_div_iff₀ hr).mp hlo.le
      calc
        r n ≤ (2 * ‖lagPoint c (H'.x n) (H.q n) 0‖) / d :=
          (le_div_iff₀ hd).mpr (by linarith)
        _ = _ := by ring
  obtain ⟨K, hK, hK0, hmarks⟩ := hLeb.1
  obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn ⟨_, hmarks 0⟩ continuous_norm.continuousOn
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr (fun he => hK0 (he ▸ hx))
  have hrlow : ∀ᶠ n in l, r n < 1 :=
    hh.1.2.2.1.2.eventually (Iio_mem_nhds zero_lt_one)
  have hlag : ∃ d : ℝ, 0 < d ∧ ∀ᶠ n in l,
      ∀ i, 1 ≤ i → i ≤ H.q n → d * r n ≤ ‖lagPoint c (H'.x n) (H.q n) i‖ := by
    refine ⟨min δ ‖x‖, lt_min hδ hx0, ?_⟩
    filter_upwards [hlower, hrlow, ha.eventually (isOpen_ball.mem_nhds hpτ),
      hh.1.2.2.2.1] with n hn hrn hnτ hchart i hi hiq
    rcases lt_or_eq_of_le hiq with hlt | rfl
    · have hg := hn i hi hlt (a n) (ball_subset_closedBall hnτ)
      -- The chart evaluates to the new mark at each admissible index.
      have hn' := hh.1.2.2.1.1 n
      change δ ≤ ‖lagPoint c (H.chart n (H.q n) (a n)) (H.q n) i / (r n : ℂ)‖ at hg
      rw [← recenteredSourceDisk_mark (p := a) (hchart.2.2 _ le_rfl)] at hg
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hn'.le] at hg
      exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hn'.le).trans ((le_div_iff₀ hn').mp hg)
    · rw [show lagPoint c (H'.x n) (H.q n) (H.q n) = H'.x n by
        simp only [CPuzzleDef.lagPoint, Nat.sub_self, Function.iterate_zero, id_eq]]
      have h := mul_le_mul (min_le_right δ ‖x‖) hrn.le (hh.1.2.2.1.1 n).le (norm_nonneg x)
      have hxle : ‖x‖ ≤ ‖H'.x n‖ := hmin (hmarks n)
      exact (by simpa only [mul_one] using h : min δ ‖x‖ * r n ≤ ‖x‖).trans hxle
  exact ⟨⟨hh.1.1, hh.1.2.1, hh.1.2.2.1, hcharts, hasymp, hlag, hwidth⟩,
    recenteredSourceDisk_widthTailStable hh hpD ha hWpos, hpval, hy, hLeb⟩

/-- To use recentering it suffices to construct nearby admissible histories
with the explicit recentered charts. -/
theorem source_matching_pair_of_admissible_recenterings
    (happroach : source_matching_approach_type)
    (hrecenter : ∀ c μ Γ U r m H w,
      MMatchData.MatchingHypotheses c μ Γ U r m H w →
      ∀ ε : ℝ, 0 < ε → ∃ (p w' : ℂ) (a : ℕ → ℂ),
        p ∈ unitDisk ∧ 0 < ‖p‖ ∧ ‖p‖ < ε ∧
        (∀ n, a n ∈ unitDisk) ∧ Tendsto a (freeFilter U) (𝓝 p) ∧
        MMatchData.MatchingHypotheses c μ Γ U r m (recenteredSourceDisk c H a) w') :
    source_matching_pair_type := by
  apply source_matching_pair_of_recentered_histories happroach
  intro c μ Γ U r m H w hh ε hε
  obtain ⟨p, w', a, hp, hp0, hpε, ha, halim, hh'⟩ := hrecenter c μ Γ U r m H w hh ε hε
  let P := _root_.D12Complex.DiskAutomorphisms.phi_biholomorphicPair p hp
  let A : Aut unitDisk := (Aut.ofPair P)⁻¹
  let B (n : ℕ) : Aut unitDisk :=
    Aut.ofPair (_root_.D12Complex.DiskAutomorphisms.phi_biholomorphicPair (a n) (ha n))
  have hA0 : toPlaneMap A 0 = p := by
    exact (Aut.toPlaneMap_apply_of_mem A unitDisk_zero).trans
      ((Aut.ofPair_inv_apply P ⟨0, unitDisk_zero⟩).trans (by simp [DiskPhiInv]))
  have hAinv : EqOn (toPlaneMap A⁻¹) (DiskPhi p) unitDisk := fun z hz =>
    (Aut.toPlaneMap_apply_of_mem A⁻¹ hz).trans (by
      change ((Aut.ofPair P)⁻¹⁻¹ ⟨z, hz⟩ : ℂ) = DiskPhi p z
      rw [inv_inv]
      exact Aut.ofPair_apply P ⟨z, hz⟩)
  have hB (n : ℕ) : EqOn (toPlaneMap (B n)) (DiskPhi (a n)) unitDisk := fun z hz =>
    (Aut.toPlaneMap_apply_of_mem (B n) hz).trans
      (Aut.ofPair_apply (_root_.D12Complex.DiskAutomorphisms.phi_biholomorphicPair (a n) (ha n)) ⟨z, hz⟩)
  have hcoord : TendstoLocallyUniformlyOn (fun n => toPlaneMap (B n)) (toPlaneMap A⁻¹)
      (freeFilter U) unitDisk := by
    have h := (diskPhi_tendstoLocallyUniformlyOn halim hp).congr_right hAinv.symm
    exact h.congr_inseparable (Eventually.of_forall fun n z hz => Inseparable.of_eq ((hB n hz).symm))
  refine ⟨recenteredSourceDisk c H a, w', A, B, hh', hA0.symm ▸ hp0, hA0.symm ▸ hpε,
    hcoord, Eventually.of_forall fun _ => rfl, ?_⟩
  filter_upwards [hh.1.2.2.2.1] with n hn i z hz
  have h := recenteredSourceDisk_sourceImage (r := r) hn.2.1 hn.2.2 (ha n) i hz
  exact h.trans (congrArg (sourceImage c r (recenteredSourceDisk c H a) n i) (hB n hz).symm)

/-- Selecting uniformly Lebesgue marks in arbitrarily small displaced
source coordinates suffices to discharge the half-turn obstruction. -/
theorem source_matching_pair_of_uniform_source_recenterings
    (happroach : source_matching_approach_type)
    (hselect : ∀ c μ Γ U r m H w,
      MMatchData.MatchingHypotheses c μ Γ U r m H w →
      Tendsto (fun n => deriv (H.chart n (H.q n)) 0) (freeFilter U) (𝓝 0) →
      ∀ ε : ℝ, 0 < ε → ∃ (p : ℂ) (a : ℕ → ℂ),
        0 < ‖p‖ ∧ ‖p‖ < ε ∧ (∀ n, a n ∈ unitDisk) ∧
        Tendsto a (freeFilter U) (𝓝 p) ∧
        MMatchData.UniformUnitLebesgueSource μ (recenteredSourceDisk c H a).x) :
    source_matching_pair_type := by
  apply source_matching_pair_of_admissible_recenterings happroach
  intro c μ Γ U r m H w hh ε hε
  obtain ⟨G₀, hlim, hw, _⟩ := happroach c μ Γ U r m H w hh
  obtain ⟨σ, hσ, hgeom⟩ := recenteredSourceDisk_matchingHypotheses hh hlim hw
  let t := min ε (min σ 1)
  have ht : 0 < t := lt_min hε (lt_min hσ zero_lt_one)
  obtain ⟨p, a, hp0, hpt, ha, hlim_a, hLeb⟩ :=
    hselect c μ Γ U r m H w hh (matching_source_chart_deriv_tendsto_zero hh hlim) t ht
  have hpD : p ∈ unitDisk :=
    mem_ball_zero_iff.mpr (hpt.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have hpσ : p ∈ ball (0 : ℂ) σ :=
    mem_ball_zero_iff.mpr (hpt.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  exact ⟨p, G₀ p, a, hpD, hp0, hpt.trans_le (min_le_left _ _), ha, hlim_a,
    hgeom p hpσ a hlim_a hLeb⟩

/-- The matching-pair derivation from the center-fixing restriction and the
local univalence of the terminal limit. -/
theorem source_matching_pair_of_center_rigidity
    (happroach : source_matching_approach_type)
    (hrigidity : MMatchLifts.source_matching_lifts_type) :
    source_matching_pair_type := by
  intro c μ Γ U r m H w hh
  let _ : (freeFilter U).NeBot := inferInstanceAs U.1.toFilter.NeBot
  obtain ⟨G₀, hlim, hw, hsmall⟩ := happroach c μ Γ U r m H w hh
  obtain ⟨G₁, hlim₁, _, hrig, _⟩ := hrigidity c μ Γ U r m H w hh
  have huniq {F : ℂ → ℂ} (hF : TendstoLocallyUniformlyOn
      (fun n => sourceImage c r H n 0) F (freeFilter U) unitDisk) : EqOn G₀ F unitDisk :=
    fun _ hz => tendsto_nhds_unique (hlim.tendsto_at hz) (hF.tendsto_at hz)
  have hfix {k T} (hM : IsMatchingLift c μ U r H w G₀ k T)
      (hz : toPlaneMap T 0 = 0) : T = 1 := by
    have hcomp : EqOn (G₀ ∘ toPlaneMap T) (G₁ ∘ toPlaneMap T) unitDisk :=
      fun z hm => huniq hlim₁ (Aut.mapsTo T hm)
    have hM₁ : IsMatchingLift c μ U r H w G₁ k T := by
      refine ⟨hM.1, hM.2.1, ?_, ?_⟩
      · exact hM.2.2.1.congr_right hcomp
      · simpa only [← hcomp unitDisk_zero] using hM.2.2.2
    exact (hrig k T hM₁ hz).2
  obtain hclose | ⟨k, T, hM, hne, hz⟩ := positive_center_approach_or_center_fixing hsmall
  · obtain ⟨a, b, ρ, u, hab, hρ, hρ1, hu, htail⟩ :=
      matching_pair_of_positive_norm_approach hh hlim hw hclose
    exact ⟨G₀, a, b, ρ, u, hlim, hw, hab, hρ, hρ1, hu, htail⟩
  · exact (hne (hfix hM hz)).elim

/-- The matching stage closes from the approach and the two effective-time
results, using the local doubled identity limit at a center-fixing lift. -/
theorem source_matching_pair_of_effective_time_laws
    (happroach : source_matching_approach_type)
    (hsum : MTimeSum.sum_mem_effectiveTimes_type)
    (hidentity : M153.countability_and_exclusion_of_identity_limits_type) :
    source_matching_pair_type := by
  intro c μ Γ U r m H w hh
  obtain ⟨G₀, hlim, hw, hsmall⟩ := happroach c μ Γ U r m H w hh
  obtain hclose | ⟨k, T, hM, hne, hz⟩ := positive_center_approach_or_center_fixing hsmall
  · obtain ⟨a, b, ρ, u, hab, hρ, hρ1, hu, htail⟩ :=
      matching_pair_of_positive_norm_approach hh hlim hw hclose
    exact ⟨G₀, a, b, ρ, u, hlim, hw, hab, hρ, hρ1, hu, htail⟩
  · have hreg := hh.1.1
    have hscale := hh.1.2.2.1
    have hdouble : (fun n => k n + k n) ∈ Scales.effectiveTimes c U r := by
      simpa only [Fin.sum_univ_two] using
        hsum c μ U r hreg hscale 2 (fun _ => k) (fun _ => hM.1)
    have hpos : ∀ᶠ n in freeFilter U, 1 ≤ k n + k n :=
      (center_fixing_matching_lag_eventually_pos hh hlim hM hne hz).mono
        fun n hn => Nat.le_add_right_of_le hn
    obtain ⟨δ, hδ, hlimit⟩ := doubled_center_fixing_lag_converges_to_identity hh hlim hw hM hz
    exact ((hidentity c μ U r hreg hscale).2.2 _ w δ hdouble hpos hδ hlimit).elim

private theorem complex_open_set_compl_frontier
    {V : Set ℂ} (hV : IsOpen V) (hne : V.Nonempty) (hcount : (frontier V).Countable) :
    (frontier V)ᶜ = V := by
  have hpath : IsPathConnected (frontier V)ᶜ :=
    hcount.isPathConnected_compl_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num)
  have hconn := hpath.isConnected.isPreconnected
  have hcover : (frontier V)ᶜ ⊆ V ∪ (closure V)ᶜ := by
    rw [compl_frontier_eq_union_interior, hV.interior_eq, interior_compl]
  have hdis : (frontier V)ᶜ ∩ (V ∩ (closure V)ᶜ) = ∅ := by
    exact Set.eq_empty_iff_forall_notMem.mpr fun _ hz => hz.2.2 (subset_closure hz.2.1)
  have hnofrontier : V ⊆ (frontier V)ᶜ := fun z hz hfront =>
    (hV.frontier_eq ▸ hfront).2 hz
  refine Subset.antisymm ?_ hnofrontier
  rcases isPreconnected_iff_subset_of_disjoint.mp hconn _ _ hV isClosed_closure.isOpen_compl
    hcover hdis with h | h
  · exact h
  · obtain ⟨z, hz⟩ := hne
    exact (h (hnofrontier hz) (subset_closure hz)).elim

/-- An effective time cannot converge to the identity near a point in
the closure of its distinguished singular-complement component. -/
theorem no_identity_limit_at_singular_complement_closure
    {c : ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ} {k : ℕ → ℕ}
    (hc : c ≠ 0) (hrec : Exp.Recurs c) (hr : Scales.IsScale U r)
    (hk : k ∈ Scales.effectiveTimes c U r)
    (hpos : ∀ᶠ n in freeFilter U, 1 ≤ k n)
    {w : ℂ} (hw : w ∈ closure (MSingularSet.singularComplementComponent c U r k))
    {ρ : ℝ} (hρ : 0 < ρ) :
    ¬ Limits.HolomorphicConvergesOn (freeFilter U) (fun _ => ball w ρ)
      (ball w ρ) (Scales.rescaledIterate c r k) id := by
  obtain ⟨δ, hδ, hcut⟩ := (mem_effectiveTimes_iff_eventually_le_cutoffTime c U r k hrec hr).mp hk
  obtain ⟨z, hz, hdist⟩ := Metric.mem_closure_iff.mp hw ρ hρ
  exact no_identity_limit_on_singular_complement c U r δ k k w ρ hc hrec hr hδ hρ hcut
    (hpos.mono fun _ hn => ⟨hn, le_rfl⟩) ⟨z, by simpa [mem_ball, dist_comm] using hdist, hz⟩

/-- A countable frontier at the time being tested suffices for the
identity exclusion, by the loop argument on the component at zero. -/
theorem no_identity_limit_of_countable_singular_frontier
    {c : ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ} {k : ℕ → ℕ}
    (hc : c ≠ 0) (hrec : Exp.Recurs c) (hr : Scales.IsScale U r)
    (hk : k ∈ Scales.effectiveTimes c U r)
    (hpos : ∀ᶠ n in freeFilter U, 1 ≤ k n)
    (hcount : (frontier (MSingularSet.singularComplementComponent c U r k)).Countable)
    {w : ℂ} {ρ : ℝ} (hρ : 0 < ρ) :
    ¬ Limits.HolomorphicConvergesOn (freeFilter U) (fun _ => ball w ρ)
      (ball w ρ) (Scales.rescaledIterate c r k) id := by
  obtain ⟨δ, hδ, hcut⟩ := (mem_effectiveTimes_iff_eventually_le_cutoffTime c U r k hrec hr).mp hk
  let Ω := MSingularSet.singularComplementComponent c U r k
  have hΩ : IsOpen Ω := (isClosed_singularSet c U r k).isOpen_compl.connectedComponentIn
  have h0 : (0 : ℂ) ∈ Ω := mem_connectedComponentIn fun h =>
    (Set.disjoint_left.mp (singularSet_disjoint_ball c U r k δ hrec hr hδ hcut)
      h) (mem_ball_self hδ)
  have hΩdense : Dense Ω := by
    rw [← complex_open_set_compl_frontier hΩ ⟨0, h0⟩ hcount]
    exact hcount.dense_compl ℝ
  exact no_identity_limit_at_singular_complement_closure hc hrec hr hk hpos (hΩdense w) hρ

/-- At a nonidentity center-fixing lift, effectiveness of the double
forces the terminal mark outside the closure of the component at zero. -/
theorem matching_half_turn_avoids_doubled_singular_complement_closure
    {c : ℂ} {μ : ℂ → ℂ} {Γ : Set ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ}
    {m : ℕ} {H : SourceDiskData} {w : ℂ} {G₀ : ℂ → ℂ}
    (hh : MMatchData.MatchingHypotheses c μ Γ U r m H w)
    (hlim : TendstoLocallyUniformlyOn (fun n => sourceImage c r H n 0)
      G₀ (freeFilter U) unitDisk)
    (hw : G₀ 0 = w)
    {k : ℕ → ℕ} {T : Aut unitDisk}
    (hM : IsMatchingLift c μ U r H w G₀ k T) (hT : T ≠ 1) (hz : toPlaneMap T 0 = 0)
    (hdouble : (fun n => k n + k n) ∈ Scales.effectiveTimes c U r) :
    w ∉ closure (MSingularSet.singularComplementComponent c U r (fun n => k n + k n)) := by
  intro hclosed
  have hpos : ∀ᶠ n in freeFilter U, 1 ≤ k n + k n :=
    (center_fixing_matching_lag_eventually_pos hh hlim hM hT hz).mono
      fun _ hn => Nat.le_add_right_of_le hn
  obtain ⟨δ, hδ, hlimit⟩ := doubled_center_fixing_lag_converges_to_identity hh hlim hw hM hz
  exact no_identity_limit_at_singular_complement_closure hh.1.1.1.1 hh.1.1.2 hh.1.2.2.1
    hdouble hpos hclosed hδ hlimit

private theorem orbit_minimum_attained (c : ℂ) {N : ℕ} (hN : 1 ≤ N) :
    ∃ p : ℕ, 1 ≤ p ∧ p ≤ N ∧ (Exp.b c N).toReal = ‖Exp.a c p‖ := by
  obtain ⟨p, hp, heq⟩ := Finset.exists_mem_eq_inf (Finset.Icc 1 N)
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN⟩⟩ (fun p => ENNReal.ofReal ‖Exp.a c p‖)
  have heq' : Exp.b c N = ENNReal.ofReal ‖Exp.a c p‖ := by
    simpa only [Exp.b] using heq
  exact ⟨p, (Finset.mem_Icc.mp hp).1, (Finset.mem_Icc.mp hp).2,
    by rw [heq', ENNReal.toReal_ofReal (norm_nonneg _)]⟩

/-- The two estimates preceding the doubling step in Proposition 14.1
already bound the change in the orbit minimum under doubling. -/
theorem orbit_minimum_doubling_of_disk_separation
    {c : ℂ} {κ A : ℝ} (hκ : 0 < κ)
    (hstep : ∀ p : ℕ, 2 ≤ p → (Exp.b c (p - 1)).toReal ≤ A * (Exp.b c p).toReal)
    (hsep : ∀ (N j : ℕ), 1 ≤ j → j ≤ N →
      Disjoint ((Exp.f c)^[j] '' ball 0 (κ * (Exp.b c N).toReal))
        (ball 0 (κ * (Exp.b c N).toReal))) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      (Exp.b c N).toReal ≤ C * (Exp.b c (2 * N)).toReal := by
  let C := max 1 (max A (A / κ))
  have hC : 1 ≤ C := le_max_left _ _
  refine ⟨C, zero_lt_one.trans_le hC, ?_⟩
  intro N hN
  obtain ⟨p, hp, hpN, heqp⟩ := orbit_minimum_attained c (show 1 ≤ 2 * N by omega)
  have hnormbound {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) :
      (Exp.b c j).toReal ≤ ‖Exp.a c i‖ := by
    have he : Exp.b c j ≤ ENNReal.ofReal ‖Exp.a c i‖ :=
      Finset.inf_le (Finset.mem_Icc.mpr ⟨hi, hij⟩)
    simpa using ENNReal.toReal_mono ENNReal.ofReal_ne_top he
  have hsame : (Exp.b c p).toReal = (Exp.b c (2 * N)).toReal := by
    apply le_antisymm
    · rw [heqp]
      exact hnormbound hp le_rfl
    · exact ENNReal.toReal_mono (b_finite c hp).ne (b_antitone c hpN)
  have enlarge {x : ℝ} (hx : x ≤ C) :
      x * (Exp.b c (2 * N)).toReal ≤ C * (Exp.b c (2 * N)).toReal :=
    mul_le_mul_of_nonneg_right hx ENNReal.toReal_nonneg
  by_cases hshort : p ≤ N
  · exact ((hnormbound hp hshort).trans_eq heqp.symm).trans (by
      simpa only [one_mul] using enlarge hC)
  have hlong : 2 ≤ p := by omega
  obtain ⟨l, hl, hlp, heql⟩ := orbit_minimum_attained c (show 1 ≤ p - 1 by omega)
  have hprev : ‖Exp.a c l‖ ≤ A * (Exp.b c (2 * N)).toReal := by
    rw [← heql, ← hsame]
    exact hstep p hlong
  by_cases hlN : l ≤ N
  · exact (hnormbound hl hlN).trans (hprev.trans (enlarge ((le_max_left _ _).trans (le_max_right _ _))))
  let d := p - l
  have hd : 1 ≤ d := by omega
  have hdN : d ≤ N := by omega
  have hmon : (Exp.b c N).toReal ≤ (Exp.b c d).toReal :=
    ENNReal.toReal_mono (b_finite c hd).ne (b_antitone c hdN)
  have hap : ‖Exp.a c p‖ ≤ ‖Exp.a c l‖ := by
    rw [← heqp, ← heql]
    exact ENNReal.toReal_mono (b_finite c (show 0 < p - 1 by omega)).ne
      (b_antitone c (show p - 1 ≤ 2 * N by omega))
  have hav : κ * (Exp.b c d).toReal ≤ ‖Exp.a c l‖ := by
    by_contra! h
    have hlball : Exp.a c l ∈ ball (0 : ℂ) (κ * (Exp.b c d).toReal) :=
      mem_ball_zero_iff.mpr h
    have heqp' : (Exp.f c)^[d] (Exp.a c l) = Exp.a c p := by
      change (Exp.f c)^[d] ((Exp.f c)^[l] 0) = (Exp.f c)^[p] 0
      rw [← Function.iterate_add_apply, show d + l = p by omega]
    exact (Set.disjoint_left.mp (hsep d d hd le_rfl)) ⟨_, hlball, heqp'⟩
      (mem_ball_zero_iff.mpr (hap.trans_lt h))
  calc
    (Exp.b c N).toReal ≤ (Exp.b c d).toReal := hmon
    _ ≤ (A / κ) * (Exp.b c (2 * N)).toReal := by
      calc
        (Exp.b c d).toReal ≤ ‖Exp.a c l‖ / κ :=
          (le_div_iff₀ hκ).mpr (by simpa only [mul_comm] using hav)
        _ ≤ (A * (Exp.b c (2 * N)).toReal) / κ := div_le_div_of_nonneg_right hprev hκ.le
        _ = (A / κ) * (Exp.b c (2 * N)).toReal := by ring
    _ ≤ C * (Exp.b c (2 * N)).toReal := enlarge ((le_max_right _ _).trans (le_max_right _ _))

private theorem doubled_effective_of_orbit_minimum_bound
    {c : ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ} {k : ℕ → ℕ} {C : ℝ}
    (hC : 0 < C)
    (hbound : ∀ N : ℕ, 1 ≤ N → (Exp.b c N).toReal ≤ C * (Exp.b c (2 * N)).toReal)
    (hk : k ∈ Scales.effectiveTimes c U r) (hpos : ∀ᶠ n in freeFilter U, 1 ≤ k n) :
    (fun n => k n + k n) ∈ Scales.effectiveTimes c U r := by
  obtain ⟨δ, hδ, hcut⟩ := hk
  refine ⟨δ / C, div_pos hδ hC, ?_⟩
  filter_upwards [hcut, hpos] with n hn hp
  have hn' := (ENNReal.ofReal_le_iff_le_toReal (b_finite c hp).ne).mp hn
  apply (ENNReal.ofReal_le_iff_le_toReal (b_finite c (show 0 < k n + k n by omega)).ne).2
  rw [← two_mul]
  calc
    δ / C * r n = (δ * r n) / C := by ring
    _ ≤ (Exp.b c (2 * k n)).toReal :=
      (div_le_iff₀ hC).mpr (by simpa only [mul_comm C] using hn'.trans (hbound (k n) hp))


/-- With the frozen approach alone, a failure of matching requires a positive
effective lag whose double leaves the effective range or has an uncountable
frontier for the distinguished singular complement. -/
theorem source_matching_pair_or_doubled_lag_obstruction
    (happroach : source_matching_approach_type) :
    source_matching_pair_type ∨
      ∃ c μ Γ U r m H w k,
        MMatchData.MatchingHypotheses c μ Γ U r m H w ∧
        k ∈ Scales.effectiveTimes c U r ∧
        (∀ᶠ n in freeFilter U, 1 ≤ k n ∧ k n < H.q n) ∧
        ((fun n => k n + k n) ∉ Scales.effectiveTimes c U r ∨
          ¬ (frontier (MSingularSet.singularComplementComponent c U r
            (fun n => k n + k n))).Countable) := by
  classical
  by_cases hpair : source_matching_pair_type
  · exact Or.inl hpair
  · right
    by_contra hbad
    apply hpair
    intro c μ Γ U r m H w hh
    obtain ⟨G₀, hlim, hw, hsmall⟩ := happroach c μ Γ U r m H w hh
    obtain hclose | ⟨k, T, hM, hne, hz⟩ := positive_center_approach_or_center_fixing hsmall
    · obtain ⟨a, b, ρ, u, hab, hρ, hρ1, hu, htail⟩ :=
        matching_pair_of_positive_norm_approach hh hlim hw hclose
      exact ⟨G₀, a, b, ρ, u, hlim, hw, hab, hρ, hρ1, hu, htail⟩
    · exfalso
      have hpos := center_fixing_matching_lag_eventually_pos hh hlim hM hne hz
      have hbefore : ∀ᶠ n in freeFilter U, 1 ≤ k n ∧ k n < H.q n := hpos.and hM.2.1
      have hgood : ¬ (((fun n => k n + k n) ∉ Scales.effectiveTimes c U r) ∨
          ¬ (frontier (MSingularSet.singularComplementComponent c U r
            (fun n => k n + k n))).Countable) :=
        fun hbadLag => hbad ⟨c, μ, Γ, U, r, m, H, w, k, hh, hM.1, hbefore, hbadLag⟩
      have heff := not_not.mp (fun hn => hgood (Or.inl hn))
      have hcount := not_not.mp (fun hn => hgood (Or.inr hn))
      have hpos' : ∀ᶠ n in freeFilter U, 1 ≤ k n + k n :=
        hpos.mono fun n hn => Nat.le_add_right_of_le hn
      obtain ⟨ρ, hρ, hlim₂⟩ := doubled_center_fixing_lag_converges_to_identity hh hlim hw hM hz
      exact no_identity_limit_of_countable_singular_frontier hh.1.1.1.1 hh.1.1.2 hh.1.2.2.1
        heff hpos' hcount hρ hlim₂

/-- The matching stage needs only the nearest-return comparison and
frontier countability at the doubled effective lag. -/
theorem source_matching_pair_of_return_comparison_and_countable_frontiers
    (happroach : source_matching_approach_type)
    (hdoubling : MDoubling.closest_return_doubling_type)
    (hfrontiers : ∀ c μ U r k, MRegime.MRegime c μ → Scales.IsScale U r →
      k ∈ Scales.effectiveTimes c U r → (∀ᶠ n in freeFilter U, 1 ≤ k n) →
      (frontier (MSingularSet.singularComplementComponent c U r k)).Countable) :
    source_matching_pair_type := by
  obtain hpair | ⟨c, μ, Γ, U, r, m, H, w, k, hh, hk, hpos, hbad⟩ :=
    source_matching_pair_or_doubled_lag_obstruction happroach
  · exact hpair
  · exfalso
    obtain ⟨C, _, _, hC, _, _, hbound⟩ := hdoubling c μ hh.1.1
    have heff := doubled_effective_of_orbit_minimum_bound hC
      (fun _ hN => (hbound _ hN).2.1) hk (hpos.mono fun _ h => h.1)
    have hpos' : ∀ᶠ n in freeFilter U, 1 ≤ k n + k n :=
      hpos.mono fun n h => Nat.le_add_right_of_le h.1
    have hcount := hfrontiers c μ U r _ hh.1.1 hh.1.2.2.1 heff hpos'
    exact hbad.elim (fun h => h heff) (fun h => h hcount)

/-- The existing rigidity of the center excludes the lone half-turn. -/
theorem source_matching_pair_conditional
    (happroach : source_matching_approach_type) : source_matching_pair_type :=
  source_matching_pair_of_center_rigidity happroach YeChenExp.source_matching_lifts

end YeChenExp

theorem _root_.«YeChenExp».«source_matching_pair» : _root_.«Specs».«YeChenExp».«MMatchPair».«source_matching_pair_type» :=
  @_root_.«YeChenExp».«source_matching_pair_conditional» (@_root_.«YeChenExp».«source_matching_approach»)

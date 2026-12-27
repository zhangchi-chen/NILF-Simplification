import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.TermReverse
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtSecants
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.BaseTransport
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.JuliaExist
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtOrder
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.TermNoidentity
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.OpOpposite
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtEarlier
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtMarked
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.OpOpposite
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtEarlier
open Filter Set Metric MeasureTheory
open scoped Topology

noncomputable section

namespace YeChenII

open DiskSpec RatdefsSpec CoefficientSpec RtIdentityDataSpec FieldsSpec
open RtSecantsSpec (Data)
open D12Complex.Mobius (mobiusMap)

/-- The marked configuration for a hypothetical local identity return. -/
private theorem selectIdentityReturnData
    {d : ℕ} {hd : 2 ≤ d} {f : Rat d} {μ : SphereCoefficient univ}
    {l : Filter ℕ} [l.NeBot] (hl : l ≤ atTop)
    {U : ℕ → Set ℂ} {Y : ℕ → ℂ → S} {h : ℕ → ℕ}
    {V : Set ℂ} {ν : PlaneCoefficient V}
    (hyp : LocalIdentityReturn hd f μ l U Y h V ν) :
    ∃ (s : Data) (u : LimitSpec.FreeUltrafilter) (ω : ℂ → ℂ) (tol : ℕ → ℝ) (zlim v X : ℂ) (C : ℝ),
      s.l = LimitSpec.freeFilter u ∧ s.Valid ∧
      NormalizedJuliaField s.degree_ge s.f μ ∧
      zlim ∈ disk s.center s.radius ∧
      ContinuousOn ω (disk s.center s.radius) ∧
      (∀ z ∈ disk s.center s.radius, ‖ω z‖ = 1) ∧
      Tendsto s.z₀ s.l (𝓝 zlim) ∧ Tendsto tol s.l (𝓝 0) ∧
      (∀ᶠ n in s.l,
        IsIdentityReturnCenter s.f μ (s.Y n) ω (tol n) s.center s.radius (s.z₀ n) ∧
        IntegrableOn (planeSphereBeltramiPull (s.Y n) μ) (disk s.center s.radius) planeArea) ∧
      ‖v‖ = 1 ∧ Tendsto (fun n => s.d n / (‖s.d n‖ : ℂ)) s.l (𝓝 v) ∧
      (∀ᶠ n in s.l, 0 < s.rho n ∧
        ‖deriv (finiteChart ∘ mobiusMap s.coord ∘ s.Y n) (s.z₀ n)‖ ≤ C) ∧
      Tendsto s.rho s.l (𝓝 0) ∧
      Tendsto (fun n => finiteChart (mobiusMap s.coord (s.Y n (s.z₀ n)))) s.l (𝓝 X) := by
  obtain ⟨c, r, hr, hV⟩ := hyp.2.1
  let R := r / 2
  have hR : 0 < R := half_pos hr
  have hD : IsIdentityReturnDisk V c R :=
    ⟨hR, hV ▸ closedBall_subset_ball (half_lt_self hr)⟩
  obtain ⟨⟨R', hR', hpref⟩, hder⟩ := identityReturnPrefixes hd f μ l U Y h V ν c R hyp hD
  obtain ⟨ω, z₀, tol, hω, hunit, _, htol, hmark⟩ :=
    identityReturnGoodCenters hd f μ l U Y h V ν c R hl hyp hD
  have hz : ∀ᶠ n in l, z₀ n ∈ disk c (R / 2) ∧ ¬ DynSpec.IsPeriodic f (Y n (z₀ n)) :=
    hmark.mono fun _ hn => ⟨hn.2.1.1, hn.2.1.2.2.2.1⟩
  obtain ⟨p, hmin, heps, hrho⟩ := identityReturnMinimum hd f μ l U Y h V ν c R z₀ hyp hD hz hder
  let d₀ (n : ℕ) := identityReturnDisplacement f (U n) (Y n) (z₀ n) (p n)
  obtain ⟨V₀, hV₀⟩ := Ultrafilter.exists_le l
  let u : LimitSpec.FreeUltrafilter := ⟨V₀, hV₀.trans hl⟩
  obtain ⟨l', zlim, xlim, v, hl'ne, hle, hzlim, hv, hzt, hxt, hvt⟩ :=
    identityReturnSelect V₀.toFilter c R z₀ d₀ (fun n => Y n (z₀ n))
      (by
        filter_upwards [hV₀ hz, hV₀ hmin] with n hn hm
        exact ⟨hn.1, norm_pos_iff.mp hm.2.1⟩)
  have hl' : l' ≤ l := hle.trans hV₀
  have hprefixZero : ∀ᶠ n in l', z₀ n ∈ disk c (R / 2) ∧
      PlaneSphereUnivalentOn (disk c R) (Y n) ∧
      Disjoint (Y n '' disk c R) (DegreeDefsSpec.criticalSet univ f.val) := by
    filter_upwards [hl' hz, hl' hpref] with n hn hp
    have hsub : disk c R ⊆ disk c R' := ball_subset_ball hR'.le
    have hp₀ := hp.2.2 0 (hyp.2.2.2.2.2.1 n)
    change PlaneSphereUnivalentOn _ (id ∘ Y n) ∧ Disjoint ((id ∘ Y n) '' _) _ at hp₀
    simp only [Function.id_comp] at hp₀
    exact ⟨hn.1, ⟨⟨isOpen_ball, fun z hz => hp₀.1.1.2 z (hsub hz)⟩,
      hp₀.1.2.mono hsub⟩, hp₀.2.mono_left (image_mono hsub)⟩
  obtain ⟨pole, A, C, hpole, _, hA, hAp, hX, hC⟩ :=
    identityReturnPhysicalChart hd f l' Y z₀ c R xlim hR hxt hprefixZero
  let s : Data := ⟨d, hd, f, l', U, Y, h, p, c, R, hR, z₀, pole, hpole, A, hA, hAp⟩
  have hsmall : disk c R ⊆ V := ball_subset_closedBall.trans hD.2
  have hlim : zlim ∈ disk c R := closedBall_subset_ball (half_lt_self hR) hzlim
  refine ⟨s, u, ω, tol, zlim, v, finiteChart (mobiusMap A xlim), C, V₀.unique hle hl'ne, ?_,
    hyp.1, hlim, hω.mono hsmall, fun z hz => hunit z (hsmall hz), hzt,
    htol.mono_left hl', hl' (hmark.mono fun _ hn => ⟨hn.2.1, hn.2.2⟩),
    hv, hvt, ?_, hrho.mono_left hl', hX⟩
  · refine ⟨?_, heps.mono_left hl'⟩
    filter_upwards [hl' hpref, hl' hmin, hl' hz] with n hp hm hn
    have hsub : disk c R ⊆ disk c R' := ball_subset_ball hR'.le
    refine ⟨hn.1, hyp.2.2.1 n, hm.1, ⟨disk c R', closedBall_subset_ball hR', hp.1, hp.2.1.1⟩,
      ?_, hm.2.1, hm.2.2.1⟩
    intro j hj
    obtain ⟨huni, homit⟩ := hp.2.2 j hj
    refine ⟨⟨⟨isOpen_ball, fun z hz => huni.1.2 z (hsub hz)⟩, huni.2.mono hsub⟩, ?_⟩
    exact fun he => (Set.disjoint_left.mp homit) (image_mono hsub he) hpole
  · filter_upwards [hl' hmin, hC] with n hn hc
    exact ⟨hn.2.2.2.2.1, hc⟩

open private existsDiagonal from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtCylWindows

/-- The uniform interval of offsets produces opposite infinitesimal steps
in the rotated affine chart. -/
private theorem reverseOffsetsImpossible
    (opposite : OpOppositeSpec.oppositeTranslationsImpossible_type)
    {d : ℕ} {hd : 2 ≤ d} {f : Rat d} {μ : SphereCoefficient univ}
    (hμ : FieldsSpec.NormalizedJuliaField hd f μ)
    {l : Filter ℕ} (hl : l ≤ atTop) {x ell : ℕ → ℂ} {v : ℂ} (hv : ‖v‖ = 1)
    (hrev : FlowLocalSpec.LocalTranslations l (fun _ => f.val) x ell v 1)
    (hchart : ∀ c : ℂ, ∃ ν : UnitPhase,
      (∀ᶠ n in l, PlaneSphereUnivalentOn (disk c (1 / 2))
        (fun z => sphereFinite (x n + ell n * (v * z)))) ∧
      CoefficientTendstoLocallyL1 l (fun _ => disk c (1 / 2))
        (fun n => planeSphereBeltramiPull (fun z => sphereFinite (x n + ell n * (v * z))) μ)
        (disk c (1 / 2)) (fun _ => (ν : ℂ))) : False := by
  obtain ⟨c, j, l', hl', hl'ne, ht, happrox⟩ := hrev
  let c' := c / v
  let D := disk c' (1 / 2)
  let P (n : ℕ) (z : ℂ) := sphereFinite (x n + ell n * (v * z))
  have hv₀ : v ≠ 0 := by
    intro h
    simp [h] at hv
  have hc : v * c' = c := by dsimp [c']; field_simp
  have hrot (z : ℂ) : ‖v * z - c‖ = ‖z - c'‖ := by
    rw [← hc, ← mul_sub, norm_mul, hv, one_mul]
  obtain ⟨ν, huni, hfield⟩ := hchart c'
  -- Choose the tolerance on the squared scale required by both offsets.
  let δ (m : ℕ) : ℝ := 1 / ((m : ℝ) + 1)
  have hδ (m : ℕ) : 0 < δ m := by dsimp [δ]; positivity
  obtain ⟨idx, hidx, hα⟩ := existsDiagonal (tendsto_id.mono_left (hl'.trans hl))
    (fun m => happrox ((δ m)^2) (pow_pos (hδ m) 2))
  let a (n : ℕ) := δ (idx n)
  have ha (n : ℕ) : 0 < a n := hδ (idx n)
  have haLim : Tendsto a l' (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hidx
  have haSmall (e : ℝ) (he : 0 < e) : ∀ᶠ n in l', a n < e :=
    (Metric.tendsto_nhds.mp haLim e he).mono fun n hn => by
      simpa [Real.dist_eq, abs_of_pos (ha n)] using hn
  have hsign (n : ℕ) (hn : a n < 1) : |a n| < 2 ∧ |-a n| < 2 := by
    simpa [abs_of_pos (ha n)] using (show a n < 2 ∧ a n < 2 by constructor <;> linarith)
  let jm n := j n (-a n)
  let jp n := j n (a n)
  apply opposite hd f μ l' D P ν jm jp a a
  refine ⟨hl'ne, hμ, ⟨c', 1/2, by norm_num, rfl⟩, ?_, ?_, haLim, haLim, ?_⟩
  · filter_upwards [hl' huni, ht, haSmall 1 zero_lt_one] with n hu htime hn
    exact ⟨hu, htime.2 _ (hsign n hn).2, htime.2 _ (hsign n hn).1, ha n, ha n⟩
  · refine ⟨fun K hk hK => hl' (hfield.1 K hk hK), fun K hk hK => ?_⟩
    obtain ⟨hi, hi', hlim⟩ := hfield.2 K hk hK
    exact ⟨hi, hl' hi', hlim.mono_left hl'⟩
  · intro K hk hK e he
    obtain ⟨b, hb, hmargin⟩ := hk.exists_thickening_subset_open (show IsOpen D from isOpen_ball) hK
    filter_upwards [hα, haSmall 1 zero_lt_one, haSmall e he, haSmall (b / 2) (half_pos hb)]
      with n hn hn₁ hne hnb
    have hpower (s : ℝ) (hs : |s| = a n) :
        RtOppDataSpec.ChartPowerNearTranslation f (j n s) D (P n) K (s : ℂ) (e * a n) := by
      refine ⟨hK, fun z hz => ?_⟩
      have hz' : v * z ∈ closedBall c 1 := by
        rw [mem_closedBall, dist_eq_norm, hrot]
        exact (show ‖z - c'‖ < 1 / 2 by
          simpa only [dist_eq_norm] using mem_ball.mp (hK hz)).le.trans (by norm_num)
      obtain ⟨w, hw, herr⟩ := hn s (by rw [hs]; linarith) (v * z) hz'
      change ‖w - v * z - (s : ℂ) * v‖ < (a n)^2 at herr
      let w' := w / v
      have hww : v * w' = w := by dsimp [w']; field_simp
      have hnorm : ‖w' - z - (s : ℂ)‖ = ‖w - v * z - (s : ℂ) * v‖ := by
        calc
          _ = ‖v * (w' - z - (s : ℂ))‖ := by rw [norm_mul, hv, one_mul]
          _ = _ := by rw [mul_sub, mul_sub, hww, mul_comm v (s : ℂ)]
      have hdist : ‖w' - z‖ ≤ ‖w' - z - (s : ℂ)‖ + a n := by
        simpa only [Complex.norm_real, Real.norm_eq_abs, hs, sub_add_cancel] using
          norm_add_le (w' - z - (s : ℂ)) (s : ℂ)
      refine ⟨w', ?_, ?_, ?_⟩
      · refine hmargin (mem_thickening_iff.mpr ⟨z, hz, ?_⟩)
        rw [dist_eq_norm]
        have hsquare : (a n)^2 ≤ a n := by nlinarith [mul_nonneg (ha n).le (sub_nonneg.mpr hn₁.le)]
        rw [hnorm] at hdist
        linarith
      · change f.val^[j n s] (sphereFinite (x n + ell n * (v * z))) =
          sphereFinite (x n + ell n * (v * w'))
        simpa only [hww] using hw
      · rw [hnorm]
        exact herr.le.trans (by rw [pow_two]; exact mul_le_mul_of_nonneg_right hne.le (ha n).le)
    constructor
    · simpa [jm] using hpower (-a n) (by simp [abs_of_pos (ha n)])
    · exact hpower (a n) (abs_of_pos (ha n))

open private univalent_deriv_ne from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Koebe

/-- First-order normalization of bounded-scale restrictions of univalent
maps. The denominator is the exact complex derivative at the marked point. -/
private theorem normalizedTransition {l : Filter ℕ} {F : ℕ → ℂ → ℂ}
    {z : ℕ → ℂ} {s : ℕ → ℝ} {R : ℝ} (hR : 0 < R)
    (hpos : ∀ᶠ n in l, 0 < s n) (hzero : Tendsto s l (𝓝 0))
    (hf : ∀ᶠ n in l, UnivalentOn (disk (z n) R) (F n)) :
    CompactConvergenceSpec.HolomorphicConvergence (M := .plane) (N := .plane) l
      (fun n => (fun u : ℂ => z n + (s n : ℂ) * u) ⁻¹' disk (z n) R)
      (fun n u => (F n (z n + (s n : ℂ) * u) - F n (z n)) /
        ((s n : ℂ) * deriv (F n) (z n))) univ id := by
  obtain ⟨C, hC, hquot⟩ := koebeHalfDiskQuotients
  have hsmall (e : ℝ) (he : 0 < e) : ∀ᶠ n in l, s n < e :=
    (Metric.tendsto_nhds.mp hzero e he).mono fun _ hn => by
      rw [Real.dist_eq, sub_zero] at hn
      exact (le_abs_self _).trans_lt hn
  have hbound (K : Set ℂ) (hK : IsCompact K) :
      ∃ L > (0 : ℝ), ∀ u ∈ K, ‖u‖ ≤ L := by
    obtain ⟨b, hb⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
    exact ⟨max b 1, lt_of_lt_of_le zero_lt_one (le_max_right ..),
      fun u hu => (by simpa using mem_closedBall.mp (hb hu) : ‖u‖ ≤ b).trans (le_max_left ..)⟩
  refine ⟨isOpen_univ, ?_, ?_, ?_⟩
  · filter_upwards [hf] with n hn
    have ha : Continuous (fun u : ℂ => z n + (s n : ℂ) * u) := by fun_prop
    refine ⟨isOpen_ball.preimage ha, fun u hu => ?_⟩
    exact (((hn.1.2 _ hu).comp u (by fun_prop)).sub_const _).div_const _
  · intro K hK _
    obtain ⟨L, hL, hb⟩ := hbound K hK
    filter_upwards [hpos, hsmall (R / L) (div_pos hR hL)] with n hn hsn u hu
    change dist (z n + (s n : ℂ) * u) (z n) < R
    rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn]
    exact (mul_le_mul_of_nonneg_left (hb u hu) hn.le).trans_lt ((lt_div_iff₀ hL).mp hsn)
  · intro K hK _ e he
    obtain ⟨L, hL, hb⟩ := hbound K hK
    have hδ : 0 < e * R / (C * L ^ 2) := by positivity
    filter_upwards [hf, hpos, hsmall (R / 2 / L) (by positivity), hsmall _ hδ] with n hn hs hsR hse u hu
    let w := z n + (s n : ℂ) * u
    let a := deriv (F n) (z n)
    have ha : a ≠ 0 := univalent_deriv_ne hR hn (mem_ball_self hR)
    have hs₀ : (s n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
    have hw : w - z n = (s n : ℂ) * u := add_sub_cancel_left ..
    have hnorm : ‖w - z n‖ = s n * ‖u‖ := by
      rw [hw, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
    have hwball : w ∈ closedBall (z n) (R / 2) := by
      rw [mem_closedBall, dist_eq_norm, hnorm]
      exact (mul_le_mul_of_nonneg_left (hb u hu) hs.le).trans
        ((lt_div_iff₀ hL).mp hsR).le
    by_cases h : u = 0
    · change dist _ u < e
      simpa [h] using he
    have hne : w ≠ z n := by
      intro hh
      rw [hh, sub_self] at hw
      exact (mul_ne_zero hs₀ h) hw.symm
    have hrat := (hquot (F n) (z n) R hR hn w hwball _
      (mem_closedBall_self (half_pos hR).le)).2 hne
    change ‖((F n w - F n (z n)) / (w - z n)) / a - 1‖ ≤
      C * (‖w - z n‖ / R) at hrat
    have heq : (F n w - F n (z n)) / ((s n : ℂ) * a) - u =
        u * (((F n w - F n (z n)) / (w - z n)) / a - 1) := by
      rw [hw]
      field_simp
    change dist ((F n w - F n (z n)) / ((s n : ℂ) * a)) u < e
    rw [dist_eq_norm, heq, norm_mul]
    refine (mul_le_mul_of_nonneg_left hrat (norm_nonneg _)).trans_lt ?_
    rw [hnorm]
    have hL₀ := hb u hu
    have he' := (lt_div_iff₀ (show 0 < C * L ^ 2 by positivity)).mp hse
    calc
      ‖u‖ * (C * (s n * ‖u‖ / R)) = (s n * (C * ‖u‖ ^ 2)) / R := by ring
      _ ≤ (s n * (C * L ^ 2)) / R := by gcongr
      _ < e := (div_lt_iff₀ hR).2 he'


/-- A near-identity coordinate change preserves a small step to first order
when written in the matching normalized affine coordinates. -/
private theorem transferSmallStep {l : Filter ℕ} {A B : ℕ → Set ℂ}
    {T M H : ℕ → ℂ → ℂ} {η : ℕ → ℝ} {v : ℂ}
    (hη : Tendsto η l (𝓝 0)) (hpos : ∀ᶠ n in l, 0 < η n)
    (hT : LimitSpec.TendstoLocallyUniformlyOn l dist A T univ id)
    (hcover : ∀ L > 0, ∀ᶠ n in l, closedBall 0 L ⊆ T n '' (A n ∩ closedBall 0 (L + 1)))
    (hder : ∀ L > 0, ∀ e > 0, ∀ᶠ n in l,
      ∀ z ∈ closedBall 0 L, DifferentiableAt ℂ (T n) z ∧ ‖deriv (T n) z - 1‖ ≤ e)
    (hM : LimitSpec.TendstoLocallyUniformlyOn l dist B
      (fun n z => (M n z - z) / (η n : ℂ)) univ (fun _ => v))
    (D : ℕ → Set ℂ)
    (hMH : ∀ᶠ n in l, ∀ z ∈ A n ∩ B n, M n z ∈ A n →
      T n z ∈ D n ∧ H n (T n z) = T n (M n z)) :
    LimitSpec.TendstoLocallyUniformlyOn l dist D
      (fun n z => (H n z - z) / (η n : ℂ)) univ (fun _ => v) := by
  have step (L e : ℝ) (hL : 0 < L) (he : 0 < e) :
      ∀ᶠ n in l, ∀ u ∈ closedBall 0 L, u ∈ D n ∧
        dist ((H n u - u) / (η n : ℂ)) v < e := by
    let R := L + 2
    let δ := min 1 (e / (2 * (‖v‖ + 1)))
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hηsmall : ∀ᶠ n in l, η n < 1 / (‖v‖ + 1) :=
      (Metric.tendsto_nhds.mp hη (1 / (‖v‖ + 1)) (by positivity)).mono fun n hn => by
        rw [Real.dist_eq, sub_zero] at hn
        exact (le_abs_self _).trans_lt hn
    filter_upwards [hpos, hηsmall, hcover L hL, hT.1 _ (isCompact_closedBall 0 R) (subset_univ _),
      hder R (by dsimp [R]; positivity) δ hδ,
      hM.1 _ (isCompact_closedBall 0 R) (subset_univ _),
      hM.2 _ (isCompact_closedBall 0 R) (subset_univ _) (min 1 (e / 2)) (by positivity), hMH]
      with n hηn hηsn hCov hA hDn hB hstep hcomm u hu
    obtain ⟨z, ⟨hzA, hz₁⟩, hzu⟩ := hCov hu
    have hz : z ∈ closedBall 0 R := closedBall_subset_closedBall (by dsimp [R]; linarith only) hz₁
    have hnormη : ‖(η n : ℂ)‖ = η n := Complex.norm_of_nonneg hηn.le
    have hstepnorm : ‖(M n z - z) / (η n : ℂ)‖ ≤ ‖v‖ + 1 := by
      have h1 := (hstep z hz).trans_le (min_le_left ..)
      rw [dist_eq_norm] at h1
      calc
        _ ≤ ‖(M n z - z) / (η n : ℂ) - v‖ + ‖v‖ := norm_le_norm_sub_add _ _
        _ ≤ 1 + ‖v‖ := add_le_add h1.le le_rfl
        _ = ‖v‖ + 1 := add_comm ..
    have hdisp : ‖M n z - z‖ < 1 := by
      rw [norm_div, hnormη] at hstepnorm
      exact ((div_le_iff₀ hηn).mp hstepnorm).trans_lt
        (by simpa only [mul_comm] using (lt_div_iff₀ (by positivity : 0 < ‖v‖ + 1)).mp hηsn)
    have hMz : M n z ∈ closedBall 0 R := by
      rw [mem_closedBall, dist_zero_right] at hz₁ ⊢
      have htri := norm_le_norm_sub_add (M n z) z
      dsimp [R]
      exact htri.trans ((add_le_add hdisp.le hz₁).trans (by linarith only))
    have herr := (convex_closedBall (0 : ℂ) R).norm_image_sub_le_of_norm_deriv_le
      (f := T n - id) (fun w hw => (hDn w hw).1.sub differentiableAt_id)
      (fun w hw => by
        rw [deriv_sub (hDn w hw).1 differentiableAt_id, deriv_id]
        exact (hDn w hw).2) hz hMz
    change ‖(T n (M n z) - M n z) - (T n z - z)‖ ≤ δ * ‖M n z - z‖ at herr
    obtain ⟨hdom, hval⟩ := hcomm z ⟨hzA, hB hz⟩ (hA hMz)
    refine ⟨hzu ▸ hdom, ?_⟩
    rw [← hzu, hval, dist_eq_norm]
    have heq : (T n (M n z) - T n z) / (η n : ℂ) - v =
        ((T n (M n z) - M n z) - (T n z - z)) / (η n : ℂ) +
          ((M n z - z) / (η n : ℂ) - v) := by ring
    rw [heq]
    apply (norm_add_le _ _).trans_lt
    have h₁ : ‖((T n (M n z) - M n z) - (T n z - z)) / (η n : ℂ)‖ ≤ e / 2 := by
      rw [norm_div, hnormη]
      calc
        _ ≤ δ * ‖M n z - z‖ / η n := div_le_div_of_nonneg_right herr hηn.le
        _ = δ * ‖(M n z - z) / (η n : ℂ)‖ := by rw [norm_div, hnormη, mul_div_assoc]
        _ ≤ δ * (‖v‖ + 1) := mul_le_mul_of_nonneg_left hstepnorm hδ.le
        _ ≤ e / 2 := by
          have hδ' : δ ≤ e / 2 / (‖v‖ + 1) := by
            dsimp [δ]
            rw [div_div]
            exact min_le_right ..
          exact (le_div_iff₀ (by positivity : 0 < ‖v‖ + 1)).1 hδ'
    have h₂ := (hstep z hz).trans_le (min_le_right ..)
    rw [dist_eq_norm] at h₂
    exact (add_lt_add_of_le_of_lt h₁ h₂).trans_eq (add_halves e)
  have compactStep (K : Set ℂ) (hK : IsCompact K) (e : ℝ) (he : 0 < e) :
      ∀ᶠ n in l, ∀ z ∈ K, z ∈ D n ∧ dist ((H n z - z) / (η n : ℂ)) v < e := by
    obtain ⟨L, hL⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
    exact (step (max L 1) e (zero_lt_one.trans_le (le_max_right ..)) he).mono
      fun n hn z hz => hn z (closedBall_subset_closedBall (le_max_left ..) (hL hz))
  exact ⟨fun K hk _ => (compactStep K hk 1 zero_lt_one).mono fun _ hn z hz => (hn z hz).1,
    fun K hk _ e he => (compactStep K hk e he).mono fun _ hn z hz => (hn z hz).2⟩

open GermSpec (Holomorphic ComponentwiseNonconstant)
open CoefficientLawsSpec
open private mobiusHomeomorph from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Planar
open private mobius_conjugate_rat criticalUnderConjugacy conjugateJuliaField from
  MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtOrder
open CompactConvergenceSpec
open LimitSpec (chartInverse)

private theorem normalizedInverse {l : Filter ℕ} [l.NeBot] {A : ℕ → Set ℂ} {T : ℕ → ℂ → ℂ}
    (hT : HolomorphicConvergence (M := .plane) (N := .plane) l A T univ id)
    (hI : ∀ᶠ n in l, InjOn (T n) (A n)) :
    HolomorphicConvergence (M := .plane) (N := .plane) l
      (fun n => T n '' A n) (fun n => chartInverse (A n) (T n)) univ id := by
  have hid : InjOn (@id ℂ) univ := fun _ _ _ _ h => h
  have hinv : chartInverse (univ : Set ℂ) id = id :=
    funext fun z => hid.leftInvOn_invFunOn (mem_univ z)
  simpa only [image_id, hinv] using inverseOnCompacta hT hid hI

private theorem transitionCover {l : Filter ℕ} {A : ℕ → Set ℂ} {T : ℕ → ℂ → ℂ}
    (hI : HolomorphicConvergence (M := .plane) (N := .plane) l
      (fun n => T n '' A n) (fun n => chartInverse (A n) (T n)) univ id)
    (L : ℝ) :
    ∀ᶠ n in l, closedBall 0 L ⊆ T n '' (A n ∩ closedBall 0 (L + 1)) := by
  let K := closedBall (0 : ℂ) L
  filter_upwards [hI.2.2.1 K (isCompact_closedBall ..) (subset_univ _),
    hI.2.2.2 K (isCompact_closedBall ..) (subset_univ _) 1 zero_lt_one] with n hn hc z hz
  let w := chartInverse (A n) (T n) z
  have hw : w ∈ A n := Function.invFunOn_mem (hn hz)
  have hTw : T n w = z := Function.invFunOn_eq (hn hz)
  have hwz : dist w z < 1 := hc z hz
  exact ⟨w, ⟨hw, mem_closedBall.mpr <|
    (dist_triangle w z 0).trans (by linarith [mem_closedBall.mp hz])⟩, hTw⟩

private theorem transitionDerivative {l : Filter ℕ} [l.NeBot] {A : ℕ → Set ℂ}
    {T : ℕ → ℂ → ℂ}
    (hT : HolomorphicConvergence (M := .plane) (N := .plane) l A T univ id)
    (L e : ℝ) (he : 0 < e) :
    ∀ᶠ n in l, ∀ z ∈ closedBall 0 L, DifferentiableAt ℂ (T n) z ∧ ‖deriv (T n) z - 1‖ ≤ e := by
  have hder := coordinateDerivativeConvergence hT () () 1
  have heq (g : ℂ → ℂ) : GermSpec.coordinateMap (M := .plane) (N := .plane) () () g = g := rfl
  simp [heq, coordinateDomain, GermSpec.chart, iteratedDeriv_one, deriv_id'] at hder
  let K := closedBall (0 : ℂ) L
  filter_upwards [hT.2.1, hT.2.2.1 K (isCompact_closedBall ..) (subset_univ _),
    hder.2 K (isCompact_closedBall ..) (subset_univ _) e he] with n hn hsub hclose z hz
  exact ⟨hn.2 z (hsub hz), le_of_lt (by simpa only [dist_eq_norm] using hclose z hz)⟩

open BaseTransportSpec
open private componentwiseNonconstant_of_injOn from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.CompactConvergence
open private holomorphic_restrict from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs
open private univalent_nonconstant from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.BaseGood

private theorem coefficientPull_ae_congr_source {D : Set ℂ} {P Q : ℂ → S}
    (hD : IsOpen D) (h : EqOn P Q D) (μ : SphereCoefficient univ) :
    planeSphereBeltramiPull P μ =ᵐ[planeArea.restrict D] planeSphereBeltramiPull Q μ := by
  filter_upwards [ae_restrict_mem hD.measurableSet] with z hz
  have he := h hz
  have hd : deriv (finiteChart ∘ P) z = deriv (finiteChart ∘ Q) z :=
    Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨D, hD.mem_nhds hz, fun w hw => congrArg finiteChart (h hw)⟩)
  simp only [planeSphereBeltramiPull, CoefficientSpec.planeSphereBeltramiPull,
    CoefficientSpec.planeSphereBeltramiFactor, hd, he]
  rw [he]

private theorem transferZoomField {l : Filter ℕ} [l.NeBot] {A V : ℕ → Set ℂ}
    {Q P : ℕ → ℂ → S} {G : ℕ → ℂ → ℂ} {g : ℂ → ℂ} {κ κ' : ℂ}
    {μ : SphereCoefficient univ}
    (hμ : ∀ᵐ x ∂sphericalArea, ‖μ x‖ ≤ 1)
    (hQ : ∀ᶠ n in l, PlaneSphereUnivalentOn (A n) (Q n))
    (hL1 : CoefficientTendstoLocallyL1 l A (fun n => planeSphereBeltramiPull (Q n) μ)
      univ (fun _ => κ))
    (hG : HolomorphicConvergence (M := .plane) (N := .plane) l V G univ g)
    (hg : ComponentwiseNonconstant (univ : Set ℂ) g)
    (hκ' : CoefficientLawsSpec.coefficientPull (M := .plane) (N := .plane) g (fun _ => κ) =
      fun _ => κ')
    (hGInj : ∀ᶠ n in l, InjOn (G n) (V n))
    (hmaps : ∀ᶠ n in l, MapsTo (G n) (V n) (A n))
    (hlink : ∀ᶠ n in l, EqOn (Q n ∘ G n) (P n) (V n ∩ G n ⁻¹' A n)) :
    CoefficientTendstoLocallyL1 l (fun _ => univ)
      (fun n => planeSphereBeltramiPull (P n) μ) univ (fun _ => κ') := by
  classical
  let q (n : ℕ) := planeSphereBeltramiPull (Q n) μ
  let v (n : ℕ) : PlaneCoefficient univ :=
    if h : PlaneSphereUnivalentOn (A n) (Q n) then
      AEEqFun.mk ((A n).indicator (q n)) (by
        rw [Measure.restrict_univ, aestronglyMeasurable_indicator_iff h.1.1.measurableSet]
        obtain ⟨hm, ha⟩ := coefficientPull_measurable (M := .plane) (N := .sphere) h.1
        change AEStronglyMeasurable (CoefficientSpec.planeSphereBeltramiPull (Q n) μ)
          (planeArea.restrict (A n))
        rw [← coefficientPull_coordinates.2.1]
        exact ((μ.measurable.comp_aemeasurable hm).mul
          (by simpa only [CoefficientSpec.beltramiPullValue, one_mul] using ha)).aestronglyMeasurable)
    else 0
  let ν : PlaneCoefficient univ := AEEqFun.mk (fun _ => κ) aestronglyMeasurable_const
  have hν : (ν : ℂ → ℂ) =ᵐ[planeArea.restrict univ] fun _ => κ :=
    AEEqFun.coeFn_mk _ _
  have hv (n : ℕ) (hn : PlaneSphereUnivalentOn (A n) (Q n)) :
      (v n : ℂ → ℂ) =ᵐ[planeArea.restrict univ] (A n).indicator (q n) := by
    dsimp only [v]
    rw [dite_eq_left hn]
    exact AEEqFun.coeFn_mk _ _
  have hvA (n : ℕ) (hn : PlaneSphereUnivalentOn (A n) (Q n)) :
      (v n : ℂ → ℂ) =ᵐ[planeArea.restrict (A n)] q n := by
    have hh := ae_restrict_of_ae_restrict_of_subset (subset_univ (A n)) (hv n hn)
    filter_upwards [hh, ae_restrict_mem hn.1.1.measurableSet] with z hz hz'
    simpa [Set.indicator_of_mem hz'] using hz
  have hbound : ∀ᶠ n in l, ∀ᵐ z ∂planeArea.restrict univ, ‖v n z‖ ≤ 1 := by
    filter_upwards [hQ] with n hn
    have hnorm := (coefficientPull_norm (M := .plane) (N := .sphere) (V := univ)
      (μ : S → ℂ) hn.1 (univalent_nonconstant hn.1.1 hn.2) isOpen_univ (mapsTo_univ _ _)).2 1
      (ae_restrict_of_ae hμ)
    rw [coefficientPull_coordinates.2.1] at hnorm
    have hnorm' := (ae_restrict_iff' hn.1.1.measurableSet).mp hnorm
    filter_upwards [hv n hn, ae_restrict_of_ae hnorm'] with z hz hz'
    rw [hz]
    by_cases hmem : z ∈ A n
    · simpa [Set.indicator_of_mem hmem] using hz' hmem
    · simp [Set.indicator_of_notMem hmem]
  have hL1' : ModelCoefficientTendstoLocallyL1 (M := .plane) l (fun _ => univ) (fun n z => v n z) univ ν := by
    refine ⟨fun K hk hK => Eventually.of_forall fun _ => hK, fun K hk hK => ?_⟩
    obtain ⟨hi, hi', ht⟩ := hL1.2 K hk hK
    have hνK : (ν : ℂ → ℂ) =ᵐ[planeArea.restrict K] fun _ => κ := ae_restrict_of_ae_restrict_of_subset hK hν
    have hvK : ∀ᶠ n in l, (v n : ℂ → ℂ) =ᵐ[planeArea.restrict K] q n := by
      filter_upwards [hQ, hL1.1 K hk hK] with n hn hsub
      exact ae_restrict_of_ae_restrict_of_subset hsub (hvA n hn)
    refine ⟨hi.congr hνK.symm, ?_, ht.congr' ?_⟩
    · filter_upwards [hi', hvK] with n hin heq
      exact hin.congr heq.symm
    · filter_upwards [hvK] with n heq
      apply integral_congr_ae
      filter_upwards [heq, hνK] with z hz hνz
      rw [hz, hνz]
  have htransport := baseTransport (M := .plane) (N := .plane) v ν hG hg isOpen_univ
    (mapsTo_univ _ _) ⟨1, zero_le_one, hbound⟩ hL1'
  have hconst : CoefficientLawsSpec.coefficientPull (M := .plane) (N := .plane) g ν
      =ᵐ[planeArea.restrict univ] fun _ => κ' := by
    rw [← hκ']
    exact coefficientPull_ae (holomorphicLimit hG) hg isOpen_univ (mapsTo_univ _ _) hν
  refine ⟨fun K hk hK => Eventually.of_forall fun _ => hK, fun K hk hK => ?_⟩
  obtain ⟨hi, hi', ht⟩ := htransport.2 K hk hK
  have hcK : _ =ᵐ[planeArea.restrict K] fun _ => κ' := ae_restrict_of_ae_restrict_of_subset hK hconst
  have hpK : ∀ᶠ n in l, CoefficientLawsSpec.coefficientPull (M := .plane) (N := .plane) (G n) (v n)
      =ᵐ[planeArea.restrict K] planeSphereBeltramiPull (P n) μ := by
    filter_upwards [hG.2.1, hQ, hG.2.2.1 K hk hK, hlink, hmaps, hGInj] with n hgN hqN hsub hl hmapsN hinj
    have hgn : ComponentwiseNonconstant (V n) (G n) := by
      exact componentwiseNonconstant_of_injOn (M := .plane) (N := .plane) hgN.1 hinj
    have ha := coefficientPull_ae (M := .plane) (N := .plane) hgN hgn hqN.1.1 hmapsN (hvA n hqN)
    have hb := coefficientPull_comp (M := .plane) (N := .plane) (P := .sphere)
      (μ : S → ℂ) hgN hgn hqN.1 hmapsN
    have hb' : planeSphereBeltramiPull (Q n ∘ G n) μ =ᵐ[planeArea.restrict (V n)]
        CoefficientLawsSpec.coefficientPull (M := .plane) (N := .plane) (G n) (q n) := by
      rw [coefficientPull_coordinates.2.1, coefficientPull_coordinates.2.1] at hb
      exact hb
    have hpc := coefficientPull_ae_congr_source hgN.1
      (fun z hz => hl ⟨hz, hmapsN hz⟩) μ
    exact ae_restrict_of_ae_restrict_of_subset hsub (ha.trans (hb'.symm.trans hpc))
  refine ⟨hi.congr hcK, ?_, ht.congr' ?_⟩
  · filter_upwards [hi', hpK] with n hn hp
    exact hn.congr hp
  · filter_upwards [hpK] with n hn
    apply integral_congr_ae
    filter_upwards [hn, hcK] with z hz hcz
    exact congrArg norm (congrArg₂ Sub.sub hz hcz)

open private analytic_germ from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs

private theorem finiteAffineUnivalent (x ell : ℂ) (hell : ell ≠ 0)
    {W : Set ℂ} (hW : IsOpen W) :
    PlaneSphereUnivalentOn W (fun z => sphereFinite (x + ell * z)) := by
  refine ⟨(Germs.holomorphic_iff (M := .plane) (N := .sphere) W _).mpr
    ⟨hW, ?_⟩, ?_⟩
  · intro z hz
    have ha : AnalyticAt ℂ (fun z => x + ell * z) z := by fun_prop
    refine ⟨OnePoint.isOpenEmbedding_coe.continuous.continuousAt.comp ha.continuousAt, ?_⟩
    intro c e _ he
    cases c
    cases e with
    | finite => exact analytic_germ.mpr ha
    | reciprocal =>
      have hne : x + ell * z ≠ 0 := fun hh => he (congrArg sphereFinite hh)
      exact analytic_germ.mpr (ha.inv hne)
  · intro a ha b hb h
    exact mul_left_cancel₀ hell (add_left_cancel (D12Complex.sphereFinite_injective h))

/-- Precomposition of the inverse transition by a fixed rotation preserves
its holomorphic approximation on the rotated compact subsets. -/
private theorem rotateTransition {l : Filter ℕ} {A : ℕ → Set ℂ} {G : ℕ → ℂ → ℂ}
    (h : HolomorphicConvergence (M := .plane) (N := .plane) l A G univ id)
    (w : ℂ) :
    HolomorphicConvergence (M := .plane) (N := .plane) l
      (fun n => (fun z => w * z) ⁻¹' A n)
      (fun n z => G n (w * z)) univ (fun z => w * z) := by
  have hW : Continuous (fun z => w * z) := by fun_prop
  refine ⟨isOpen_univ, h.2.1.mono (fun n hn =>
    ⟨hn.1.preimage hW, fun z hz => (hn.2 _ hz).comp z (by fun_prop)⟩), ?_, ?_⟩
  · intro K hK _
    exact (h.2.2.1 _ (hK.image hW) (subset_univ _)).mono fun _ hn z hz =>
      hn (mem_image_of_mem _ hz)
  · intro K hK _ ε he
    exact (h.2.2.2 _ (hK.image hW) (subset_univ _) ε he).mono fun _ hn z hz =>
      hn _ (mem_image_of_mem _ hz)

private theorem affineFieldLimit {l : Filter ℕ} [l.NeBot] {A : ℕ → Set ℂ} {T : ℕ → ℂ → ℂ}
    {Q : ℕ → ℂ → S} {x ell : ℕ → ℂ} {μ β : SphereCoefficient univ}
    (e : S ≃ₜ S) (he : Holomorphic (M := .sphere) (N := .sphere) univ e.symm)
    (hβ : (β : S → ℂ) =ᵐ[sphericalArea] CoefficientLawsSpec.coefficientPull
      (M := .sphere) (N := .sphere) e.symm μ)
    (hμ : ∀ᵐ p ∂sphericalArea, ‖μ p‖ ≤ 1)
    (hI : HolomorphicConvergence (M := .plane) (N := .plane) l
      (fun n => T n '' A n) (fun n => chartInverse (A n) (T n)) univ id)
    (hq : ∀ᶠ n in l, PlaneSphereUnivalentOn (A n) (Q n))
    (hB : ∀ᶠ n in l, ∀ u ∈ A n, e (Q n u) = sphereFinite (x n + ell n * T n u))
    (hell : ∀ n, ell n ≠ 0)
    (κ : ℂ) (hκ : ‖κ‖ = 1)
    (hL : CoefficientTendstoLocallyL1 l A (fun n => planeSphereBeltramiPull (Q n) μ)
      univ (fun _ => κ)) (w : ℂ) (hw : ‖w‖ = 1) :
    ∃ τ : UnitPhase,
      CoefficientTendstoLocallyL1 l (fun _ => univ)
        (fun n => planeSphereBeltramiPull (fun z => sphereFinite (x n + ell n * (w * z))) β)
        univ (fun _ => (τ : ℂ)) := by
  let B (n : ℕ) (z : ℂ) := sphereFinite (x n + ell n * (w * z))
  let G (n : ℕ) (z : ℂ) := chartInverse (A n) (T n) (w * z)
  let V (n : ℕ) := (fun z : ℂ => w * z) ⁻¹' (T n '' A n)
  let κ' := CoefficientSpec.beltramiPullValue w κ
  have hw₀ : w ≠ 0 := fun h => by simp [h] at hw
  have hBuni (n : ℕ) : PlaneSphereUnivalentOn univ (B n) := by
    simpa only [B, mul_assoc] using finiteAffineUnivalent (x n) (ell n * w)
      (mul_ne_zero (hell n) hw₀) isOpen_univ
  have hG := rotateTransition hI w
  have hnon : ComponentwiseNonconstant (univ : Set ℂ) (fun z : ℂ => w * z) :=
    componentwiseNonconstant_of_injOn (M := .plane) (N := .plane) isOpen_univ
      (fun _ _ _ _ hh => mul_left_cancel₀ hw₀ hh)
  have hκeq : CoefficientLawsSpec.coefficientPull (M := .plane) (N := .plane)
      (fun z : ℂ => w * z) (fun _ => κ) = fun _ => κ' := by
    rw [coefficientPull_coordinates.1]
    funext z
    have hder : deriv (fun z : ℂ => w * z) z = w := by
      simp
    simp [CoefficientSpec.planeBeltramiPull, hder, κ']
  have hmaps (n : ℕ) : MapsTo (G n) (V n) (A n) :=
    fun z hz => Function.invFunOn_mem hz
  have hGinj (n : ℕ) : InjOn (G n) (V n) := by
    intro z hz y hy hyz
    apply mul_left_cancel₀ hw₀
    exact (Function.invFunOn_eq hz).symm.trans ((congrArg (T n) hyz).trans (Function.invFunOn_eq hy))
  have hlink : ∀ᶠ n in l, EqOn (Q n ∘ G n) (e.symm ∘ B n) (V n ∩ G n ⁻¹' A n) := by
    filter_upwards [hB] with n hn z hz
    apply e.injective
    change e (Q n (G n z)) = e (e.symm (B n z))
    rw [e.apply_symm_apply, hn _ hz.2]
    change sphereFinite (x n + ell n * T n (G n z)) = sphereFinite (x n + ell n * (w * z))
    have hright : T n (G n z) = w * z := Function.invFunOn_eq hz.1
    rw [hright]
  have hlimit := transferZoomField hμ hq hL hG hnon hκeq (Eventually.of_forall hGinj)
    (Eventually.of_forall hmaps) hlink
  have hphase : ‖κ'‖ = 1 := by
    simp [κ', CoefficientSpec.beltramiPullValue, hw, hκ]
  refine ⟨⟨κ', hphase⟩, hlimit.1, ?_⟩
  intro K hK hKu
  obtain ⟨hi, hi', ht⟩ := hlimit.2 K hK hKu
  have heq (n : ℕ) : planeSphereBeltramiPull (e.symm ∘ B n) μ
      =ᵐ[planeArea.restrict K] planeSphereBeltramiPull (B n) β := by
    have hBnc := univalent_nonconstant (hBuni n).1.1 (hBuni n).2
    have hleft := coefficientPull_comp (M := .plane) (N := .sphere) (P := .sphere)
      (μ : S → ℂ) (hBuni n).1 hBnc he (mapsTo_univ _ _)
    have hright := coefficientPull_ae (M := .plane) (N := .sphere) (V := univ)
      (hBuni n).1 hBnc isOpen_univ (mapsTo_univ _ _)
      (ae_restrict_of_ae hβ)
    rw [coefficientPull_coordinates.2.1, coefficientPull_coordinates.2.1] at hleft
    rw [coefficientPull_coordinates.2.1, coefficientPull_coordinates.2.1] at hright
    exact ae_restrict_of_ae_restrict_of_subset hKu (hleft.trans hright.symm)
  refine ⟨hi, hi'.mono (fun n hn => hn.congr (heq n)), ht.congr' ?_⟩
  refine Eventually.of_forall fun n => integral_congr_ae ?_
  filter_upwards [heq n] with z hz
  rw [hz]

open private finiteCoordinate_univalent from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtMarked
open private scale_bounds return_eq from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtSecants

open private exclude_along_free from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtEarlier
open private select_eventually from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtBalance

private theorem markedAffineConfiguration
    (opposite : OpOppositeSpec.oppositeTranslationsImpossible_type)
    (route : RtEarlierSpec.noEarlierIdentityReturn_type ∨ LatIndependentSpec.limitingTranslationsDependent_type)
    (s : Data) [s.l.NeBot] (u : LimitSpec.FreeUltrafilter) (hu : s.l = LimitSpec.freeFilter u) (hs : s.Valid)
    (μ : SphereCoefficient univ) (hμ : NormalizedJuliaField s.degree_ge s.f μ)
    (ω : ℂ → ℂ) (tol : ℕ → ℝ) (zlim v X : ℂ) (C : ℝ)
    (hz : zlim ∈ disk s.center s.radius)
    (hω : ContinuousOn ω (disk s.center s.radius))
    (hunit : ∀ z ∈ disk s.center s.radius, ‖ω z‖ = 1)
    (hzt : Tendsto s.z₀ s.l (𝓝 zlim)) (htol : Tendsto tol s.l (𝓝 0))
    (hmark : ∀ᶠ n in s.l,
      IsIdentityReturnCenter s.f μ (s.Y n) ω (tol n) s.center s.radius (s.z₀ n) ∧
      IntegrableOn (planeSphereBeltramiPull (s.Y n) μ) (disk s.center s.radius) planeArea)
    (hv : ‖v‖ = 1)
    (hvt : Tendsto (fun n => s.d n / (‖s.d n‖ : ℂ)) s.l (𝓝 v))
    (hC : ∀ᶠ n in s.l, 0 < s.rho n ∧
      ‖deriv (finiteChart ∘ mobiusMap s.coord ∘ s.Y n) (s.z₀ n)‖ ≤ C)
    (hρ : Tendsto s.rho s.l (𝓝 0))
    (hX : Tendsto (fun n => finiteChart (mobiusMap s.coord (s.Y n (s.z₀ n)))) s.l (𝓝 X)) :
    ∃ (g : Rat s.degree) (β : SphereCoefficient univ) (x ell : ℕ → ℂ) (p : ℕ → ℕ) (η : ℕ → ℝ),
      NormalizedJuliaField s.degree_ge g β ∧
      RtShiftSpec.SmallReturnHypotheses s.l g β x ell p η v ∧ RtShiftSpec.SmallReturnSeparation s.l g x ell p ∧
      ∀ w : ℂ, ‖w‖ = 1 → ∃ τ : UnitPhase,
        CoefficientTendstoLocallyL1 s.l (fun _ => univ)
          (fun n => planeSphereBeltramiPull (fun z => sphereFinite (x n + ell n * (w * z))) β)
          univ (fun _ => (τ : ℂ)) := by
  classical
  let e := mobiusHomeomorph s.coord s.coord_regular
  have he : Holomorphic (M := .sphere) (N := .sphere) univ e :=
    D12Complex.Mobius.mobiusMap_holomorphic _ s.coord_regular
  have he' : Holomorphic (M := .sphere) (N := .sphere) univ e.symm :=
    D12Complex.Mobius.mobiusMap_holomorphic _
      (D12Complex.Mobius.regular_inverseCoefficients _ s.coord_regular)
  obtain ⟨g, hg⟩ := mobius_conjugate_rat s.f s.coord_regular
  have hconj : Function.Semiconj e s.f.val g.val := by
    intro x
    change mobiusMap s.coord (s.f.val x) = g.val (mobiusMap s.coord x)
    rw [hg, Function.comp_apply, Function.comp_apply,
      (D12Complex.Mobius.mobiusMap_inverse s.coord s.coord_regular).1 x]
  obtain ⟨β, hβ, hβeq⟩ := conjugateJuliaField s.coord_regular hμ hg
  simp only [Measure.restrict_univ] at hβeq
  have hcrit : sphereInfty ∈ DegreeDefsSpec.criticalSet univ g.val := by
    have hc := (criticalUnderConjugacy s.coord_regular hg s.pole).2 s.pole_critical
    rwa [s.coord_pole] at hc
  let R := s.radius / 2
  have hR : 0 < R := half_pos s.radius_pos
  let F (n : ℕ) := finiteChart ∘ e ∘ s.Y n
  let x (n : ℕ) := F n (s.z₀ n)
  let a (n : ℕ) := (s.rho n : ℂ) * deriv (F n) (s.z₀ n)
  let ell (n : ℕ) := if a n ≠ 0 then a n else 1
  let p (n : ℕ) := if 0 < s.p n then s.p n else 1
  let η (n : ℕ) := if 0 < Real.sqrt (s.eps n) then Real.sqrt (s.eps n) else 1
  let Z (n : ℕ) (u : ℂ) := s.z₀ n + (s.rho n : ℂ) * u
  let A (n : ℕ) := Z n ⁻¹' disk (s.z₀ n) R
  let Q (n : ℕ) := s.Y n ∘ Z n
  let T (n : ℕ) (u : ℂ) := (F n (Z n u) - x n) / a n
  have hRadius : ∀ᶠ n in s.l, disk (s.z₀ n) R ⊆ disk s.center s.radius := by
    filter_upwards [hs.1] with n hn z hz
    have h₁ : dist z (s.z₀ n) < s.radius / 2 := mem_ball.mp hz
    have h₂ := mem_ball.mp hn.1
    exact mem_ball.mpr ((dist_triangle z (s.z₀ n) s.center).trans_lt (by linarith))
  have hY : ∀ᶠ n in s.l, PlaneSphereUnivalentOn (disk s.center s.radius) (s.Y n) ∧
      MapsTo (e ∘ s.Y n) (disk s.center s.radius) D12Complex.finiteChart.source := by
    filter_upwards [hs.1] with n hn
    have hp0 := hn.2.2.2.2.1 0 (lt_of_lt_of_le
      (show 0 < s.p n from hn.2.2.1.2.2.1.1) hn.2.2.1.2.2.1.2.1)
    change PlaneSphereUnivalentOn _ (id ∘ s.Y n) ∧ s.pole ∉ (id ∘ s.Y n) '' _ at hp0
    simp only [Function.id_comp] at hp0
    refine ⟨hp0.1, fun z hz => ?_⟩
    change e (s.Y n z) ≠ sphereInfty
    intro hh
    exact hp0.2 ⟨z, hz, e.injective (hh.trans s.coord_pole.symm)⟩
  have hf : ∀ᶠ n in s.l, UnivalentOn (disk (s.z₀ n) R) (F n) := by
    filter_upwards [hRadius, hY] with n hsub hn
    have hh := Germs.holomorphic_comp (M := .plane) (N := .sphere) (P := .sphere)
      hn.1.1 he (mapsTo_univ _ _)
    have hi : InjOn (e ∘ s.Y n) (disk s.center s.radius) :=
      fun _ hz _ hw h => hn.1.2 hz hw (e.injective h)
    have hfin := finiteCoordinate_univalent ⟨hh, hi⟩ hn.2
    exact ⟨⟨isOpen_ball, fun z hz => hfin.1.2 z (hsub hz)⟩, hfin.2.mono hsub⟩
  have hgood : ∀ᶠ n in s.l, 0 < s.rho n ∧ a n ≠ 0 ∧
      ell n = a n ∧ p n = s.p n ∧ η n = Real.sqrt (s.eps n) := by
    filter_upwards [hs.1, hf] with n hsn hfn
    have hsc := scale_bounds hsn
    have ha : a n ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hsc.2.2.1.ne')
      (univalent_deriv_ne hR hfn (mem_ball_self hR))
    have hp : 0 < s.p n := hsn.2.2.1.2.2.1.1
    exact ⟨hsc.2.2.1, ha, ite_eq_left ha, ite_eq_left hp, ite_eq_left (Real.sqrt_pos.2 hsc.1)⟩
  have hℓ (n : ℕ) : ell n ≠ 0 := by dsimp only [ell]; split <;> simp_all
  have hp (n : ℕ) : 0 < p n := by dsimp only [p]; split <;> simp_all
  have hη (n : ℕ) : 0 < η n := by dsimp only [η]; split <;> simp_all
  have hηt : Tendsto η s.l (𝓝 0) := by
    have ht := Real.continuous_sqrt.continuousAt.tendsto.comp hs.2
    exact (by simpa only [Function.comp_def, Real.sqrt_zero] using ht :
      Tendsto (fun n => Real.sqrt (s.eps n)) s.l (𝓝 0)).congr'
      (hgood.mono fun _ hn => hn.2.2.2.2.symm)
  have hT : HolomorphicConvergence (M := .plane) (N := .plane) s.l A T univ id :=
    normalizedTransition hR (hC.mono fun _ hn => hn.1) hρ hf
  have hTi : ∀ᶠ n in s.l, InjOn (T n) (A n) := by
    filter_upwards [hgood, hf] with n hn hfn u hu w hw heq
    have hz : Z n u = Z n w := hfn.2 hu hw
      (sub_left_injective ((div_left_inj' hn.2.1).mp heq))
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hn.1.ne') (add_left_cancel hz)
  have hI := normalizedInverse hT hTi
  have hB : ∀ᶠ n in s.l, ∀ u ∈ A n, e (Q n u) = sphereFinite (x n + ell n * T n u) := by
    filter_upwards [hRadius, hY, hgood] with n hsub hy hn u hu
    have hfin := hy.2 (hsub hu)
    have hval : x n + ell n * T n u = F n (Z n u) := by
      rw [hn.2.2.1]
      dsimp only [T]
      rw [mul_comm, div_mul_cancel₀ _ hn.2.1]
      ring
    rw [hval]
    exact (D12Complex.finiteChart.left_inv hfin).symm
  have hQu : ∀ᶠ n in s.l, PlaneSphereUnivalentOn (A n) (Q n) := by
    filter_upwards [hRadius, hY, hgood] with n hsub hy hn
    have hZ : GermSpec.Holomorphic (M := .plane) (N := .plane) (A n) (Z n) :=
      ⟨isOpen_ball.preimage (by dsimp [Z]; fun_prop), fun z hz => by dsimp [Z]; fun_prop⟩
    refine ⟨Germs.holomorphic_comp (M := .plane) (N := .plane) (P := .sphere) hZ hy.1.1 (fun z hz => hsub hz), ?_⟩
    intro z hz w hw heq
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hn.1.ne')
      (add_left_cancel (hy.1.2 (hsub hz) (hsub hw) heq))
  obtain ⟨hκ, hlim⟩ := identityReturnGoodZoom s.f μ s.l s.Y ω s.z₀ tol s.center s.radius zlim
    s.radius_pos hz hω hunit hzt htol
    (by filter_upwards [hY, hmark] with n hy hm; exact ⟨hy.1, hm⟩)
  have hL : CoefficientTendstoLocallyL1 s.l A (fun n => planeSphereBeltramiPull (Q n) μ)
      univ (fun _ => ω zlim) :=
    ⟨hT.2.2.1, (hlim s.rho (hC.mono fun _ hn => hn.1) hρ).2⟩
  have hμbound : ∀ᵐ z ∂sphericalArea, ‖μ z‖ ≤ 1 := by
    obtain hn := hμ.2
    change ∀ᵐ z ∂sphericalArea.restrict univ, ‖μ z‖ = 0 ∨ ‖μ z‖ = 1 at hn
    exact ((ae_restrict_iff' MeasurableSet.univ).mp hn).mono fun _ hz => by
      rcases hz (mem_univ _) with h | h <;> norm_num [h]
  have hfields := affineFieldLimit e he' hβeq hμbound hI hQu hB hℓ (ω zlim) hκ hL
  refine ⟨g, β, x, ell, p, η, hβ, ?_, ?_, hfields⟩
  · refine ⟨⟨s.degree_ge, hβ⟩, hcrit, ?_, ?_⟩
    · refine ⟨⟨Eventually.of_forall fun _ => zero_lt_one, ?_⟩,
        fun n => norm_pos_iff.mpr (hℓ n), ?_, hp, hη, hηt, hv, ?_⟩
      · have hx : Tendsto x s.l (𝓝 X) := hX
        exact Asymptotics.IsBigO.of_bound (‖X‖ + 1) <|
          (Metric.tendsto_nhds.mp hx 1 zero_lt_one).mono fun _ hn => by
            rw [dist_eq_norm] at hn
            simpa only [norm_one, mul_one] using
              (norm_le_norm_sub_add _ _).trans (by linarith)
      · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
          (show Tendsto (fun n => s.rho n * C) s.l (𝓝 0) by simpa using hρ.mul_const C)
          (Eventually.of_forall fun _ => norm_nonneg _)
        filter_upwards [hgood, hC] with n hn hc
        rw [hn.2.2.1]
        change ‖(s.rho n : ℂ) * deriv (F n) (s.z₀ n)‖ ≤ _
        rw [norm_mul, Complex.norm_of_nonneg hn.1.le]
        exact mul_le_mul_of_nonneg_left hc.2 hn.1.le
      · let M (n : ℕ) (u : ℂ) := (s.M n (s.p n) (Z n u) - s.z₀ n) / (s.rho n : ℂ)
        let U (n : ℕ) := Z n ⁻¹' s.dom n (s.p n)
        have hMraw := minimizingReturnZoom s hs v hvt
        have hM : LimitSpec.TendstoLocallyUniformlyOn s.l dist U
            (fun n z => (M n z - z) / (η n : ℂ)) univ (fun _ => v) := by
          refine ⟨hMraw.1, fun K hk hKu ε hε => ?_⟩
          filter_upwards [hMraw.2 K hk hKu ε hε, hgood] with n hn hgN z hz
          simpa only [hgN.2.2.2.2] using hn z hz
        refine transferSmallStep (T := T) (M := M) (H := fun n =>
          RtShiftSpec.smallReturnAffineConjugate g (p n) (x n) (ell n)) (A := A) (B := U)
          hηt (Eventually.of_forall hη) hT.2.2 (fun L _ => transitionCover hI L)
          (fun L _ ε he => transitionDerivative hT L ε he) hM
          (fun n => RtShiftSpec.smallReturnAffineDomain g (p n) (x n) (ell n)) ?_
        filter_upwards [hgood, hB] with n hn hb z hz hm
        have hZM : Z n (M n z) = s.M n (s.p n) (Z n z) := by
          dsimp only [Z, M]
          rw [mul_comm, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hn.1.ne')]
          ring
        have hpow := (hconj.iterate_right (s.p n) (Q n z)).symm
        have hQeq : ratIterate s.f (s.p n) (Q n z) = Q n (M n z) :=
          (return_eq s n (s.p n) hz.2).symm.trans (congrArg (s.Y n) hZM.symm)
        have heq : ratIterate g (p n) (sphereFinite (x n + ell n * T n z)) =
            sphereFinite (x n + ell n * T n (M n z)) := by
          rw [hn.2.2.2.1, ← hb z hz.1]
          exact hpow.trans ((congrArg e hQeq).trans (hb _ hm))
        refine ⟨⟨hℓ n, ?_⟩, ?_⟩
        · change ratIterate g (p n) (sphereFinite (x n + ell n * T n z)) ≠ sphereInfty
          exact heq.trans_ne (OnePoint.coe_ne_infty _)
        · change (finiteChart (ratIterate g (p n)
            (sphereFinite (x n + ell n * T n z))) - x n) / ell n = _
          rw [heq, show finiteChart (sphereFinite (x n + ell n * T n (M n z))) = _ from
            D12Complex.finiteChart.right_inv (by simp [D12Complex.finiteChart]), add_sub_cancel_left, mul_comm,
            mul_div_cancel_right₀ _ (hℓ n)]
    · obtain ⟨τ, hτ⟩ := hfields 1 (by simp)
      have hP (n : ℕ) : (sphereFinite ∘ RtShiftSpec.smallReturnAffineChart (x n) (ell n)) =
          (fun z : ℂ => sphereFinite (x n + ell n * (1 * z))) := by
        funext z
        simp [Function.comp_apply, RtShiftSpec.smallReturnAffineChart]
      have hτ' : CoefficientTendstoLocallyL1 s.l (fun _ => univ)
          (fun n => planeSphereBeltramiPull (sphereFinite ∘ RtShiftSpec.smallReturnAffineChart (x n) (ell n)) β)
          univ (fun _ => (τ : ℂ)) := by simpa only [hP] using hτ
      let D := disk (0 : ℂ) 1
      let ν : PlaneCoefficient D := AEEqFun.mk (fun _ => (τ : ℂ)) aestronglyMeasurable_const
      have hν : (ν : ℂ → ℂ) =ᵐ[planeArea.restrict D] fun _ => (τ : ℂ) := AEEqFun.coeFn_mk _ _
      refine ⟨D, mem_ball_self zero_lt_one, ⟨0, 1, zero_lt_one, rfl⟩, ?_, ν, ?_,
        fun K hk hK => Eventually.of_forall fun _ => subset_univ _, ?_⟩
      · exact Eventually.of_forall fun n => ⟨finiteAffineUnivalent (x n) (ell n) (hℓ n) isOpen_univ,
          mapsTo_univ _ _⟩
      · refine ⟨isOpen_ball, fun z hz => ⟨D, id, τ, hz, subset_rfl, ?_, ?_⟩⟩
        · exact ⟨⟨isOpen_ball, fun _ _ => differentiableAt_id⟩, Function.injective_id.injOn⟩
        · have hid : CoefficientSpec.planeBeltramiPull id (fun _ => (τ : ℂ)) = fun _ => (τ : ℂ) := by
            funext z
            change CoefficientSpec.beltramiPullValue (deriv id z) (τ : ℂ) = (τ : ℂ)
            rw [deriv_id]
            simp [CoefficientSpec.beltramiPullValue]
          rw [hid]
          exact hν
      · intro K hk hK
        have hνK : (ν : ℂ → ℂ) =ᵐ[planeArea.restrict K] fun _ => (τ : ℂ) := ae_restrict_of_ae_restrict_of_subset hK hν
        obtain ⟨hi, hi', ht⟩ := hτ'.2 K hk (subset_univ _)
        refine ⟨hi.congr hνK.symm, ?_, ?_⟩
        · exact hi'
        · apply ht.congr'
          refine Eventually.of_forall fun n => integral_congr_ae ?_
          filter_upwards [hνK] with u hu
          rw [hu]
  · intro L hL
    have hearly : ∀ᶠ n in s.l, ∀ k w, 0 < k → k < s.p n → ‖w‖ ≤ (L+1) * s.rho n →
        ratIterate s.f k (s.Y n (s.z₀ n)) ≠ s.Y n (s.z₀ n + w) := by
      rcases route with earlier | hLat
      · exact earlier s μ ω tol zlim inferInstance (by rw [hu]; exact u.property) hs hμ hz hω hunit
          hzt htol hmark (L+1) (by positivity)
      -- On the chosen ultrafilter an earlier return would contradict this same zoom.
      · by_contra hfail
        rw [hu] at hfail
        have hbad := (Ultrafilter.eventually_not (f := u.val)).mpr hfail
        simp only [not_forall, not_ne_iff, exists_prop] at hbad
        obtain ⟨k, hk⟩ := select_eventually hbad
        obtain ⟨w, hw⟩ := select_eventually hk
        exact exclude_along_free s u hu hs hLat opposite μ hμ hκ hlim
          (A := L+1) (by positivity) (k := k) (w := w) (by rw [hu]; exact hw)
    filter_upwards [hearly, transitionCover hI L, hB, hgood] with n hn hc hb hgoodN
    intro j hj hjp hmem
    obtain ⟨y, hy, hyj⟩ := hmem
    let u := (y - x n) / ell n
    have huEq : x n + ell n * u = y := by
      dsimp only [u]
      rw [mul_comm, div_mul_cancel₀ _ (hℓ n)]
      ring
    have hu : u ∈ closedBall (0 : ℂ) L := by
      rw [mem_closedBall, dist_zero_right, norm_div]
      apply (div_le_iff₀ (norm_pos_iff.mpr (hℓ n))).2
      exact (by simpa only [dist_eq_norm] using mem_ball.mp hy : ‖y - x n‖ < L * ‖ell n‖).le
    obtain ⟨w, ⟨hwA, hwL⟩, hw⟩ := hc hu
    have hzA : 0 ∈ A n := by
      change dist (Z n 0) (s.z₀ n) < R
      simpa [Z] using hR
    have hT0 : T n 0 = 0 := by simp [T, x, Z]
    have hq0 : e (s.Y n (s.z₀ n)) = sphereFinite (x n) := by
      simpa [Q, Z, hT0] using hb 0 hzA
    have hsem := (hconj.iterate_right j (s.Y n (s.z₀ n))).symm
    have hval : sphereFinite y = e (Q n w) := by
      calc
        _ = sphereFinite (x n + ell n * T n w) := by rw [hw, huEq]
        _ = _ := (hb w hwA).symm
    have hit : e (ratIterate s.f j (s.Y n (s.z₀ n))) = e (Q n w) :=
      hsem.symm.trans ((congrArg (ratIterate g j) hq0).trans (hyj.symm.trans hval))
    apply hn j ((s.rho n : ℂ) * w) hj (hgoodN.2.2.2.1 ▸ hjp)
    · rw [norm_mul, Complex.norm_of_nonneg hgoodN.1.le, mul_comm]
      exact mul_le_mul_of_nonneg_right (mem_closedBall_zero_iff.mp hwL) hgoodN.1.le
    · exact e.injective hit

private theorem noIdentityOnFree
    (opposite : OpOppositeSpec.oppositeTranslationsImpossible_type)
    (route : RtEarlierSpec.noEarlierIdentityReturn_type ∨ LatIndependentSpec.limitingTranslationsDependent_type) :
    TermNoidentitySpec.termNoidentity_type := by
  intro d hd f μ l _ hl U Y h V ν hyp
  obtain ⟨s, u, ω, tol, zlim, v, X, C, hu, hs, hμ, hz, hω, hunit, hzt, htol, hmark,
    hv, hvt, hC, hρ, hX⟩ := selectIdentityReturnData hl hyp
  let _ : s.l.NeBot := by rw [hu]; exact u.val.neBot
  obtain ⟨g, β, x, ell, p, η, hβ, hsetup, hsep, hfields⟩ :=
    markedAffineConfiguration opposite route s u hu hs μ hμ ω tol zlim v X C hz hω hunit hzt htol
      hmark hv hvt hC hρ hX
  rw [hu] at hsetup hsep hfields
  have hrev := termReverse g β (some u) x ell p η v 1 hsetup hsep zero_lt_one
  apply reverseOffsetsImpossible opposite hβ u.property hv hrev
  intro c
  obtain ⟨τ, hτ⟩ := hfields v hv
  let D := disk c (1 / 2)
  have hchart : ∀ᶠ n in LimitSpec.freeFilter u, PlaneSphereUnivalentOn D
      (fun z => sphereFinite (x n + ell n * (v * z))) := by
    refine Eventually.of_forall fun n => ?_
    have hℓ := norm_pos_iff.mp (hsetup.2.2.1.2.1 n)
    have hv₀ : v ≠ 0 := fun h => by simp [h] at hv
    change PlaneSphereUnivalentOn (ball c (1 / 2)) _
    simpa only [mul_assoc] using
      finiteAffineUnivalent (x n) (ell n * v) (mul_ne_zero hℓ hv₀) isOpen_ball
  exact ⟨τ, hchart, ⟨fun K hk hK => Eventually.of_forall fun _ => hK,
    fun K hk _ => hτ.2 K hk (subset_univ _)⟩⟩

theorem termNoidentity_conditional
    (opposite : OpOppositeSpec.oppositeTranslationsImpossible_type)
    (earlier : RtEarlierSpec.noEarlierIdentityReturn_type) : TermNoidentitySpec.termNoidentity_type :=
  noIdentityOnFree opposite (.inl earlier)

theorem termNoidentity : TermNoidentitySpec.termNoidentity_type :=
  noIdentityOnFree oppositeTranslationsImpossible (.inr limitingTranslationsDependent)

end YeChenII

import MathGenome.Internal.ExponentialMapsRigidity.FixedCenter.ProofGain
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.L213
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LLiftData
import Batteries.Tactic.OpenPrivate

noncomputable section
open Filter Function Set MeasureTheory D12Complex
open scoped ENNReal Function Topology YeChenExp

namespace YeChenExp.ShortProof

open Specs.YeChenExp
open Specs.YeChenExp.Base (planeArea unitDisk Jac UnivalentOn)
open Specs.YeChenExp.Field (pullback InvariantCoefficient)
open Specs.YeChenExp.Limits (FreeUltrafilter freeFilter jointUltrafilter CompactConvergesOn)
open Specs.YeChenExp.M131 (chartScale normalizedChart PullbackLimit limitCoefficient)
open Specs.YeChenExp.CDepthDef Specs.YeChenExp.CLogStep
open Specs.YeChenExp.CReturnDef (returnTime returnHeight)
open Specs.YeChenExp.CRotation (returnRotation)
open Specs.YeChenExp.CPuzzleDef (PuzzleBoundary)
open Specs.YeChenExp.CLiftDef (CLiftChart)
open Specs.YeChenExp.L213 (StretchNeighborhood)
open Specs.YeChenExp.LLiftData
open Specs.YeChenExp.L212 (FirstEntryContinuation)

open private verticalTranslation verticalPeriods translation_maps mem_verticalPeriods
  translation_invariance_of_log_lifts log_chart_pullback_limit log_chart_regular
  from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CHalf
open private eventual_radius isOpen_depthHalfPlane logCoordinate logCoordinate_mem
  from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CLogStep
open private first_entry_disk_lifts lift_disk_return_injective lift_fixed_disk_rotations
  returnTime_diverges lift_chart_pullback_data marked_lift_field_limit disk_pullback_angular
  compose_on_exhaustion compose_derivatives_on_exhaustion log_cayley_one log_cayley_diff
  from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LLiftNormalization
open private period_positive from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CNesting

abbrev N : ℝ := 1.01
abbrev wt (J : ℂ → ℂ) : ℝ := N * ‖deriv J (N : ℂ) / deriv J 1‖ ^ 2

open Complex in
private theorem gain_of_negative_period {Q : ℂ → ℂ} {ω : ℂ} {t : ℝ}
    (hQ : UnivalentOn unitDisk Q) (hω : ‖ω‖ = 1)
    (ht : 0 < t) (ht' : t ≤ 1)
    (hper : -t ∈ verticalPeriods (pullback depthCayley (limitCoefficient Q ω))) :
    deriv (Q ∘ depthCayley) 1 ≠ 0 ∧ 1.002 < wt (Q ∘ depthCayley) := by
  let F := Q ∘ depthCayley
  let v := pullback depthCayley (limitCoefficient Q ω)
  let w := limitCoefficient F ω
  have hC := depth_cayley_spec
  have hF : UnivalentOn depthHalfPlane F :=
    ⟨⟨hC.1.1, fun z hz =>
      (hQ.1.2 _ (hC.2.2.1 hz)).comp z (hC.1.2 z hz)⟩,
      hQ.2.comp hC.2.2.2.2.1.injOn hC.2.2.1⟩
  have hEq : EqOn v w depthHalfPlane := by
    intro z hz
    change pullback depthCayley (limitCoefficient Q ω) z =
      ω * (starRingEnd ℂ (deriv F z) / deriv F z)
    rw [show deriv F z = deriv Q (depthCayley z) * deriv depthCayley z from
      deriv_comp z (hQ.1.2 _ (hC.2.2.1 hz)) (hC.1.2 z hz)]
    simp [Specs.YeChenExp.Field.pullback, limitCoefficient, map_mul,
      mul_div_mul_comm, mul_assoc]
  have h1 : (1 : ℂ) ∈ depthHalfPlane := by change 0 < (1 : ℂ).re; norm_num
  have hc : IsConnected depthHalfPlane :=
    (convex_halfSpace_gt Complex.reLm.isLinear (0 : ℝ)).isConnected
      ⟨1, h1⟩
  have hn (z : ℂ) (hz : z ∈ depthHalfPlane) : deriv F z ≠ 0 :=
    D12Complex.UnivalentHolomorphicInverse.injective_holomorphic_deriv_ne_zero
      depthHalfPlane F ⟨⟨1, h1⟩, hF.1.1, hc.2⟩ hF.1 hF.2 z hz
  have hd : DifferentiableOn ℂ F depthHalfPlane :=
    fun z hz => (hF.1.2 z hz).differentiableWithinAt
  have hd' := (hd.deriv hF.1.1).continuousOn
  have hw : ContinuousOn w depthHalfPlane :=
    continuousOn_const.mul ((continuous_conj.comp_continuousOn hd').div hd' hn)
  let T := verticalTranslation (-t)
  have hm : MapsTo T depthHalfPlane depthHalfPlane := translation_maps _
  have htC : Continuous T := by unfold T verticalTranslation; fun_prop
  change ∀ᵐ z ∂planeArea.restrict depthHalfPlane, v (T z) = v z at hper
  have hae : (w ∘ T) =ᵐ[planeArea.restrict depthHalfPlane] w := by
    filter_upwards [hper, ae_restrict_mem hF.1.1.measurableSet] with z he hz
    change w (T z) = w z
    rw [← hEq (hm hz), ← hEq hz]
    exact he
  have hall := Measure.eqOn_open_of_ae_eq hae hF.1.1 (hw.comp htC.continuousOn hm) hw
  have hω' : ω ≠ 0 := by intro he; simp [he] at hω
  refine ⟨hn 1 h1, ?_⟩
  unfold wt
  rw [show (N : ℂ) = 1.01 by norm_num [N]]
  apply SinglePeriod.univalent_gain hF ht ht'
  intro z hz
  have he := mul_left_cancel₀ hω' (hall hz)
  have hcross := (div_eq_div_iff (hn _ (hm hz)) (hn z hz)).mp he
  rw [show z - (t : ℂ) * Complex.I = T z by
    simp [T, verticalTranslation, sub_eq_add_neg]]
  apply Complex.conj_eq_iff_im.mp
  rw [map_div₀]
  exact (div_eq_div_iff ((map_ne_zero (starRingEnd ℂ)).mpr (hn z hz)) (hn z hz)).mpr
    (hcross.trans (mul_comm _ _))

private theorem radius_and_gain {l : Filter ℕ} [l.NeBot]
    {D : ℕ → Set ℂ} {φ inv : ℕ → ℂ → ℂ} {H : ℕ → ℝ} {z : ℕ → ℂ}
    {f μ Q : ℂ → ℂ} {ω : ℂ} {p q : ℕ → ℕ} {a b : ℝ} {κ : ℝ≥0∞}
    (hD : DepthDiskFamily l D φ inv H) (hz : ∀ n, z n ∈ D n)
    (hk1 : 1 ≤ κ) (hk : Tendsto (markedDepth D φ H z) l (𝓝 κ))
    (hrot : DepthRotations l D φ H f 1 p q (fun _ => a) (fun _ => b))
    (hlen : a = 1 ∨ b = 1) (hμ : InvariantCoefficient f μ)
    (hν : DepthFieldLimit l (fun n => depthNormalizedChart (φ n) (inv n) (z n))
      μ (limitCoefficient Q ω)) (hQ : UnivalentOn unitDisk Q) (hω : ‖ω‖ = 1) :
    Tendsto (fun n => depthRadius (φ n) (z n)) l (𝓝 1) ∧
    deriv (Q ∘ depthCayley) 1 ≠ 0 ∧ 1.002 < wt (Q ∘ depthCayley) := by
  let ν := limitCoefficient Q ω
  have hp := hrot.1
  have h₀ := (hrot.2.2 1 zero_lt_one).1
  have hρ := depthRadius_tendsto_one l D φ inv H z f 1 p (fun _ => a) μ ν 1
    hD hz hp zero_lt_one h₀ hμ hν
  refine ⟨hρ, ?_⟩
  have hconv := log_chart_pullback_limit hD hz hρ hν
  let Λ n := depthLogChart (φ n) (inv n) (z n)
  let v := pullback depthCayley ν
  let G := verticalPeriods v
  have hz' : ∀ᶠ n in l, z n ∈ D n := Eventually.of_forall hz
  have hΛ : ∀ᶠ n in l, D12Complex.HolomorphicOn depthHalfPlane (Λ n) ∧
      ∀ V ∈ depthHalfPlane, deriv (Λ n) V ≠ 0 := by
    obtain ⟨_, hnorm⟩ := logarithmic_normalization hD hz' hρ
    filter_upwards [(hnorm isCompact_empty (empty_subset depthHalfPlane)).2,
      eventual_radius hD hz' hρ] with n hn hr
    exact ⟨hn.2, fun V hV => log_chart_regular (hD.1 n)
      (neg_pos.mpr (Real.log_neg hr.1 hr.2)) hV⟩
  have hperiod {u : ℕ → ℕ} {L : ℕ → ℂ → ℂ} {t : ℝ}
      (hL : LogLift l f u Λ L)
      (hLt : ∀ ⦃K : Set ℂ⦄, IsCompact K → K ⊆ depthHalfPlane →
        TendstoUniformlyOn L (verticalTranslation t) l K) : t ∈ G :=
    mem_verticalPeriods.mpr (translation_invariance_of_log_lifts hp.1 hμ hΛ hL hLt hconv)
  by_cases htop : κ = ∞
  · subst κ
    obtain ⟨L, hL, hLt⟩ := logarithmic_infinite_iterates hD hz' hρ hk hp
      ⟨1, zero_lt_one, h₀⟩ 1 zero_lt_one
    have hpos : (1 : ℝ) ∈ G := by
      refine hperiod hL fun K hK hKH => ?_
      convert hLt hK hKH using 1
      ext V
      simp [verticalTranslation]
    exact gain_of_negative_period hQ hω zero_lt_one le_rfl (G.neg_mem hpos)
  · have hκ : 0 < κ := zero_lt_one.trans_le hk1
    let t := (κ⁻¹).toReal
    have ht : 0 < t := ENNReal.toReal_pos (by simpa using htop) (by simpa using hκ.ne')
    have hi : κ⁻¹ ≤ (1 : ℝ≥0∞) := by simpa using (ENNReal.inv_le_inv.mpr hk1)
    have ht' : t ≤ 1 := by simpa [t] using ENNReal.toReal_mono ENNReal.one_ne_top hi
    have hpa : LogRotation l D φ H f 1 p (fun _ => a) κ := by
      simpa only [LogRotation, ite_eq_right htop] using fun d hd => (hrot.2.2 d hd).1
    have hqb : LogRotation l D φ H f 1 q (fun _ => -b) κ := by
      simpa only [LogRotation, ite_eq_right htop] using fun d hd => (hrot.2.2 d hd).2
    have hshift (m j : ℕ) : ((m : ℝ) * a - (j : ℝ) * b) * t ∈ G := by
      obtain ⟨L, hL, hLt⟩ := logarithmic_iterates (q := q) (b := fun _ => b)
        (A := a) (B := b) hD hz' hρ hκ hk hp.1 tendsto_const_nhds hpa m j
        (fun _ => ⟨tendsto_const_nhds, hqb⟩)
      refine hperiod hL fun K hK hKH => ?_
      convert hLt hK hKH using 1
      ext V
      simp only [verticalTranslation, Int.cast_one, one_mul, t]
      rw [mul_comm _ Complex.I]
    have hneg : -t ∈ G := by
      rcases hlen with ha | hb
      · simpa [ha] using G.neg_mem (hshift 1 0)
      · simpa [hb] using hshift 0 1
    exact gain_of_negative_period hQ hω ht ht' hneg

def Short (param : ℂ) (R D : Set ℂ) (φ : ℂ → ℂ) (x : ℂ) (k T : ℕ) (ε : ℝ) : Prop :=
  let f := Exp.f param
  ∃ c : CLiftChart N ((f^[k]) ⁻¹' D) (φ ∘ f^[k]) x,
    c.domain = R ∧ UnivalentOn R (f^[k + T] ∘ c.J) ∧
      ‖c.J (N : ℂ) - x‖ < ε ∧ 1.002 < wt c.J

private theorem short_sequence {l : Ultrafilter ℕ}
    {param : ℂ} {μ : ℂ → ℂ} {D : ℕ → Set ℂ} {φ ψ : ℕ → ℂ → ℂ}
    {H s : ℕ → ℝ} {x z : ℕ → ℂ} {k T p q : ℕ → ℕ} {a b : ℝ}
    {L : ℕ → ℂ → ℂ} {Q : ℂ → ℂ} {ω : ℂ} {κ : ℝ≥0∞}
    (hparam : param ≠ 0) (hμ : InvariantCoefficient (Exp.f param) μ)
    (hD : DepthDiskFamily l.toFilter D φ ψ H) (hz : ∀ n, z n ∈ D n)
    (hκ : 1 ≤ κ) (hdepth : Tendsto (markedDepth D φ H z) l.toFilter (𝓝 κ))
    (hrot : DepthRotations l.toFilter D φ H (Exp.f param) 1 p q
      (fun _ => a) (fun _ => b)) (hlen : a = 1 ∨ b = 1)
    (hL : ∀ᶠ n in l.toFilter, 0 < s n ∧ s n < 1 ∧ L n 0 = x n ∧
      UnivalentOn (Metric.ball 0 (s n)) (L n) ∧
      EqOn ((Exp.f param)^[k n] ∘ L n) (depthNormalizedChart (φ n) (ψ n) (z n)) (Metric.ball 0 (s n)) ∧
      UnivalentOn (Metric.ball 0 (s n)) ((Exp.f param)^[k n + T n] ∘ L n))
    (hzero : Tendsto (chartScale L (fun _ => 0)) l.toFilter (𝓝 0))
    (hQ : CompactConvergesOn l.toFilter (fun n => Metric.ball 0 (s n)) unitDisk
      (normalizedChart L (fun _ => 0)) Q)
    (hQfield : PullbackLimit l.toFilter (fun n => Metric.ball 0 (s n)) unitDisk L 0 μ Q ω)
    {R : Set ℂ} (hR : StretchNeighborhood R)
    (hseg : Complex.ofReal '' Icc (1 : ℝ) N ⊆ R) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in l.toFilter, Short param R (D n) (φ n) (x n) (k n) (T n) ε := by
  have hfields := marked_lift_field_limit hparam hμ
    (hL.mono fun _ hn => ⟨hn.2.2.2.1, hn.2.2.2.2.1⟩) hQfield.2.2.2.2
  have hν : DepthFieldLimit l.toFilter (fun n => depthNormalizedChart (φ n) (ψ n) (z n))
      μ (limitCoefficient Q ω) := ⟨hfields, disk_pullback_angular hQfield.1 hQfield.2.2.2.1⟩
  obtain ⟨hρ, hF1, hgain⟩ :=
    radius_and_gain hD hz hκ hdepth hrot hlen hμ hν hQfield.1 hQfield.2.2.2.1
  have hcPair := depth_cayley_spec
  have hrad := eventual_radius hD (Eventually.of_forall hz) hρ
  obtain ⟨hform, hlog⟩ := logarithmic_normalization hD (Eventually.of_forall hz) hρ
  let g := normalizedChart L (fun _ => 0)
  have hg : CompactConvergesOn l.toFilter (fun n => Metric.ball 0 (s n)) unitDisk g Q := hQ
  have hghol : ∀ᶠ n in l.toFilter, HolomorphicOn (Metric.ball 0 (s n)) (g n) :=
    hL.mono fun n hn => ⟨Metric.isOpen_ball, fun w hw =>
      ((hn.2.2.2.1.1.2 w hw).sub_const _).div_const _⟩
  have hC {K : Set ℂ} (hK : IsCompact K) (hKH : K ⊆ depthHalfPlane) :
      TendstoUniformlyOn (fun n => logarithmicCayley (φ n) (z n)) depthCayley l.toFilter K ∧
      ∀ᶠ n in l.toFilter, ∀ V ∈ K, DifferentiableAt ℂ (logarithmicCayley (φ n) (z n)) V :=
    ⟨(hlog hK hKH).1, hrad.mono fun _ hh V hV => log_cayley_diff hh.1 hh.2 (hKH hV)⟩
  have hK := hR.2.2.1
  have hKH := hR.2.2.2
  have hp : R ⊆ depthHalfPlane := subset_closure.trans hKH
  have h1 : (1 : ℂ) ∈ R := hR.2.1
  have hM : (N : ℂ) ∈ R := hseg ⟨N, right_mem_Icc.mpr (by norm_num [N]), rfl⟩
  have hQcont : ContinuousOn Q unitDisk := fun w hw =>
    (hQfield.1.1.2 w hw).continuousAt.continuousWithinAt
  have hccont : ContinuousOn depthCayley depthHalfPlane := fun w hw =>
    (hcPair.1.2 w hw).continuousAt.continuousWithinAt
  obtain ⟨hmap, hconv⟩ := compose_on_exhaustion Metric.isOpen_ball hQcont hccont
    hcPair.2.2.1 hg (fun _ h₁ h₂ => (hC h₁ h₂).1) hK hKH
  have hdconv := compose_derivatives_on_exhaustion Metric.isOpen_ball
    isOpen_depthHalfPlane hQcont hccont hcPair.2.2.1 hg hghol (@hC) hK hKH
  let C n := logarithmicCayley (φ n) (z n)
  have hd1 := hdconv.tendsto_at (subset_closure h1)
  have hdN := hdconv.tendsto_at (subset_closure hM)
  have hlim : Tendsto (fun n => wt (g n ∘ C n)) l.toFilter
      (𝓝 (wt (Q ∘ depthCayley))) :=
    ((hdN.div hd1 hF1).norm.pow 2).const_mul N
  have hdisp := (hconv.tendsto_at (subset_closure hM)).mul hzero
  rw [mul_zero] at hdisp
  have hnon := hd1.eventually (isOpen_ne.mem_nhds
    (show deriv (Q ∘ depthCayley) 1 ∈ {z : ℂ | z ≠ 0} from hF1))
  filter_upwards [hL, hmap, (hlog hK hKH).2, hrad, hform, (hC hK hKH).2, hnon,
    hlim.eventually (Ioi_mem_nhds hgain),
    hdisp.eventually (Metric.ball_mem_nhds (0 : ℂ) hε)]
    with n hn hm hlogn hr hfn hCd hne hw hsmall
  obtain ⟨_, _, hx, hLu, hLe, hLT⟩ := hn
  let f := Exp.f param
  let J := L n ∘ C n
  let Λ := depthLogChart (φ n) (ψ n) (z n)
  have hmapR : MapsTo (C n) R (Metric.ball 0 (s n)) := hm.mono_left subset_closure
  have hΨ : ∀ V ∈ R, depthNormalizedChart (φ n) (ψ n) (z n) (C n V) = Λ V :=
    fun V hV => (hfn.2.2 V (hp hV)).2.1
  have hCu : InjOn (C n) R := by
    intro V hV W hW e
    apply hlogn.1 (subset_closure hV) (subset_closure hW)
    change Λ V = Λ W
    rw [← hΨ V hV, ← hΨ W hW, e]
  have hu : UnivalentOn R J :=
    ⟨⟨hR.1, fun V hV => (hLu.1.2 _ (hmapR hV)).comp V
      (hCd V (subset_closure hV))⟩, hLu.2.comp hCu hmapR⟩
  have huT : UnivalentOn R (f^[k n + T n] ∘ J) :=
    ⟨⟨hR.1, fun V hV => (hLT.1.2 _ (hmapR hV)).comp V
      (hCd V (subset_closure hV))⟩, hLT.2.comp hCu hmapR⟩
  have he (V : ℂ) (hV : V ∈ R) : (f^[k n]) (J V) = Λ V :=
    (hLe (hmapR hV)).trans (hΨ V hV)
  have hδ : 0 < depthDelta (φ n) (z n) := neg_pos.mpr (Real.log_neg hr.1 hr.2)
  let c : CLiftChart N ((f^[k n]) ⁻¹' D n) (φ n ∘ f^[k n]) (x n) :=
    { θ := depthAngle (φ n) (z n)
      δ := depthDelta (φ n) (z n)
      δ_pos := hδ
      domain := R
      J := J
      segment_subset := hseg
      univalent := hu
      mapsTo := fun V hV => by
        change (f^[k n]) (J V) ∈ D n
        rw [he V hV]
        exact (hD.1 n).2.2.2.1 (logCoordinate_mem hδ (hp hV))
      at_one := by simp [J, C, log_cayley_one hr.1, hx]
      lift_eq := fun V hV => by
        change φ n ((f^[k n]) (J V)) = _
        rw [he V hV]
        change φ n (ψ n (logCoordinate (φ n) (z n) V)) = _
        rw [(hD.1 n).2.2.2.2.2 (logCoordinate_mem hδ (hp hV))]
        simp only [logCoordinate, mul_comm Complex.I] }
  have hnz : deriv (L n) 0 ≠ 0 := by
    intro h
    apply hne
    simp [g, normalizedChart, chartScale, h, Function.comp_def]
  refine ⟨c, rfl, huT, ?_, ?_⟩
  · rw [dist_zero_right] at hsmall
    have hs := hsmall
    change ‖(J (N : ℂ) - L n 0) / deriv (L n) 0 * deriv (L n) 0‖ < ε at hs
    rw [div_mul_cancel₀ _ hnz, hx] at hs
    exact hs
  · have hd (v : ℂ) (hv : v ∈ R) :
        deriv (g n ∘ C n) v = deriv J v / deriv (L n) 0 :=
      (((hu.1.2 _ hv).hasDerivAt.sub_const (L n 0)).div_const _).deriv
    change 1.002 < N * ‖deriv (g n ∘ C n) (N : ℂ) / deriv (g n ∘ C n) 1‖ ^ 2 at hw
    rw [hd _ hM, hd _ h1, div_div_div_cancel_right₀ hnz] at hw
    exact hw

private theorem eventually_by_reindex {ι : Type} {l : Ultrafilter ι}
    {W : FreeUltrafilter} {e : ℕ → ι} (he : W.1.map e = l) {P G : ι → Prop}
    (hg : ∀ᶠ i in l.toFilter, G i)
    (h : ∀ v : ℕ → ι, Tendsto v (freeFilter W) l.toFilter →
      (∀ n, G (v n)) → ∀ᶠ n in freeFilter W, P (v n)) :
    ∀ᶠ i in l.toFilter, P i := by
  classical
  have hm : Filter.map e (freeFilter W) = l.toFilter := congrArg Ultrafilter.toFilter he
  have ht : Tendsto e (freeFilter W) l.toFilter := hm.le
  obtain ⟨i₀, hi₀⟩ := hg.exists
  let v n := if G (e n) then e n else i₀
  have hv : e =ᶠ[freeFilter W] v :=
    (ht.eventually hg).mono fun n hn => (ite_eq_left hn).symm
  have hs : ∀ n, G (v n) := by
    intro n
    dsimp [v]
    split <;> assumption
  rw [← hm, Filter.eventually_map]
  filter_upwards [hv, h v (ht.congr' hv) hs] with n hn hp
  rwa [hn]

private theorem short_from_setup {ι : Type} {l : Ultrafilter ι} {param : ℂ}
    {μ : ℂ → ℂ} {E : Set ℂ} {r : ι → ℝ} {I : Set ℝ} {chart : ι → ℂ → ℂ}
    {p q k : ι → ℕ} {a b α γ X c₀ : ℝ} {U V : Set ℂ}
    {c x z : ι → ℂ} {φ ψ : ι → ℂ → ℂ} {κ : ℝ≥0∞}
    {W : FreeUltrafilter} {e : ℕ → ι} (he : W.1.map e = l)
    {R : Set ℂ} (hR : StretchNeighborhood R)
    (hseg : Complex.ofReal '' Icc (1 : ℝ) N ⊆ R) {ε : ℝ} (hε : 0 < ε)
    (hlen : a = 1 ∨ b = 1) (hκ : 1 ≤ κ)
    (haSetup : LiftAnnulusData l param μ r I chart p q a b α γ X 1 U V c φ ψ) :
    let D := fun i => liftDisk (Exp.f param) (chart i) U V (p i) (q i) a b X
    let H := fun i => returnHeight (p i) (q i) a b
    FirstLiftEntryData l param μ E D r c₀ x z k →
    FirstEntryContinuation l param D x z k →
    Tendsto (fun i => depth (D i) (φ i) (H i) (z i)) l.toFilter (𝓝 κ) →
    ∀ᶠ i in l.toFilter,
      Short param R (D i) (φ i) (x i) (k i) (returnTime (p i) (q i)) ε := by
  intro D H hEntry hCont hDepth
  let T i := returnTime (p i) (q i)
  let f := Exp.f param
  obtain ⟨s, L, hs, hL⟩ :=
    first_entry_disk_lifts haSetup hEntry hCont (lift_disk_return_injective haSetup)
  obtain ⟨hH, hRot⟩ := lift_fixed_disk_rotations haSetup
  have ⟨hStanding, _, _, hReturn, _, _, _, _, _, _, _, _, hAnn⟩ := haSetup
  have ⟨hf, _, _, _, _, ha, hb, hpq, _, _, _, _⟩ := hReturn
  have hT := returnTime_diverges hReturn
  let G i := BiholomorphicPair (D i) unitDisk (φ i) (ψ i) ∧
    0 < H i ∧ z i ∈ D i ∧ x i ∈ E ∧ 0 < p i ∧ 0 < q i ∧
    (0 < s i ∧ s i < 1 ∧ L i 0 = x i ∧
      UnivalentOn (Metric.ball 0 (s i)) (L i) ∧
      EqOn (f^[k i] ∘ L i) (depthNormalizedChart (φ i) (ψ i) (z i)) (Metric.ball 0 (s i)) ∧
      UnivalentOn (Metric.ball 0 (s i)) (f^[k i + T i] ∘ L i))
  have hG : ∀ᶠ i in l.toFilter, G i := by
    filter_upwards [hAnn, hEntry.2.2, hpq, hL] with i hi he ht hli
    exact ⟨hi.2.2.2.2.2.2.1.2.1, period_positive ht.1 ht.2 ha hb,
      he.2.2.1, he.1, ht.1, ht.2, hli⟩
  refine eventually_by_reindex he hG ?_
  intro v hv hvG
  have hp' : DepthReturnParameters (freeFilter W) f 1 (p ∘ v) (fun _ => a) :=
    ⟨hf, Or.inl rfl, Eventually.of_forall fun n => ⟨(hvG n).2.2.2.2.1, ha⟩,
      a, ha, tendsto_const_nhds⟩
  have hq' : DepthReturnParameters (freeFilter W) f 1 (q ∘ v) (fun _ => b) :=
    ⟨hf, Or.inl rfl, Eventually.of_forall fun n => ⟨(hvG n).2.2.2.2.2.1, hb⟩,
      b, hb, tendsto_const_nhds⟩
  have hRot' : DepthRotations (freeFilter W) (D ∘ v) (φ ∘ v) (H ∘ v)
      f 1 (p ∘ v) (q ∘ v) (fun _ => a) (fun _ => b) := by
    refine ⟨hp', hq', fun t ht => ?_⟩
    obtain ⟨hm, he'⟩ := hRot t ht
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · exact (hv.eventually hm).mono fun n hn y hy => (hn y hy).1
    · intro δ hδ
      refine (hv.eventually (he' δ hδ)).mono fun n hn y hy => ?_
      simpa only [comp_apply, Int.cast_one, returnRotation, neg_mul] using (hn y hy).1
    · exact (hv.eventually hm).mono fun n hn y hy => (hn y hy).2
    · intro δ hδ
      refine (hv.eventually (he' δ hδ)).mono fun n hn y hy => ?_
      simpa only [comp_apply, Int.cast_one, returnRotation, neg_mul] using (hn y hy).2
  have hT' : Tendsto (T ∘ v) (freeFilter W) atTop := hT.comp hv
  have hs' := hs.comp hv
  have hvL (n : ℕ) := (hvG n).2.2.2.2.2.2
  have hm : Tendsto (fun n => k (v n) + T (v n)) (freeFilter W) atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_left _ _) hT'
  have hdata := lift_chart_pullback_data (L := L ∘ v) (s := s ∘ v) hStanding hEntry.1
    (fun n => by change L (v n) 0 ∈ E; rw [(hvL n).2.2.1]; exact (hvG n).2.2.2.1)
    hs' hm (Eventually.of_forall fun n => ⟨(hvL n).2.2.2.1, (hvL n).2.2.2.2.2⟩)
  obtain ⟨Q, ω', hQ, _, hQfield⟩ :=
    lebesgue_chart_pullback_ultralimit W param _ unitDisk (L ∘ v) _ 0 _ μ hdata
  have : (freeFilter W).NeBot := W.1.neBot
  have hzero := (lebesgue_chart_pullback (freeFilter W) param _ unitDisk
    (L ∘ v) _ 0 _ μ hdata).1
  have hD : DepthDiskFamily (freeFilter W) (D ∘ v) (φ ∘ v) (ψ ∘ v) (H ∘ v) :=
    ⟨fun n => (hvG n).1, fun n => (hvG n).2.1, hH.comp hv⟩
  have hd : Tendsto (markedDepth (D ∘ v) (φ ∘ v) (H ∘ v) (z ∘ v))
      (freeFilter W) (𝓝 κ) := hDepth.comp hv
  exact short_sequence (l := W.1) (z := z ∘ v) (x := x ∘ v) (k := k ∘ v) (T := T ∘ v)
    (L := L ∘ v) (s := s ∘ v) (p := p ∘ v) (q := q ∘ v) (a := a) (b := b)
    hStanding.1 hStanding.2.2.2.2 hD (fun n => (hvG n).2.2.1) hκ hd hRot' hlen
    (Eventually.of_forall hvL) hzero hQ hQfield hR hseg hε

theorem uniform_short {ι : Type} {l : Ultrafilter ι} {param : ℂ} {μ : ℂ → ℂ}
    {Γ E : Set ℂ} {r : ι → ℝ} {chart : ι → ℂ → ℂ} {p q : ι → ℕ}
    {ζ ξ Z₀ : ι → ℂ} {s : ι → ℝ} {a b α γ X c₀ : ℝ} {U V : Set ℂ}
    {c : ι → ℂ} {φ ψ : ι → ℂ → ℂ}
    {W : FreeUltrafilter} {e : ℕ → ι} (he : W.1.map e = l)
    {R : Set ℂ} (hR : StretchNeighborhood R)
    (hseg : Complex.ofReal '' Icc (1 : ℝ) N ⊆ R) {ε : ℝ} (hε : 0 < ε)
    (hlen : a = 1 ∨ b = 1) (hE : LiftLebesgueSet μ E) (hc₀ : 0 < c₀)
    (hSetup : AffineLiftSetup l param μ r chart p q ζ ξ Z₀ s a b α γ X 1 U V c φ ψ)
    (hΓ : PuzzleBoundary param Γ) (P : ι → ℂ → ℕ → Prop) :
    let f := Exp.f param
    let D := fun i => liftDisk f (chart i) U V (p i) (q i) a b X
    let H := fun i => returnHeight (p i) (q i) a b
    (∀ᶠ i in l.toFilter, ∀ x k, P i x k →
      x ∈ E ∧ IsFirstLiftEntry param (D i) (r i) c₀ x k ((f^[k]) x)) →
    (∀ η > (0 : ℝ), ∀ᶠ i in l.toFilter, ∀ x k, P i x k →
      ENNReal.ofReal (1 - η) ≤ depth (D i) (φ i) (H i) ((f^[k]) x)) →
    ∀ᶠ i in l.toFilter, ∀ x k, P i x k →
      Short param R (D i) (φ i) x k (returnTime (p i) (q i)) ε := by
  classical
  intro f D H hentry hdeep
  by_contra hno
  let Bad (i : ι) (u : ℂ × ℕ) := P i u.1 u.2 ∧
    ¬ Short param R (D i) (φ i) u.1 u.2 (returnTime (p i) (q i)) ε
  have hb : ∀ᶠ i in l.toFilter, ∃ u, Bad i u := by
    filter_upwards [Ultrafilter.eventually_not.mpr hno] with i hi
    push Not at hi
    obtain ⟨x, k, hx, hn⟩ := hi
    exact ⟨(x, k), hx, hn⟩
  have hw (i : ι) : ∃ u, (∃ v, Bad i v) → Bad i u := by
    by_cases h : ∃ v, Bad i v
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨(0, 0), fun h' => (h h').elim⟩
  choose u hu using hw
  let x i := (u i).1
  let k i := (u i).2
  let z i := (f^[k i]) (x i)
  have hbad : ∀ᶠ i in l.toFilter, Bad i (u i) := hb.mono hu
  have hEntry : FirstLiftEntryData l param μ E D r c₀ x z k :=
    ⟨hE, hc₀, (hbad.and hentry).mono fun i hi => hi.2 (x i) (k i) hi.1.1⟩
  have hCont := affine_first_entry_continuation hSetup hΓ hEntry
  let d i := depth (D i) (φ i) (H i) (z i)
  let κ := (l.map d).lim
  have hk : Tendsto d l.toFilter (𝓝 κ) := (l.map d).le_nhds_lim
  have hlow (η : ℝ) (hη : 0 < η) : ENNReal.ofReal (1 - η) ≤ κ :=
    ge_of_tendsto hk ((hbad.and (hdeep η hη)).mono
      fun i hi => hi.2 (x i) (k i) hi.1.1)
  have hk1 : 1 ≤ κ := by
    have hη : Tendsto (fun η : ℝ => η) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id'.mpr nhdsWithin_le_nhds
    have hl : Tendsto (fun η : ℝ => ENNReal.ofReal (1 - η)) (𝓝[>] (0 : ℝ))
        (𝓝 1) := by
      simpa using ENNReal.tendsto_ofReal ((tendsto_const_nhds (x := (1 : ℝ))).sub hη)
    have hpos : ∀ᶠ η in 𝓝[>] (0 : ℝ), η ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
    exact le_of_tendsto hl (hpos.mono fun η h => hlow η h)
  have hs := short_from_setup he hR hseg hε hlen hk1 hSetup.1 hEntry hCont hk
  obtain ⟨i, hbi, hsi⟩ := (hbad.and hs).exists
  exact hbi.2 hsi

end YeChenExp.ShortProof
end

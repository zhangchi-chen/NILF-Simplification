import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MLateDerivatives
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MImages
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MRepresentatives
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CLocalWidth
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MarkedLog
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MRegime
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.NormalUltra
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch11.Montel

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MRadialDecay
noncomputable section

open Filter Set Function
open scoped Topology ENNReal BigOperators

namespace YeChenExp

open Specs.YeChenExp.MCap (HasForbiddenCap)
open Specs.YeChenExp.MWidthTail (terminalWidth)
open Specs.YeChenExp.MRadialDecay (source_cap_radial_decay_type)

open private lagPiece_mapsTo_iterate from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CStep
open private iterateChart_deriv_zero lagComponent lagPoint_mem from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CLocalWidth

private theorem cutoff_before_source {c : ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ}
    {q : ℕ → ℕ} (hc : Recurs c) (hr : IsScale U r) (hq : q ∉ effectiveTimes c U r)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in freeFilter U, cutoffTime c r δ n < q n := by
  have hn : ¬ ∀ᶠ n in freeFilter U, cutoffTime c r δ n ≥ q n :=
    fun h => hq ((mem_effectiveTimes_iff_eventually_le_cutoffTime c U r q hc hr).2
      ⟨δ, hδ, h⟩)
  exact (U.1.eventually_not.2 hn).mono fun n h => lt_of_not_ge h

private theorem source_cap_cutoff_before_source_conditional (hradial : source_cap_radial_decay_type)
    {c : ℂ} {μ : ℂ → ℂ} {Γ : Set ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ}
    {m : ℕ} {H : SourceDiskData} {G₀ : ℂ → ℂ} (hcap : HasForbiddenCap c μ Γ U r m H G₀)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in freeFilter U, cutoffTime c r δ n < H.q n := by
  obtain ⟨ξ, hξ, s, hs, hs', _, hu, hdis⟩ := hcap.2.2
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hq⟩ :=
    hradial c μ Γ U r m H G₀ hcap ξ hξ s hs hs' hu hdis
  exact cutoff_before_source hcap.1.1.2 hcap.1.2.2.1 hq hδ

private theorem sourceHyperbolicDeriv_zero_eq_width_ratio
    {c : ℂ} {Γ : Set ℂ} {m n i : ℕ} {H : SourceDiskData}
    (hb : PuzzleBoundary c Γ) (ha : PuzzleAdmissible c Γ (H.x n) (H.q n) m)
    (hi : 1 ≤ i) (hiq : i ≤ H.q n)
    (hp : ∀ j ≤ H.q n, IsLagRiemannPair c Γ (H.x n) (H.q n) m j
        (H.chart n j) (H.invChart n j))
    (hqWidth : 0 < relativeWidth c Γ (H.x n) (H.q n) m (H.q n)) :
    sourceHyperbolicDeriv c H n i 0 =
      relativeWidth c Γ (H.x n) (H.q n) m (H.q n) /
        relativeWidth c Γ (H.x n) (H.q n) m i := by
  let q := H.q n
  let F := (f c)^[q - i] ∘ H.chart n q
  let ψ := sourceTransition c H n i
  have hzero : (0 : ℂ) ∈ unitDisk := Metric.mem_ball_self zero_lt_one
  obtain ⟨hhol, hm, hψ₀⟩ := sourceTransition_on_disk c Γ m H n i hiq ha
    (hp q le_rfl) (hp i hiq)
  have hcomp : F =ᶠ[𝓝 (0 : ℂ)] H.chart n i ∘ ψ := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hzero] with z hz
    have htarget := (lagPiece_mapsTo_iterate ha hiq (le_refl q)) ((hp q le_rfl).1.2.2.1 hz)
    exact ((hp i hiq).1.2.2.2.2.2 htarget).symm
  change ψ 0 = 0 at hψ₀
  have hder := hcomp.deriv_eq.trans (deriv_comp 0 (hψ₀.symm ▸ (hp i hiq).1.1.2 0 hzero)
    (hhol.2 0 hzero))
  rw [hψ₀] at hder
  have hF := iterateChart_deriv_zero hb ha (le_refl q) (hp q le_rfl) hiq
  change ‖deriv F 0‖ = _ at hF
  obtain ⟨hR, hcomponent⟩ := lagComponent hb ha hiq (lagPoint_mem ha hiq)
  have hr := conformalRadius_eq_norm_deriv hR (hcomponent.symm ▸ (hp i hiq).1) (hp i hiq).2
  change lagRadius c Γ (H.x n) q m i = _ at hr
  have hrpos : 0 < lagRadius c Γ (H.x n) q m i := conformalRadius_pos hR
  rw [hder, norm_mul, ← hr] at hF
  have hnorm : ‖deriv ψ 0‖ = ∏ j ∈ Finset.Ico i q, B (lagHeight c Γ (H.x n) q m j).toReal :=
    mul_left_cancel₀ hrpos.ne' hF
  have hfactor : relativeWidth c Γ (H.x n) q m q =
      relativeWidth c Γ (H.x n) q m i *
        ∏ j ∈ Finset.Ico i q, B (lagHeight c Γ (H.x n) q m j).toReal := by
    change _ * (∏ j ∈ Finset.Ico 1 q, _) = (_ * (∏ j ∈ Finset.Ico 1 i, _)) * _
    rw [mul_assoc, Finset.prod_Ico_consecutive _ hi hiq]
  have hwi : relativeWidth c Γ (H.x n) q m i ≠ 0 := by
    intro heq
    rw [heq, zero_mul] at hfactor
    exact hqWidth.ne' hfactor
  change (1 - ‖(0 : ℂ)‖ ^ 2) * ‖deriv ψ 0‖ / (1 - ‖ψ 0‖ ^ 2) = _
  rw [hψ₀, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero, one_mul, div_one,
    hnorm, hfactor, mul_div_cancel_left₀ _ hwi]


private theorem tendsto_hyperbolic_derivative_of_center {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {L : ι → ℂ → ℝ}
    (hψ : ∀ᶠ j in l, ∃ ψ : ℂ → ℂ, D12Complex.HolomorphicOn unitDisk ψ ∧
      MapsTo ψ unitDisk unitDisk ∧ ψ 0 = 0 ∧
      ∀ z ∈ unitDisk, L j z = (1 - ‖z‖ ^ 2) * ‖deriv ψ z‖ / (1 - ‖ψ z‖ ^ 2))
    (hcenter : Tendsto (fun j => L j 0) l (𝓝 1)) :
    TendstoLocallyUniformlyOn L (fun _ => (1 : ℝ)) l unitDisk := by
  classical
  have hopen : IsOpen (unitDisk : Set ℂ) := Metric.isOpen_ball
  have hzero : (0 : ℂ) ∈ unitDisk := Metric.mem_ball_self zero_lt_one
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hopen]
  intro K hKD hK
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  by_contra hfail
  have hbad : ∃ᶠ j in l, ∃ z ∈ K, ε ≤ dist 1 (L j z) := by
    simpa only [Filter.Frequently, not_exists, not_and, not_le] using hfail
  obtain ⟨a, ha, hdata⟩ := exists_seq_forall_of_frequently (hbad.and_eventually hψ)
  choose z hz hbad using fun j => (hdata j).1
  choose ψ hhol hmaps hψ₀ hformula using fun j => (hdata j).2
  have hnormal : D12Complex.Ch11.Montel.FiniteNormal unitDisk (Set.range ψ) := by
    apply (D12Complex.Ch11.Montel.locallyBounded_iff_finiteNormal _ _ hopen ?_).1
    · intro K' _ hK'D
      refine ⟨1, zero_le_one, ?_⟩
      rintro _ ⟨j, rfl⟩ w hw
      exact (mem_ball_zero_iff.mp (hmaps j (hK'D hw))).le
    · rintro _ ⟨j, rfl⟩
      exact hhol j
  obtain ⟨u, g, hu, hg, hconv⟩ := hnormal ψ (fun j => Set.mem_range_self j)
  have hder := hconv.deriv (Eventually.of_forall fun j w hw =>
    ((hhol (u j)).2 w hw).differentiableWithinAt) hopen
  have hg₀ : g 0 = 0 := tendsto_nhds_unique (hconv.tendsto_at hzero)
    (by simp only [hψ₀]; exact tendsto_const_nhds)
  have hgm : MapsTo g unitDisk unitDisk := by
    intro w hw
    have heach (j : ℕ) := D12Complex.Schwarz.norm_le_norm
      (ψ j) (hhol j) (hmaps j) (hψ₀ j) w hw
    have hnorm : g w ∈ {x : ℂ | ‖x‖ ≤ ‖w‖} := (isClosed_le continuous_norm continuous_const).mem_of_tendsto
      (hconv.tendsto_at hw) (Eventually.of_forall fun j => heach (u j))
    exact mem_ball_zero_iff.mpr ((show ‖g w‖ ≤ ‖w‖ from hnorm).trans_lt
      (mem_ball_zero_iff.mp hw))
  have hc : ‖deriv g 0‖ = 1 := by
    refine tendsto_nhds_unique ((hder.tendsto_at hzero).norm) ?_
    have ht := hcenter.comp (ha.comp hu.tendsto_atTop)
    have heq (j : ℕ) : L (a (u j)) 0 = ‖deriv (ψ (u j)) 0‖ := by
      simp [hformula (u j) 0 hzero, hψ₀]
    simpa only [Function.comp_def, heq] using ht
  obtain ⟨b, hb, hrot⟩ :=
    D12Complex.Schwarz.rotation_of_norm_deriv_eq_one g hg hgm hg₀ hc
  obtain ⟨w, hw, v, hv, hwlim⟩ := hK.tendsto_subseq (fun j => hz (u j))
  have hwlim' : Tendsto (fun j => z (u (v j))) atTop (𝓝[unitDisk] w) :=
    tendsto_nhdsWithin_iff.mpr ⟨hwlim, Eventually.of_forall fun j => hKD (hz (u (v j)))⟩
  have hdEq : Set.EqOn (deriv g) (fun _ => b) unitDisk := by
    intro x hx
    have hlocal : g =ᶠ[𝓝 x] (fun y => b * y) := by
      filter_upwards [hopen.mem_nhds hx] with y hy using hrot y hy
    exact hlocal.deriv_eq.trans (by simp)
  -- Evaluate the two locally uniform limits at the moving points in the compact set.
  have hconv' : TendstoLocallyUniformlyOn (fun j => ψ (u (v j))) g atTop unitDisk :=
    fun e he x hx => let ⟨S, hS, h⟩ := hconv e he x hx
      ⟨S, hS, hv.tendsto_atTop.eventually h⟩
  have hder' : TendstoLocallyUniformlyOn (fun j => deriv (ψ (u (v j)))) (deriv g) atTop unitDisk :=
    hconv'.deriv (Eventually.of_forall fun j w hw =>
      ((hhol (u (v j))).2 w hw).differentiableWithinAt) hopen
  have hval : Tendsto (fun j => ψ (u (v j)) (z (u (v j)))) atTop (𝓝 (g w)) :=
    hconv'.tendsto_comp (hg.2 w (hKD hw)).continuousAt.continuousWithinAt
      (hKD hw) hwlim'
  have hcont : ContinuousWithinAt (deriv g) unitDisk w :=
    continuousWithinAt_const.congr hdEq (hdEq (hKD hw))
  have hdl : Tendsto (fun j => deriv (ψ (u (v j))) (z (u (v j)))) atTop (𝓝 (deriv g w)) :=
    hder'.tendsto_comp hcont (hKD hw) hwlim'
  have hgap : 1 - ‖g w‖ ^ 2 ≠ 0 :=
    (sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp (hgm (hKD hw)))
      (by decide : (2 : ℕ) ≠ 0))).ne'
  have hconst : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hratio := (((hconst.sub (hwlim.norm.pow 2)).mul hdl.norm).div
    (hconst.sub (hval.norm.pow 2)) hgap)
  have hone : (1 - ‖w‖ ^ 2) * ‖deriv g w‖ / (1 - ‖g w‖ ^ 2) = 1 := by
    rw [hdEq (hKD hw), hb, hrot w (hKD hw), norm_mul, hb, one_mul, mul_one]
    exact div_self (by simpa [hrot w (hKD hw), norm_mul, hb] using hgap)
  rw [hone] at hratio
  have hL : Tendsto (fun j => L (a (u (v j))) (z (u (v j)))) atTop (𝓝 1) := by
    convert hratio using 1
    funext j
    exact hformula _ _ (hKD (hz _))
  obtain ⟨j, hj⟩ := (Metric.tendsto_nhds.mp hL ε hε).exists
  exact (not_lt_of_ge (hbad (u (v j)))) (by rwa [dist_comm])

private theorem cutoffTime_antitone_threshold {c : ℂ} {r : ℕ → ℝ} {n : ℕ}
    (hc : Recurs c) (hr : 0 < r n) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    cutoffTime c r b n ≤ cutoffTime c r a n := by
  have hb := ha.trans_le hab
  apply (le_cutoffTime_iff c r a n _ hc hr ha).2
  exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hab hr.le)).trans
    ((cutoffTime_isGreatest c r b n hc hr hb).1)

/-- Choose the latest lag whose center derivative has a fixed deficit.
The orbit minimum is antitone, so this single choice retains the small
rescaled minimum from any earlier witness. -/
private theorem tendsto_cutoff_center_of_small_minima
    {c : ℂ} {μ : ℂ → ℂ} {Γ : Set ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ}
    {m : ℕ} {H : SourceDiskData} {G₀ : ℂ → ℂ}
    (hH : IsSourceDiskHistory c μ Γ U r m H)
    (hcap : SourceCapHypotheses c Γ U r m H G₀)
    (hvalid : ∀ δ : ℚ, 0 < δ → ∀ᶠ n in freeFilter U,
      1 ≤ cutoffTime c r (δ : ℝ) n ∧ cutoffTime c r (δ : ℝ) n ≤ H.q n)
    (hsmallCutoff : ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℚ, 0 < δ ∧
      ∀ᶠ n in freeFilter U, b c (cutoffTime c r (δ : ℝ) n) / ENNReal.ofReal (r n) < η) :
    Tendsto (fun δ : ℚ => sourceHyperbolicDerivLimit c U H (cutoffTime c r (δ : ℝ)) 0)
      (𝓝[>] (0 : ℚ)) (𝓝 1) := by
  classical
  let l := freeFilter U
  let N (δ : ℚ) := cutoffTime c r (δ : ℝ)
  let L (δ : ℚ) := sourceHyperbolicDerivLimit c U H (N δ) 0
  let lambdaCenter n i := sourceHyperbolicDeriv c H n i 0
  let : NeBot l := U.1.neBot
  have hzero : (0 : ℂ) ∈ unitDisk := Metric.mem_ball_self zero_lt_one
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  by_contra hn
  have hbad : ∃ᶠ δ : ℚ in 𝓝[>] 0, ε ≤ dist (L δ) 1 := by
    simpa only [Filter.Frequently, not_le] using hn
  let delays (n : ℕ) := (Finset.Icc 1 (H.q n)).filter fun i => ε / 2 ≤ dist (lambdaCenter n i) 1
  let t (n : ℕ) := (delays n).sup id
  have hwitness (η : ℝ≥0∞) (hη : 0 < η) :
      ∀ᶠ n in l, ∃ i ∈ delays n, b c i / ENNReal.ofReal (r n) < η := by
    obtain ⟨δ₀, hδ₀, hsmall⟩ := hsmallCutoff η hη
    have hnear : ∀ᶠ δ : ℚ in 𝓝[>] 0, 0 < δ ∧ δ < δ₀ :=
      (show ∀ᶠ δ : ℚ in 𝓝[>] 0, 0 < δ from self_mem_nhdsWithin).and (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ₀))
    obtain ⟨δ, hδbad, hδ, hδle⟩ := (hbad.and_eventually hnear).exists
    have hδ' : 0 < (δ : ℝ) := by exact_mod_cast hδ
    have hδle' : (δ : ℝ) ≤ (δ₀ : ℝ) := by exact_mod_cast hδle.le
    have htend := tendsto_sourceHyperbolicDeriv c μ Γ U r m H hH (N δ) (hvalid δ hδ) 0 hzero
    have hdeficit := (htend.dist tendsto_const_nhds).eventually_const_lt
      (show ε / 2 < dist (L δ) 1 from (half_lt_self hε).trans_le hδbad)
    filter_upwards [hvalid δ hδ, hdeficit, hsmall] with n hv hd hb
    refine ⟨N δ n, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hv, hd.le⟩, ?_⟩
    have hN := cutoffTime_antitone_threshold hH.1.2 (hH.2.2.1.1 n) hδ' hδle'
    exact lt_of_le_of_lt (by gcongr; exact b_antitone c hN) hb
  have htmem : ∀ᶠ n in l, t n ∈ delays n := by
    filter_upwards [hwitness 1 zero_lt_one] with n hn
    obtain ⟨i, hi, -⟩ := hn
    simpa using Finset.sup_mem_of_nonempty (f := id) ⟨i, hi⟩
  have htvalid : ∀ᶠ n in l, 1 ≤ t n ∧ t n ≤ H.q n :=
    htmem.mono fun n hn => Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
  have hsmall : Tendsto (fun n => b c (t n) / ENNReal.ofReal (r n)) l (𝓝 0) := by
    apply ENNReal.tendsto_nhds_zero.mpr
    intro η hη
    filter_upwards [hwitness η hη] with n hn
    obtain ⟨i, hi, hsmall⟩ := hn
    have hle : i ≤ t n := Finset.le_sup (f := id) hi
    rw [div_eq_mul_inv] at hsmall ⊢
    refine le_trans ?_ hsmall.le
    gcongr
    exact b_antitone c hle
  have hw := hcap.1 t htvalid hsmall
  have hwidth := hH.2.2.2.2.2.2
  obtain ⟨A, hA, hpositive⟩ := hwidth.2
  have heq : (fun n => terminalWidth true c Γ (H.x n) (H.q n) m (H.q n) /
      terminalWidth true c Γ (H.x n) (H.q n) m (t n)) =ᶠ[l]
        (fun n => lambdaCenter n (t n)) := by
    filter_upwards [hH.2.2.2.1, htvalid, hpositive] with n hn ht hp
    exact (sourceHyperbolicDeriv_zero_eq_width_ratio hH.2.1 hn.2.1 ht.1 ht.2 hn.2.2
      (pos_of_mul_pos_right (zero_lt_one.trans_le hp) hA.le)).symm
  have hlimit := hw.congr' heq
  obtain ⟨n, hnbad, hnclose⟩ := (htmem.and (Metric.tendsto_nhds.mp hlimit _ (half_pos hε))).exists
  exact (not_lt_of_ge (Finset.mem_filter.mp hnbad).2) hnclose


private theorem tendsto_cutoff_derivatives_of_small_minima
    (hradial : source_cap_radial_decay_type)
    {c : ℂ} {μ : ℂ → ℂ} {Γ : Set ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ}
    {m : ℕ} {H : SourceDiskData} {G₀ : ℂ → ℂ}
    (hcap : HasForbiddenCap c μ Γ U r m H G₀)
    (hsmallCutoff : ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℚ, 0 < δ ∧
      ∀ᶠ n in freeFilter U, b c (cutoffTime c r (δ : ℝ) n) / ENNReal.ofReal (r n) < η) :
    TendstoLocallyUniformlyOn
      (fun δ : ℚ => sourceHyperbolicDerivLimit c U H (cutoffTime c r (δ : ℝ)))
      (fun _ => (1 : ℝ)) (𝓝[>] (0 : ℚ)) unitDisk := by
  have hrec := hcap.1.1.2
  have hscale := hcap.1.2.2.1
  have hvalid (δ : ℚ) (hδ : 0 < δ) : ∀ᶠ n in freeFilter U,
      1 ≤ cutoffTime c r (δ : ℝ) n ∧ cutoffTime c r (δ : ℝ) n ≤ H.q n := by
    have hδ' : 0 < (δ : ℝ) := by exact_mod_cast hδ
    have hfirst := (tendsto_cutoffTime_atTop c U r (δ : ℝ) hcap.1.2.1.1 hrec hscale
      hδ').eventually_ge_atTop 1
    filter_upwards [hfirst, source_cap_cutoff_before_source_conditional hradial hcap hδ']
      with n hn hlt using ⟨hn, hlt.le⟩
  apply tendsto_hyperbolic_derivative_of_center ?_
    (tendsto_cutoff_center_of_small_minima hcap.1 hcap.2.1 hvalid hsmallCutoff)
  obtain ⟨ξ, hξ, s, hs, hs', _, hu, hdis⟩ := hcap.2.2
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hr, _⟩ :=
    hradial c μ Γ U r m H G₀ hcap ξ hξ s hs hs' hu hdis
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℚ)) (s := Ioi 0)] with δ hδ
  have hδ' : 0 < (δ : ℝ) := by exact_mod_cast (show 0 < δ from hδ)
  have heff : cutoffTime c r (δ : ℝ) ∈ effectiveTimes c U r :=
    (mem_effectiveTimes_iff_eventually_le_cutoffTime c U r _ hrec hscale).2
      ⟨δ, hδ', Eventually.of_forall fun _ => le_rfl⟩
  obtain ⟨ψ, hp, hm, hzero, _, _, hf, _, _⟩ := hr _ heff (hvalid δ hδ)
  exact ⟨ψ, hp, hm, hzero, hf⟩


private theorem tendsto_minimum_of_ineffective {c : ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ}
    {t : ℕ → ℕ} (hr : IsScale U r) (ht : t ∉ effectiveTimes c U r) :
    Tendsto (fun n => b c (t n) / ENNReal.ofReal (r n)) (freeFilter U) (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.mpr
  intro η hη
  obtain ⟨e, he, heη⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hη
  have he' : 0 < (e : ℝ) := by exact_mod_cast he
  have hn : ¬ ∀ᶠ n in freeFilter U, ENNReal.ofReal ((e : ℝ) * r n) ≤ b c (t n) :=
    fun h => ht ⟨e, he', h⟩
  filter_upwards [U.1.eventually_not.2 hn] with n hn
  have hrₙ := hr.1 n
  refine (lt_trans ?_ heη).le
  have heq : ENNReal.ofReal ((e : ℝ) * r n) = (e : ℝ≥0∞) * ENNReal.ofReal (r n) := by
    rw [ENNReal.ofReal_mul he'.le, ENNReal.ofReal_coe_nnreal]
  rw [heq] at hn
  exact (ENNReal.div_lt_iff (by simp [hrₙ]) (by simp)).2
    (by simpa [mul_comm] using lt_of_not_ge hn)

private theorem small_cutoff_minima_of_history
    {c : ℂ} {μ : ℂ → ℂ} {Γ : Set ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ}
    {m : ℕ} {H : SourceDiskData} (hh : IsSourceDiskHistory c μ Γ U r m H) :
    ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℚ, 0 < δ ∧ ∀ᶠ n in freeFilter U,
      b c (cutoffTime c r (δ : ℝ) n) / ENNReal.ofReal (r n) < η := by
  have hr := hh.2.2.1
  obtain ⟨_, C, _, hC, hbound⟩ := cutoff_bound c μ Γ hh.1 hh.2.1
  intro η hη
  obtain ⟨e, he, heη⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hη
  have he' : 0 < (e : ℝ) := by exact_mod_cast he
  obtain ⟨δ, hδ, hδe⟩ := exists_rat_btwn (div_pos he' hC)
  have hmul : C * (δ : ℝ) < (e : ℝ) := by
    rw [mul_comm]
    exact (lt_div_iff₀ hC).mp hδe
  refine ⟨δ, by exact_mod_cast hδ, ?_⟩
  filter_upwards [hbound U r hr (δ : ℝ) hδ] with n hn
  obtain ⟨hN, _, hb⟩ := hn
  refine lt_trans ?_ heη
  apply (ENNReal.div_lt_iff (by simp [hr.1 n]) (by simp)).2
  have heq : (e : ℝ≥0∞) * ENNReal.ofReal (r n) = ENNReal.ofReal ((e : ℝ) * r n) := by
    rw [ENNReal.ofReal_mul he'.le, ENNReal.ofReal_coe_nnreal]
  rw [heq, ← ENNReal.ofReal_toReal (b_finite c (n := cutoffTime c r (δ : ℝ) n) hN).ne]
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).2
    (hb.trans_lt (mul_lt_mul_of_pos_right hmul (hr.1 n)))

theorem source_cap_late_derivatives_conditional
    (hradial : source_cap_radial_decay_type) :
    Specs.YeChenExp.MLateDerivatives.source_cap_late_derivatives_type := by
  intro c μ Γ U r m H G₀ hcap
  refine ⟨fun δ hδ => source_cap_cutoff_before_source_conditional hradial hcap
    (by exact_mod_cast hδ), ?_⟩
  exact tendsto_cutoff_derivatives_of_small_minima hradial hcap
    (small_cutoff_minima_of_history hcap.1)

end YeChenExp

theorem _root_.«YeChenExp».«source_cap_late_derivatives» : _root_.«Specs».«YeChenExp».«MLateDerivatives».«source_cap_late_derivatives_type» :=
  @_root_.«YeChenExp».«source_cap_late_derivatives_conditional» (@_root_.«YeChenExp».«source_cap_radial_decay»)

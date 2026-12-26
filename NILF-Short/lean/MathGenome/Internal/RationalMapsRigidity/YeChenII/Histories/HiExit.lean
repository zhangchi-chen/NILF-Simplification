import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiExit
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiNonreturn
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiSourceFill
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiNonreturn
open Filter Function Metric Set
open scoped Topology unitInterval

namespace YeChenII

open DiskSpec HiExitSpec HiNonreturnSpec HiRescaledSpec LimitSpec RatdefsSpec
private theorem plane_holomorphic_analytic {U : Set ℂ} {F : ℂ → ℂ}
    (hF : HolomorphicOn U F) : AnalyticOnNhd ℂ F U :=
  DifferentiableOn.analyticOnNhd (fun _ hz => (hF.2 _ hz).differentiableWithinAt) hF.1

open private polygon_side_data prefix_zero_converges smaller_target_disk
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiSourceFill
open private chordal_le_norm_sub from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Thickness

noncomputable section

open private euclidean_prefix_gap from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiNonreturn

private theorem gap_on_chart
    (nr : rescaledPrefixNonreturn_type ∨ TermNoidentitySpec.termNoidentity_type)
    {d : ℕ} {f : Rat d} {u : FreeUltrafilter} {h : HiRescaledSpec.RescaledHistory f u}
    (hs : IsPositiveRescaledHistory h ∨ IsSmallerRescaledHistory h)
    {O S K : Set ℂ} {H : ℂ → ℂ}
    (hO : IsDomain O) (hOB : O ⊆ h.kernel) (hOS : O ⊆ S)
    (hK : IsCompact K) (hKS : K ⊆ S) (hH : HolomorphicOn S H) (he : EqOn h.F H O)
    (extend : ∀ (j : RescaledLag h) (V : Set ℂ) (a : ℝ) (b : ℂ),
      let L := fun z : ℂ => (a : ℂ) * z + b
      IsPositiveRescaledLag j → a ≠ 0 → V ⊆ O → MapsTo L V O →
      IsRescaledLocalRelation j V L → MapsTo L K S → MapsTo L O S) :
    HasRescaledRelationGap h O := by
  obtain ⟨v, hv⟩ := hO.1
  obtain ⟨ρ, hρ, hρO⟩ := Metric.isOpen_iff.mp hO.2.1 v hv
  let D := closedBall v (ρ / 2)
  have hDO : D ⊆ O := (closedBall_subset_ball (by linarith)).trans hρO
  obtain ⟨δ, hδ, hsep⟩ : ∃ δ > (0 : ℝ), ∀ (j : RescaledLag h) (G : ℂ → ℂ),
      IsPositiveRescaledLag j → HasRescaledPrefixLimit j G →
      (∀ z ∈ D, dist (G z) (h.F z) < δ / 2) → False := by
    rcases nr with full | no
    · obtain ⟨δ, hδ, _, hl⟩ := full hs v (ρ / 2) (by positivity) (hDO.trans hOB)
      refine ⟨δ, hδ, fun j G hj hG hclose => ?_⟩
      apply (not_lt_of_ge (hl j G hj hG))
      refine lt_of_le_of_lt ?_ (half_lt_self hδ)
      apply csSup_le ((show D.Nonempty from
        ⟨v, mem_closedBall_self (by positivity : 0 ≤ ρ / 2)⟩).image _)
      rintro _ ⟨z, hz, rfl⟩
      exact (chordal_le_norm_sub _ _).trans (by
        rw [← dist_eq_norm]
        exact (hclose z hz).le)
    · exact euclidean_prefix_gap no hs (by positivity : 0 < ρ / 2) (hDO.trans hOB)
  let A := fun x : (ℝ × ℂ) × ℂ => (x.1.1 : ℂ) * x.2 + x.1.2
  have hA : Continuous A := by unfold A; fun_prop
  let W : Set ((ℝ × ℂ) × ℂ) := A ⁻¹' S ∩ Prod.snd ⁻¹' S
  have hW : IsOpen W := (hH.1.preimage hA).inter (hH.1.preimage continuous_snd)
  let e := fun x : (ℝ × ℂ) × ℂ => dist (H (A x)) (H x.2)
  have hc := (plane_holomorphic_analytic hH).continuousOn
  have h₁ : ContinuousOn (H ∘ A) W := hc.comp hA.continuousOn (fun _ hx => hx.1)
  have h₂ : ContinuousOn (fun x : (ℝ × ℂ) × ℂ => H x.2) W :=
    hc.comp continuous_snd.continuousOn (fun _ hx => hx.2)
  have hd : ContinuousOn e W := continuous_dist.comp_continuousOn (h₁.prodMk h₂)
  have ht : ({(1, 0)} : Set (ℝ × ℂ)) ×ˢ (K ∪ D) ⊆ W ∩ e ⁻¹' Iio (δ / 2) := by
    rintro ⟨p, z⟩ ⟨hp, hz⟩
    change p = (1, 0) at hp
    subst p
    have hzS := union_subset hKS (hDO.trans hOS) hz
    change (A ((1, 0), z) ∈ S ∧ z ∈ S) ∧ e ((1, 0), z) < δ / 2
    simp [A, e, hzS, half_pos hδ]
  obtain ⟨P, U, hP, _, h1, hU, hPU⟩ := generalized_tube_lemma isCompact_singleton
    (hK.union (isCompact_closedBall v (ρ / 2))) (hd.isOpen_inter_preimage hW isOpen_Iio) ht
  obtain ⟨ηgap, hηgap, hηgapP⟩ := Metric.mem_nhds_iff.mp (hP.mem_nhds (h1 (mem_singleton _)))
  refine ⟨hOB, ηgap, hηgap, ?_⟩
  intro j V a b hj ha hV hL hrel
  by_contra! hn
  have hp : (a, b) ∈ P := by
    apply hηgapP
    rw [mem_ball, Prod.dist_eq, Real.dist_eq, dist_zero_right]
    exact max_lt ((le_add_of_nonneg_right (norm_nonneg b)).trans_lt hn)
      ((le_add_of_nonneg_left (abs_nonneg (a - 1))).trans_lt hn)
  let L := fun z : ℂ => (a : ℂ) * z + b
  have hw (z : ℂ) (hz : z ∈ K ∪ D) : L z ∈ S ∧ dist (H (L z)) (H z) < δ / 2 := by
    have hh := @hPU ((a, b), z) ⟨hp, hU hz⟩
    exact ⟨hh.1.1, hh.2⟩
  have hLS : MapsTo L O S :=
    extend j V a b hj ha hV hL hrel (fun z hz => (hw z (Or.inl hz)).1)
  obtain ⟨⟨w, r, hr, rfl⟩, _, _, _, G, hG, hloc⟩ := hrel
  have haL : AnalyticOnNhd ℂ (H ∘ L) O := by
    intro z hz
    apply (plane_holomorphic_analytic hH _ (hLS hz)).comp
    exact (analyticAt_const.mul analyticAt_id).add analyticAt_const
  have hGO : EqOn G (H ∘ L) O := by
    apply ((plane_holomorphic_analytic hG.1).mono hOB).eqOn_of_preconnected_of_eventuallyEq
      haL hO.2.2 (hV (mem_ball_self hr))
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr : w ∈ disk w r)] with z hz
    exact (hloc hz).trans (he (hL hz))
  apply hsep j G hj hG
  intro z hz
  rw [hGO (hDO hz), he (hDO hz)]
  exact (hw z (Or.inr hz)).2

theorem rescaledExitRelationGap_conditional
    (nonreturn : rescaledPrefixNonreturn_type) : rescaledExitRelationGap_type := by
  intro d f u h hs O H y r R _ hrR hO hOr hOB hH he
  have hOK : O ⊆ closedBall y r := hOr.trans ball_subset_closedBall
  have hKS : closedBall y r ⊆ disk y R := closedBall_subset_ball hrR
  exact gap_on_chart (Or.inl nonreturn) hs hO hOB (hOK.trans hKS)
    (isCompact_closedBall y r) hKS hH.1 he
    (fun _ _ _ _ _ _ _ _ _ hm => hm.mono_left hOK)

private theorem component_simply_connected
    {d : ℕ} {f : Rat d} {u : FreeUltrafilter} {h : HiRescaledSpec.RescaledHistory f u}
    (hh : IsPositiveRescaledHistory h ∨ IsSmallerRescaledHistory h)
    {y z w : ℂ} {r s : ℝ} (hz : z ∈ disk y r ∩ h.kernel) (hs : 0 < s)
    (hchart : ∀ᶠ n in freeFilter u,
      h.terminalChart n '' disk w s ⊆ (h.levels.history n).level 0)
    (himage : MapsTo h.F (connectedComponentIn (disk y r ∩ h.kernel) z) (disk w s)) :
    IsSimplyConnected (connectedComponentIn (disk y r ∩ h.kernel) z) := by
  let O := connectedComponentIn (disk y r ∩ h.kernel) z
  have hh' : HasRescaledHistory h := hh.elim And.left And.left
  have hB : IsOpen h.kernel := (isDomain_pointedKernel _ hh'.2.2.2.1.1 hh'.2.2.2.1.2.1).2.1
  have hO := connectedComponentIn_subset (disk y r ∩ h.kernel) z
  have hF := plane_holomorphic_analytic (prefix_zero_converges h hh').1
  apply simplyConnected_of_polygonalFill O
    ⟨⟨z, mem_connectedComponentIn hz⟩, (isOpen_ball.inter hB).connectedComponentIn,
      isPreconnected_connectedComponentIn⟩
  intro a p _ _ A' B' hAB hinfty
  let Ω := sphereFinite ⁻¹' A'
  obtain ⟨ho, hc, hconn, hbd, hbdO⟩ := polygon_side_data p hAB hinfty
  have hK := hc.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hbdB := hbdO.trans (hO.trans inter_subset_right)
  have hFcont : ContinuousOn (fun v => ‖h.F v - w‖) (frontier Ω) :=
    ((hF.continuousOn.mono hbdB).sub continuousOn_const).norm
  obtain ⟨b, hb, hmax⟩ := hK.exists_isMaxOn hbd.nonempty hFcont
  have hbs : ‖h.F b - w‖ < s := by
    simpa [DiskSpec.disk, dist_eq_norm] using himage (hbdO hb)
  let L := (‖h.F b - w‖ + s) / 2
  have hL : L < s := by dsimp [L]; linarith
  have hprefix : ∃ Kt : Set ℂ, IsCompact Kt ∧ Kt ⊆ disk w s ∧ ∀ᶠ n in freeFilter u,
      MapsTo (h.prefix 0 n) (frontier Ω) Kt := by
    refine ⟨closedBall w L, isCompact_closedBall _ _, closedBall_subset_ball hL, ?_⟩
    filter_upwards [(prefix_zero_converges h hh').2.2 (frontier Ω) hK hbdB
      ((s - ‖h.F b - w‖) / 2) (by linarith)] with n hn
    intro v hv
    have ht := dist_triangle (h.prefix 0 n v) (h.F v) w
    have hm : ‖h.F v - w‖ ≤ ‖h.F b - w‖ := hmax hv
    rw [mem_closedBall]
    rw [dist_eq_norm (h.F v) w] at ht
    dsimp [L]
    linarith [hn v hv]
  have hΩB := rescaledSourceFill h hh Ω ho hc hconn hbd hbdB w s hs hchart hprefix
  have hclB : closure Ω ⊆ h.kernel := by
    rw [closure_eq_self_union_frontier]
    exact union_subset hΩB hbdB
  obtain ⟨c, hc', hmax'⟩ := hK.exists_isMaxOn hbd.nonempty
    ((continuous_id.sub continuous_const).norm.continuousOn (s := frontier Ω))
  have hcr : ‖c - y‖ < r := by simpa [DiskSpec.disk, dist_eq_norm] using (hO (hbdO hc')).1
  have hclV : closure Ω ⊆ disk y r := by
    intro v hv
    have hd : DifferentiableOn ℂ (fun q : ℂ => q - y) (closure Ω) :=
      (differentiable_id.sub_const y).differentiableOn
    have hle := Complex.norm_le_of_forall_mem_frontier_norm_le
      (hc.isBounded.subset subset_closure) hd.diffContOnCl (fun q hq => hmax' hq) hv
    simpa [DiskSpec.disk, dist_eq_norm] using hle.trans_lt hcr
  change Ω ⊆ connectedComponentIn (disk y r ∩ h.kernel) z
  rw [connectedComponentIn_eq (hbdO hb)]
  exact subset_closure.trans (hconn.isPreconnected.subset_connectedComponentIn
    (frontier_subset_closure hb) (subset_inter hclV hclB))

theorem rescaledExitNeighborhood_conditional : rescaledExitNeighborhood_type := by
  intro d f u h hh U H x y p hU hH _ hy' hp hbefore heq s hs hchart
  have hh' : HasRescaledHistory h := hh.elim And.left And.left
  have hB : IsOpen h.kernel := (isDomain_pointedKernel _ hh'.2.2.2.1.1 hh'.2.2.2.1.2.1).2.1
  have hHa := plane_holomorphic_analytic hH
  have hyU : y ∈ U := by simpa using hp 1
  have hstrict := (hHa y hyU).hasStrictDerivAt
  let inv := hstrict.localInverse H (deriv H y) y hy'
  have hinv : ∀ᶠ z in 𝓝 y, inv (H z) = z := hstrict.eventually_left_inverse hy'
  obtain ⟨R, hR, hRb⟩ := Metric.nhds_basis_ball.mem_iff.mp
    (inter_mem (hU.mem_nhds hyU) hinv)
  have hRU : disk y R ⊆ U := fun z hz => (hRb hz).1
  have hRinj : InjOn H (disk y R) := by
    intro v hv w hw hvw
    exact ((hRb hv).2).symm.trans ((congrArg inv hvw).trans (hRb hw).2)
  have hRH : UnivalentOn (disk y R) H :=
    ⟨⟨isOpen_ball, fun z hz => (hHa z (hRU hz)).differentiableAt⟩, hRinj⟩
  obtain ⟨r, hr, hrR, hws⟩ : ∃ r : ℝ, 0 < r ∧ r < R ∧
      (h.terminal = .positiveScale → H '' closedBall y r ⊆ disk (H y) s) := by
    by_cases hpos : h.terminal = .positiveScale
    · have hpre : H ⁻¹' disk (H y) s ∈ 𝓝 y :=
        (hHa y hyU).continuousAt (isOpen_ball.mem_nhds (mem_ball_self (hs hpos)))
      obtain ⟨η, hη, hsub⟩ := Metric.nhds_basis_ball.mem_iff.mp hpre
      refine ⟨min η R / 2, by positivity, ?_, fun _ => ?_⟩
      · have := min_le_right η R
        linarith
      · have hlt : min η R / 2 < η := by linarith [min_le_left η R]
        exact image_subset_iff.mpr ((closedBall_subset_ball hlt).trans hsub)
    · exact ⟨R / 2, by positivity, by linarith, fun he => (hpos he).elim⟩
  have hclU : closedBall y r ⊆ U := (closedBall_subset_ball hrR).trans hRU
  have hcompact := (isCompact_closedBall y r).image_of_continuousOn (hHa.continuousOn.mono hclU)
  refine ⟨r, R, hr, hrR, hRU, hRH, fun he => ⟨hcompact, hws he⟩, ?_⟩
  have hpath : p ⁻¹' disk y r ∈ 𝓝 (1 : unitInterval) := by
    change p ⁻¹' ball y r ∈ 𝓝 (1 : unitInterval)
    apply p.continuous.continuousAt
    rw [p.target]
    exact isOpen_ball.mem_nhds (mem_ball_self hr)
  have h01 : (0 : unitInterval) < 1 := by norm_num
  obtain ⟨t, ht, htp⟩ := exists_Ioc_subset_of_mem_nhds hpath ⟨0, h01⟩
  obtain ⟨t₀, htt, ht₀⟩ := exists_between ht
  let O := connectedComponentIn (disk y r ∩ h.kernel) (p t₀)
  have htail (t' : unitInterval) (ht' : t₀ ≤ t') (h1 : t' < 1) :
      p t' ∈ disk y r ∩ h.kernel := ⟨htp ⟨htt.trans_le ht', h1.le⟩, hbefore _ h1⟩
  have hbase := htail t₀ le_rfl ht₀
  have htailO : MapsTo p (Ico t₀ 1) O := by
    have hi : p '' Ico t₀ 1 ⊆ O :=
      (isPreconnected_Ico.image p p.continuous.continuousOn).subset_connectedComponentIn
        (mem_image_of_mem _ ⟨le_rfl, ht₀⟩) (image_subset_iff.mpr fun _ ht' => htail _ ht'.1 ht'.2)
    exact fun t' ht' => hi (mem_image_of_mem _ ht')
  have hycl : y ∈ closure O := by
    have h1 : (1 : unitInterval) ∈ closure (Ico t₀ 1) := by
      rw [closure_Ico ht₀.ne]
      exact ⟨ht₀.le, le_rfl⟩
    have hpy := image_closure_subset_closure_image p.continuous (mem_image_of_mem p h1)
    rw [← p.target]
    exact closure_mono (show p '' Ico t₀ 1 ⊆ O from image_subset_iff.mpr htailO) hpy
  have hpre : p '' Iio (1 : unitInterval) ⊆ connectedComponentIn (h.kernel ∩ U) x := by
    have hx : x ∈ p '' Iio (1 : unitInterval) := ⟨0, h01, p.source⟩
    exact (isPreconnected_Iio.image p p.continuous.continuousOn).subset_connectedComponentIn hx
      (image_subset_iff.mpr fun t' ht' => ⟨hbefore _ ht', hp _⟩)
  have hO := connectedComponentIn_subset (disk y r ∩ h.kernel) (p t₀)
  have hOV := hO.trans inter_subset_left
  have hOB := hO.trans inter_subset_right
  have heqO : EqOn h.F H O := by
    have hp₀ := hpre (mem_image_of_mem p ht₀)
    apply heq.mono
    rw [connectedComponentIn_eq hp₀]
    exact connectedComponentIn_mono _ (subset_inter inter_subset_right
      (inter_subset_left.trans (ball_subset_ball hrR.le |>.trans hRU)))
  have hFO : UnivalentOn O h.F := by
    refine ⟨⟨(isOpen_ball.inter hB).connectedComponentIn, fun z hz => ?_⟩, ?_⟩
    · exact (plane_holomorphic_analytic (prefix_zero_converges h hh').1 _ (hOB hz)).differentiableAt
    · intro v hv w hw hvw
      apply hRinj (ball_subset_ball hrR.le (hOV hv)) (ball_subset_ball hrR.le (hOV hw))
      rw [← heqO hv, ← heqO hw, hvw]
  refine ⟨t₀, ht₀, fun t' ht' h' => htailO ⟨ht', h'⟩, hycl, ?_, hFO, heqO⟩
  rcases hh with hpos | hsmall
  · exact component_simply_connected (Or.inl hpos) hbase (hs hpos.2.1) (hchart hpos.2.1)
      (fun z hz => heqO hz ▸ hws hpos.2.1 (mem_image_of_mem H (ball_subset_closedBall (hOV hz))))
  · obtain ⟨M, hM, hbound⟩ := hcompact.isBounded.exists_pos_norm_le
    have hM' : 0 < M + 1 := by linarith
    apply component_simply_connected (Or.inr hsmall) hbase hM' (smaller_target_disk h hsmall hM')
    intro z hz
    have hle := hbound _ (mem_image_of_mem H (ball_subset_closedBall (hOV hz)))
    rw [heqO hz]
    simpa [DiskSpec.disk, dist_zero_right] using hle.trans_lt (show M < M + 1 by linarith)

end
end YeChenII

theorem _root_.«YeChenII».«rescaledExitNeighborhood» : _root_.«YeChenII».«HiExitSpec».«rescaledExitNeighborhood_type» :=
  @_root_.«YeChenII».«rescaledExitNeighborhood_conditional»
theorem _root_.«YeChenII».«rescaledExitRelationGap» : _root_.«YeChenII».«HiExitSpec».«rescaledExitRelationGap_type» :=
  @_root_.«YeChenII».«rescaledExitRelationGap_conditional» (@_root_.«YeChenII».«rescaledPrefixNonreturn»)

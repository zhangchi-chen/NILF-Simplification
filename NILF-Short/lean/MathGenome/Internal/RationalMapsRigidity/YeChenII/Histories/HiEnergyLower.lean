import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiEnergyLower
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.RbPair
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.EnThick
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch13.HarnackInequality
import Batteries.Tactic.OpenPrivate

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace YeChenII

open D12Complex (sphereCoordinate)
open D12Complex.HarmonicRemovable (harmonicOn_mono)
open DiskSpec (S)
open private sphericalSpace sphericalSpace_dist from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Normal
open private sphere_locallyConnected sphere_harmonic_sub from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Harmonic
open private harmonic_restrict from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Potential
open private thick_boundaryVanishingGreen integral_frontier_constant submean_zero_extension
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.RbPair
open private boundary_eq_infDist boundary_pos hyperbolic_of_triple from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Thickness
open private greenCharge_exists_and_converges
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.ChargeLimit
open private superlevel_closure_bound closure_component_inter_subset
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Superlevels
open private exists_rotation_center dist_zero_finite dist_zero_infty
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.SphereMetric
open private tan_le_twice from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.EnThick
open private mobiusHomeomorph from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Planar
open private coordinate_inverse_continuous from
  MathGenome.Internal.ComplexAnalysis.D12Complex.Ch07.SphereHolomorphic

private abbrev greenPairingSphereMetric : MetricSpace S := sphericalSpace

attribute [local instance] greenPairingSphereMetric
local notation "δ" => CoverdefsSpec.boundaryDistance
local notation "R" => CoverdefsSpec.coveringRadius

private theorem green_nonneg {U : Set S} {z : S} (h : HasSphereGreen U z) (y : S) :
    0 ≤ sphereGreen U z y := by
  by_cases hy : y ∈ connectedComponentIn U z \ {z}
  · exact ((sphereGreen_isLeast h).1.2.2.2.2 y hy).le
  · rw [sphereGreen_eq_zero hy]

private theorem sphere_harnack_small_ball {V : Set S} {f : S → ℝ} {z : S} {s : ℝ}
    (hs : 0 < s) (hsπ : s ≤ Real.pi)
    (hf : SphereHarmonicOn V f) (hn : ∀ p ∈ V, 0 ≤ f p)
    (hball : Metric.ball z s ⊆ V) {p : S} (hp : dist p z ≤ s / 8) :
    f p ≤ 2 * f z := by
  obtain ⟨c, u, hcz, hcenter⟩ := exists_rotation_center z
  obtain ⟨M, hM, hrot⟩ := rotationAt_mobius c u z
  let e := mobiusHomeomorph M hM
  have he : (e : S → S) = DiskSpec.rotationAt c u z := hrot.symm
  let F : ℂ → S := fun w => e (sphereFinite w)
  have hF0 : F 0 = z := by simpa only [F, he] using hcenter
  have hiso := (rotationAt_isometry c u z).2
  have hdist (q : S) : dist (e q) z = DiskSpec.sphericalDist (sphereFinite 0) q := by
    rw [dist_comm, sphericalSpace_dist, ← hF0]
    change DiskSpec.sphericalDist (e (sphereFinite 0)) (e q) = _
    rw [he, hiso]
  have hnorm (w : ℂ) : dist (F w) z = Real.arctan ‖w‖ :=
    (hdist (sphereFinite w)).trans (dist_zero_finite w)
  have hmap : Metric.ball (0 : ℂ) s ⊆ F ⁻¹' V := by
    intro w hw
    apply hball
    rw [Metric.mem_ball, hnorm]
    rw [Metric.mem_ball, dist_zero_right] at hw
    exact (Real.arctan_le_self (norm_nonneg _)).trans_lt hw
  have hhol : D12Complex.SphereHolomorphicOn univ e :=
    D12Complex.Mobius.mobiusMap_holomorphic M hM
  have hplan : D12Complex.HarmonicOn (Metric.ball 0 s) (f ∘ F) :=
    harmonicOn_mono (sphereHarmonicOn_mobiusPlane hhol hf) Metric.isOpen_ball hmap
  obtain ⟨q, rfl⟩ := e.surjective p
  rcases D12Complex.sphere_eq_infty_or_finite q with hq | ⟨w, hq⟩
  · rw [hq, hdist, dist_zero_infty] at hp
    linarith [Real.pi_pos]
  · rw [hq] at hp ⊢
    change dist (F w) z ≤ _ at hp
    rw [hnorm] at hp
    have ht := tan_le_twice (Real.arctan_nonneg.mpr (norm_nonneg w))
      (show Real.arctan ‖w‖ ≤ Real.pi / 3 by linarith [Real.pi_pos])
    rw [Real.tan_arctan] at ht
    have hw : w ∈ Metric.ball (0 : ℂ) s := by
      rw [Metric.mem_ball, dist_zero_right]
      linarith
    obtain ⟨_, hub⟩ := D12Complex.HarnackInequality.harnack_disk
      (f ∘ F) 0 s hs hplan (fun _ hw => hn _ (hmap hw)) w hw
    simp only [sub_zero, Function.comp_apply, hF0] at hub
    have hc : (s + ‖w‖) / (s - ‖w‖) ≤ 2 :=
      (div_le_iff₀ (by linarith)).2 (by linarith)
    exact hub.trans (mul_le_mul_of_nonneg_right hc (hn z
      (hball (Metric.mem_ball_self hs))))

private theorem sphere_maximum_of_boundary {W V : Set S} {f : S → ℝ}
    (hf : SphereHarmonicOn W f) (hproper : W ≠ univ)
    (hV : IsOpen V) (hWV : closure W ⊆ V) (hc : ContinuousOn f V)
    (hb : ∀ p ∈ frontier W, f p ≤ 0) : ∀ p ∈ W, f p ≤ 0 := by
  let : LocallyConnectedSpace S := sphere_locallyConnected
  intro p hp
  let C := connectedComponentIn W p
  have hC : IsOpen C := hf.1.connectedComponentIn
  have hsub : C ⊆ W := connectedComponentIn_subset _ _
  have hfront : frontier C ⊆ frontier W := by
    intro q hq
    refine ⟨closure_mono hsub hq.1, ?_⟩
    intro hqW
    exact hq.2 (show q ∈ interior C by
      rw [hC.interior_eq]
      exact closure_component_inter_subset hp ⟨hq.1, interior_subset hqW⟩)
  apply Harmonic.sphereBoundaryMaximum C f 0 (isConnected_connectedComponentIn_iff.mpr hp)
    (fun he => hproper (univ_subset_iff.mp (he ▸ hsub))) (harmonic_restrict hf hC hsub)
    _ p (mem_connectedComponentIn hp)
  intro q hq ε hε
  have hcont := (hc q (hWV (hfront hq).1)).continuousAt (hV.mem_nhds (hWV (hfront hq).1))
  exact (hcont.eventually (gt_mem_nhds (by linarith [hb q (hfront hq)]))).filter_mono
      nhdsWithin_le_nhds |>.mono fun _ h => h.le

private theorem green_subharmonic_off_pole {D : Set S} {z : S} {V : Set S}
    (hD : HasBoundaryVanishingGreen D z) (hV : IsOpen V) (hz : z ∉ V) :
    ChargeRegularSpec.SphereSubharmonicOn V (sphereGreen D z) := by
  have hsub : V ⊆ ({z} : Set S)ᶜ := fun p hp e => hz (by simpa only [mem_singleton_iff.mp e] using hp)
  have hc := hD.2.mono hsub
  refine ⟨hV, hc, fun k => ?_⟩
  let e := sphereCoordinate k
  have hc' : ContinuousOn (sphereGreen D z ∘ e.symm) (GreenSpec.sphereChartRegion k V) :=
    hc.comp ((coordinate_inverse_continuous k).continuousOn) (fun _ hp => hp.2)
  exact submean_zero_extension (Harmonic.chartRegionOpen V hV k) hc'
    ((sphereGreen_isLeast hD.1).1.2.2.1.2 k)
    (fun p _ => green_nonneg hD.1 (e.symm p))
    (fun p hp hnot => sphereGreen_eq_zero (fun h => hnot ⟨hp.1, h⟩))

theorem lowerGreenPairing : HiEnergyLowerSpec.lowerGreenPairing_type := by
  intro 𝒰 hthick
  obtain ⟨σ, hσ, htriples⟩ := hthick.1
  obtain ⟨l, h, hl, hh, hgeom⟩ := hthick.2
  obtain ⟨⟨a, k, C, ha, hk, _, hlocal⟩, _, _, _, hlevel⟩ :=
    uniformlyThick_green hthick
  obtain ⟨L, hL, hLbound⟩ := hlevel (1 / 2) (by norm_num)
  let η : ℝ := min (1 / 2) (min (a / 2) (k / (2 * Real.exp 1)))
  have hη : 0 < η := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hηhalf : η ≤ 1 / 2 := min_le_left _ _
  have hηa : η ≤ a / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hηk : 2 * Real.exp 1 * η ≤ k := by
    have he := (min_le_right (1 / 2 : ℝ) _).trans (min_le_right (a / 2) (k / (2 * Real.exp 1)))
    have he' := (le_div_iff₀ (by positivity : 0 < 2 * Real.exp 1)).mp he
    simpa only [mul_comm] using he'
  -- Convert the covering-radius hypothesis to the scale in the Green estimates.
  let b₀ : ℝ := η * l / (16 * L * h)
  refine ⟨b₀, by positivity, ?_⟩
  intro U D Y hU hD hY hYD hDU z c hz hc γ hγ hγ₁ hγG hratio
  have hzD := hYD hz
  have hzU := hDU hzD
  have hGU := thick_boundaryVanishingGreen hthick hU hc
  have hGD := thick_boundaryVanishingGreen hthick hD hzD
  have hGY := thick_boundaryVanishingGreen hthick hY hz
  have hUc : Uᶜ.Nonempty := by
    obtain ⟨p, hp, _⟩ := htriples U hU
    exact ⟨p, hp⟩
  have hDc : Dᶜ.Nonempty := hUc.mono (compl_subset_compl.mpr hDU)
  have hδpos := boundary_pos hGD.1.1 hDc hzD
  have hδmono : δ D z ≤ δ U z := by
    rw [boundary_eq_infDist, boundary_eq_infDist]
    exact Metric.infDist_le_infDist_of_subset (compl_subset_compl.mpr hDU) hUc
  have hδπ : δ D z ≤ Real.pi / 2 := by
    obtain ⟨p, hp⟩ := hDc
    rw [boundary_eq_infDist]
    exact (Metric.infDist_le_dist_of_mem hp).trans (by
      rw [sphericalSpace_dist]
      exact Real.arcsin_le_pi_div_two _)
  change sphereGreenExtended U c z ≤ ENNReal.ofReal γ at hγG
  have hcnz : z ≠ c := by
    intro he
    subst z
    have hpole : sphereGreenExtended U c c = ⊤ := by simp [hGU.1]
    rw [hpole] at hγG
    exact ENNReal.ofReal_ne_top (top_le_iff.mp hγG)
  have hsmall : sphereGreen U c z ≤ γ := by
    rwa [sphereGreenExtended_of_ne hcnz, ENNReal.ofReal_le_ofReal_iff hγ.le] at hγG
  let p := greenDifference D Y z
  let g := truncatedGreen U c (4 * γ)
  let T := greenSuperlevel U c (4 * γ)
  have hM : 0 < 4 * γ := by positivity
  obtain ⟨hpcont, hpnonneg, _, hpEnergy, _, _, _, _⟩ :=
    greenDifference_pair hthick hD hY hYD hz
  obtain ⟨_, _, _, _, htest⟩ := truncatedGreen_pair hthick hU hc hM
  have hGT := (greenSuperlevel_kernel U c (4 * γ) hGU hM).1
  obtain ⟨hcT, hTo, hTconn, _, _⟩ := greenSuperlevel_domain U c (4 * γ) hGU hM
  have hT₀ : EnergySpec.greenSuperlevel T c 0 = T :=
    (greenSuperlevel_zero T c hGT.1).trans (hTconn.isPreconnected.connectedComponentIn hcT)
  have hμT := (greenCharge_exists_and_converges (M := 0) hGT le_rfl).1
  have hμU := (greenCharge_exists_and_converges (M := 0) hGU le_rfl).1
  let : IsProbabilityMeasure (harmonicMeasure T c) := hμT.1
  have hTae : ∀ᵐ y ∂harmonicMeasure T c, y ∈ frontier T := by
    have hs : ∀ᵐ y ∂harmonicMeasure T c, y ∈ frontier (EnergySpec.greenSuperlevel T c 0) :=
      ae_iff.mpr hμT.2.1
    rwa [hT₀] at hs
  -- The outer charge is supported where both Green functions vanish.
  have hpzero : (∫ y, p y ∂harmonicMeasure U c) = 0 := by
    change (∫ y, p y ∂greenHarmonicMeasure U c 0) = 0
    apply integral_frontier_constant hμU
    intro y hy
    change y ∈ frontier (EnergySpec.greenSuperlevel U c 0) at hy
    let : LocallyConnectedSpace S := sphere_locallyConnected
    rw [greenSuperlevel_zero U c hGU.1] at hy
    have hyU : y ∉ U := by
      intro hyU
      exact hy.2 (show y ∈ interior (connectedComponentIn U c) by
        rw [hGU.1.1.connectedComponentIn.interior_eq]
        exact closure_component_inter_subset hc ⟨hy.1, hyU⟩)
    have hyz : y ≠ z := fun e => hyU (e.symm ▸ hzU)
    rw [show p y = _ from greenDifference_of_ne D Y hyz,
      sphereGreen_eq_zero (fun hy' => hyU (hDU (connectedComponentIn_subset D z hy'.1))),
      sphereGreen_eq_zero (fun hy' => hyU (hDU (hYD (connectedComponentIn_subset Y z hy'.1)))),
      sub_zero]
  have hpair : dirichletPairing p g = ∫ y, p y ∂harmonicMeasure T c := by
    change EnergySpec.dirichletPairing p g = ∫ y, p y ∂EnergySpec.harmonicMeasure T c
    rw [dirichletPairing_comm p g, htest p hpEnergy]
    change (∫ y, p y ∂EnergySpec.harmonicMeasure T c) - (∫ y, p y ∂harmonicMeasure U c) = _
    rw [hpzero, sub_zero]
  change sphereGreen D z c / 2 ≤ dirichletPairing p g
  rw [hpair]
  by_cases hv : 0 < sphereGreen D z c
  · let s : ℝ := η * δ D z
    let r : ℝ := s / 8
    have hs : 0 < s := mul_pos hη hδpos
    have hr : 0 < r := by positivity
    have hsπ : s ≤ Real.pi := by
      calc
        s ≤ (1 / 2) * δ D z := mul_le_mul_of_nonneg_right hηhalf hδpos.le
        _ ≤ Real.pi := by linarith [Real.pi_pos]
    have hnear (X : Set S) (hX : X ∈ 𝒰) (hzX : z ∈ X) (hδX : δ D z ≤ δ X z)
        (y : S) (hy : 0 < dist y z) (hys : dist y z ≤ s) :
        1 < sphereGreen X z y := by
      have hys' : dist y z < a * δ X z := by
        calc
          dist y z ≤ s := hys
          _ ≤ (a / 2) * δ D z := mul_le_mul_of_nonneg_right hηa hδpos.le
          _ < a * δ D z := by nlinarith [mul_pos ha hδpos]
          _ ≤ a * δ X z := mul_le_mul_of_nonneg_left hδX ha.le
      have hexp : Real.exp 1 < k * δ X z / dist y z := by
        apply (lt_div_iff₀ hy).mpr
        calc
          Real.exp 1 * dist y z ≤ Real.exp 1 * s :=
            mul_le_mul_of_nonneg_left hys (Real.exp_pos 1).le
          _ < 2 * (Real.exp 1 * s) := by linarith [mul_pos (Real.exp_pos 1) hs]
          _ = (2 * Real.exp 1 * η) * δ D z := by dsimp [s]; ring
          _ ≤ k * δ D z := mul_le_mul_of_nonneg_right hηk hδpos.le
          _ ≤ k * δ X z := mul_le_mul_of_nonneg_left hδX hk.le
      have hlog := Real.log_lt_log (Real.exp_pos 1) hexp
      rw [Real.log_exp] at hlog
      rw [dist_comm, sphericalSpace_dist] at hy hys' hlog
      exact hlog.trans_le ((hlocal X hX z hzX).2 y hy hys').1
    have hUH := hyperbolic_of_triple hGU.1.1 hσ (htriples U hU)
    have hsym : sphereGreen U c z = sphereGreen U z c :=
      (sphereGreenSymmetric hUH hc hzU hGU.1).2
    have hcsep : s < dist c z := by
      by_contra! hcsep
      have hbig := hnear U hU hzU hδmono c (dist_pos.mpr hcnz.symm) hcsep
      rw [← hsym] at hbig
      linarith [hsmall, hγ₁]
    have hccomp : c ∈ connectedComponentIn U z := by
      have hmem : c ∈ connectedComponentIn D z \ {z} := by
        by_contra hmem
        rw [sphereGreen_eq_zero hmem] at hv
        exact (lt_irrefl 0) hv
      exact connectedComponentIn_mono z hDU hmem.1
    have hcomp := (connectedComponentIn_eq hccomp).symm
    have hzcomp : z ∈ connectedComponentIn U c := by
      rw [hcomp]
      exact mem_connectedComponentIn hzU
    have hball : Metric.ball z s ⊆ connectedComponentIn U c \ {c} := by
      intro y hy
      rw [Metric.mem_ball] at hy
      refine ⟨?_, fun e => (not_lt_of_ge hcsep.le) (by simpa only [mem_singleton_iff.mp e] using hy)⟩
      by_cases hzy : y = z
      · exact hzy.symm ▸ hzcomp
      · rw [hcomp]
        by_contra hy'
        have hbig := hnear U hU hzU hδmono y (dist_pos.mpr hzy) hy.le
        rw [sphereGreen_eq_zero (fun hy'' => hy' hy''.1)] at hbig
        linarith
    have hbound (y : S) (hy : dist y z ≤ r) : sphereGreen U c y ≤ 2 * γ :=
      (sphere_harnack_small_ball hs hsπ (sphereGreen_isLeast hGU.1).1.2.2.1
        (fun q _ => green_nonneg hGU.1 q) hball hy).trans
          (mul_le_mul_of_nonneg_left hsmall (by norm_num))
    have hTres : closure T ⊆ (Metric.closedBall z r)ᶜ := by
      intro y hy hyball
      have hyd := Metric.mem_closedBall.mp hyball
      have hync : y ≠ c := by
        intro he
        rw [he] at hyd
        dsimp [r] at hyd
        linarith
      have hge := superlevel_closure_bound hGU hM.le hy hync
      linarith [hbound y hyd]
    have hYsmall (y : S) (hy : r ≤ dist y z) : sphereGreen Y z y ≤ 1 / 2 := by
      by_contra! hlarge
      have hg : ENNReal.ofReal (1 / 2) < sphereGreenExtended Y z y := by
        have hyz : y ≠ z := by
          intro he
          simp [he] at hy
          linarith
        rw [sphereGreenExtended_of_ne hyz, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num)]
        exact hlarge
      have hdist := hLbound Y hY z hz y hg
      change sphericalDist z y ≤ _ at hdist
      rw [← sphericalSpace_dist, dist_comm] at hdist
      have hdy := (hgeom Y hY).2 z hz |>.2
      have hdd := (hgeom D hD).2 z hzD |>.1
      have hest : L * δ Y z ≤ s / 16 := calc
        L * δ Y z ≤ L * (h * R Y z) := mul_le_mul_of_nonneg_left hdy hL.le
        _ ≤ L * (h * (b₀ * R D z)) := by gcongr
        _ = η * (l * R D z) / 16 := by
          dsimp [b₀]
          field_simp
        _ ≤ s / 16 := by dsimp [s]; gcongr
      have hle := hdist.trans ((mul_le_mul_of_nonneg_left (min_le_left _ _) hL.le).trans hest)
      dsimp [r] at hy
      linarith
    -- Compare on the exterior part of the component of Y containing the pole.
    have hout (y : S) (hy : r ≤ dist y z) : sphereGreen D z y / 2 ≤ p y := by
      have hyz : y ≠ z := by
        intro he
        simp [he] at hy
        linarith
      rw [show p y = _ from greenDifference_of_ne D Y hyz]
      suffices hle : sphereGreen Y z y - (sphereGreen D z y - sphereGreen Y z y) ≤ 0 by
        linarith
      let W := connectedComponentIn Y z ∩ (Metric.closedBall z r)ᶜ
      let f := fun q => sphereGreen Y z q - (sphereGreen D z q - sphereGreen Y z q)
      have hW : IsOpen W := by
        let : LocallyConnectedSpace S := sphere_locallyConnected
        exact hGY.1.1.connectedComponentIn.inter Metric.isClosed_closedBall.isOpen_compl
      have hwY : W ⊆ connectedComponentIn Y z \ {z} := by
        intro q hq
        exact ⟨hq.1, fun e => hq.2 (mem_singleton_iff.mp e ▸ Metric.mem_closedBall_self hr.le)⟩
      have hf : SphereHarmonicOn W f := by
        have hhy := harmonic_restrict (sphereGreen_isLeast hGY.1).1.2.2.1 hW hwY
        have hhd := harmonic_restrict (sphereGreen_isLeast hGD.1).1.2.2.1 hW
          (fun q hq => ⟨connectedComponentIn_mono z hYD (hwY hq).1, (hwY hq).2⟩)
        exact sphere_harmonic_sub hhy (sphere_harmonic_sub hhd hhy)
      have hWcl : closure W ⊆ {q | r ≤ dist q z} :=
        closure_minimal (fun q hq =>
          (lt_of_not_ge (fun hle : dist q z ≤ r => hq.2 (Metric.mem_closedBall.mpr hle))).le)
          (isClosed_le continuous_const (continuous_id.dist continuous_const))
      have hmax := sphere_maximum_of_boundary hf
        (fun e => (hwY (show z ∈ W by rw [e]; exact mem_univ z)).2 rfl)
        isClosed_singleton.isOpen_compl
        (fun q hq eq => by have hqr := hWcl hq; simp [mem_singleton_iff.mp eq] at hqr; linarith)
        (hGY.2.sub (hGD.2.sub hGY.2))
      have hbd : ∀ q ∈ frontier W, f q ≤ 0 := by
        intro q hq
        have hqr : r ≤ dist q z := hWcl hq.1
        by_cases hqY : q ∈ connectedComponentIn Y z
        · have hqle : dist q z ≤ r := by
            by_contra! hgt
            exact hq.2 (show q ∈ interior W by rw [hW.interior_eq]; exact ⟨hqY, not_le.mpr hgt⟩)
          have hbG := hnear D hD hzD le_rfl q (hr.trans_le hqr) (by dsimp [r] at hqle; linarith)
          dsimp [f]
          linarith [hYsmall q hqr]
        · dsimp [f]
          rw [sphereGreen_eq_zero (fun he => hqY he.1)]
          linarith [green_nonneg hGD.1 q]
      have hle (he : dist y z = r) : f y ≤ 0 := by
        have hbG := hnear D hD hzD le_rfl y (dist_pos.mpr hyz) (by rw [he]; dsimp [r]; linarith)
        dsimp [f]
        linarith [hYsmall y hy]
      by_cases he : dist y z = r
      · exact hle he
      · by_cases hyY : y ∈ connectedComponentIn Y z
        · exact hmax hbd y ⟨hyY, not_le.mpr (lt_of_le_of_ne hy (Ne.symm he))⟩
        · rw [sphereGreen_eq_zero (fun hg => hyY hg.1)]
          linarith [green_nonneg hGD.1 y]
    have hTv : T ⊆ ({z} : Set S)ᶜ := fun y hy he => by
      have hy' := hTres (subset_closure hy)
      exact hy' (mem_singleton_iff.mp he ▸ Metric.mem_closedBall_self hr.le)
    have hcont : ContinuousOn (sphereGreen D z) (closure T) :=
      hGD.2.mono fun y hy he =>
        hTres hy (mem_singleton_iff.mp he ▸ Metric.mem_closedBall_self hr.le)
    have hsubmean : sphereGreen D z c ≤ ∫ y, sphereGreen D z y ∂harmonicMeasure T c := by
      apply greenHarmonicMeasure_submean T c 0 hGT le_rfl (sphereGreen D z)
      · rw [hT₀]
        exact hcont
      · rw [hT₀]
        exact green_subharmonic_off_pole hGD hTo (fun hzT => hTv hzT rfl)
    have hint : Integrable (sphereGreen D z) (harmonicMeasure T c) := by
      have hi := hcont.integrableOn_compact (μ := harmonicMeasure T c)
        isClosed_closure.isCompact
      rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem (hTae.mono fun _ hy => hy.1)] at hi
    have hpint : Integrable p (harmonicMeasure T c) :=
      hpcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace p)
    calc
      sphereGreen D z c / 2 ≤ (∫ y, sphereGreen D z y ∂harmonicMeasure T c) / 2 :=
        div_le_div_of_nonneg_right hsubmean (by norm_num)
      _ = ∫ y, sphereGreen D z y / 2 ∂harmonicMeasure T c := by rw [integral_div]
      _ ≤ _ := integral_mono_ae (hint.div_const _) hpint
        (hTae.mono fun y hy => hout y (le_of_lt (lt_of_not_ge (hTres hy.1))))
  · have hnon := integral_nonneg (show 0 ≤ p from hpnonneg) (μ := harmonicMeasure T c)
    linarith

end YeChenII

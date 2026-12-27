import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MRecordNormal
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MAvoid
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Normal
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.NoTrapping
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Poisson
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.ExpLaws
import Mathlib.Analysis.Complex.AbsMax

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MAdjacent
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch23.SchottkyPropagation
import Mathlib.Analysis.Complex.Schwarz
noncomputable section

open Function Metric Set Filter D12Complex
open D12Complex.SphericalLimits D12Complex.SphericalCompleteness
open scoped ENNReal Topology

namespace YeChenExp

private theorem record_norm {c : ℂ} {p : ℕ}
    (hp : Specs.YeChenExp.MRegime.StrictRecord c p) :
    (Specs.YeChenExp.Exp.b c p).toReal = ‖Specs.YeChenExp.Exp.a c p‖ := by
  suffices h : Specs.YeChenExp.Exp.b c p =
      ENNReal.ofReal ‖Specs.YeChenExp.Exp.a c p‖ by
    rw [h, ENNReal.toReal_ofReal (norm_nonneg _)]
  apply le_antisymm
  · exact Finset.inf_le (Finset.mem_Icc.mpr ⟨hp.1, le_rfl⟩)
  · apply Finset.le_inf
    intro j hj
    obtain ⟨hj1, hjp⟩ := Finset.mem_Icc.mp hj
    rcases hjp.eq_or_lt with rfl | hjp
    · exact le_rfl
    · exact hp.2.le.trans (Finset.inf_le
        (Finset.mem_Icc.mpr ⟨hj1, by omega⟩))

private theorem iterate_differentiable (c : ℂ) (n : ℕ) :
    Differentiable ℂ ((f c)^[n]) :=
  fun z => (hasDerivAt_iterate c n z).differentiableAt

private theorem normalized_bound_of_omission {L M ε : ℝ}
    (hL : 0 < L) (hM : 0 < M) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ (G : ℂ → ℂ) (β : ℂ),
      L ≤ ‖β‖ → ‖β‖ ≤ M → G 0 = 1 →
      D12Complex.HolomorphicOn (ball 0 1) G →
      (∀ z ∈ ball 0 1, G z ≠ 0 ∧ G z ≠ β) →
      ∀ z ∈ ball (0 : ℂ) η, ‖G z - 1‖ < ε := by
  let C := SchottkyControl.C (1 / L) (1 / 2)
  have hC : 0 < C := zero_lt_one.trans (SchottkyControl.constant_gt_one _ _)
  let R : ℝ := 1 / 2
  have hR : 0 < R := by norm_num [R]
  let η := min R (ε * R / (2 * C * M))
  refine ⟨η, lt_min hR (by positivity), (min_le_left _ _).trans (by norm_num [R]), ?_⟩
  intro G β hβ hβM hGzero hG hGomit z hz
  have hβpos : 0 < ‖β‖ := hL.trans_le hβ
  let F := fun z => G z / β
  have hF : D12Complex.HolomorphicOn (ball 0 1) F :=
    ⟨hG.1, fun z hz => (hG.2 z hz).div_const _⟩
  have hFzero : ‖F 0‖ ≤ 1 / L := by
    rw [show F 0 = G 0 / β from rfl, hGzero, norm_div, norm_one]
    exact one_div_le_one_div_of_le hL hβ
  have hb (w : ℂ) (hw : w ∈ closedBall (0 : ℂ) R) : ‖F w‖ ≤ C :=
    SchottkyPropagation.bound_on_half_disk 0 1 (1 / L) zero_lt_one (by positivity)
      (show ball (0 : ℂ) 1 ⊆ ball 0 1 from fun _ hz => hz) F hF
      (fun v hv => div_ne_zero (hGomit v hv).1 (norm_pos_iff.mp hβpos))
      (fun v hv h => (hGomit v hv).2
        (((div_eq_iff (norm_pos_iff.mp hβpos)).mp h).trans (one_mul _)))
      hFzero w (by simpa only [sub_zero] using mem_closedBall_zero_iff.mp hw)
  have hmap : MapsTo F (ball 0 R) (closedBall (F 0) (2 * C)) := by
    intro w hw
    change dist (F w) (F 0) ≤ 2 * C
    rw [dist_eq_norm]
    have hwC := hb w (ball_subset_closedBall hw)
    have h0C := hb 0 (mem_closedBall_self hR.le)
    exact (norm_sub_le _ _).trans (by linarith)
  have hdiff : DifferentiableOn ℂ F (ball 0 R) := fun w hw =>
    (hF.2 w (ball_subset_ball (show R ≤ 1 by norm_num [R]) hw)).differentiableWithinAt
  have hzR : z ∈ ball (0 : ℂ) R := ball_subset_ball (min_le_left _ _) hz
  have hzsmall : ‖z‖ < ε * R / (2 * C * M) :=
    (mem_ball_zero_iff.mp hz).trans_le (min_le_right _ _)
  have hdist := Complex.dist_le_div_mul_dist_of_mapsTo_ball hdiff hmap hzR
  simp only [dist_eq_norm, sub_zero, F, ← sub_div, norm_div, hGzero] at hdist
  calc
    ‖G z - 1‖ ≤ (2 * C / R * ‖z‖) * ‖β‖ := (div_le_iff₀ hβpos).mp hdist
    _ ≤ (2 * C / R * ‖z‖) * M := by gcongr
    _ < (2 * C / R * (ε * R / (2 * C * M))) * M := by gcongr
    _ = ε := by field_simp
/-- Bounds a positive harmonic function on the half-radius disk by nine
times its value at any other point of that disk. -/
private theorem harnack_half_disk {A : ℝ} (hA : 0 < A) {u : ℂ → ℝ}
    (hu : HarmonicOn (ball 0 (2 * A)) u)
    (hpos : ∀ z ∈ ball (0 : ℂ) (2 * A), 0 ≤ u z)
    {x y : ℂ} (hx : ‖x‖ ≤ A) (hy : ‖y‖ ≤ A) : u y ≤ 9 * u x := by
  have hR : 0 < 2 * A := by positivity
  have hb (z : ℂ) (hz : ‖z‖ ≤ A) : z ∈ ball (0 : ℂ) (2 * A) :=
    mem_ball_zero_iff.mpr (by linarith)
  have hlow := (harnack_disk u 0 (2*A) hR hu hpos x (hb x hx)).1
  have hupp := (harnack_disk u 0 (2*A) hR hu hpos y (hb y hy)).2
  simp only [sub_zero] at hlow hupp
  have hl : (1 : ℝ) / 3 ≤ (2 * A - ‖x‖) / (2 * A + ‖x‖) := by
    apply (le_div_iff₀ (by positivity)).2
    linarith
  have hh : (2 * A + ‖y‖) / (2 * A - ‖y‖) ≤ 3 := by
    apply (div_le_iff₀ (by linarith)).2
    linarith
  have h0 := hpos 0 (mem_ball_self hR)
  have h₁ := (mul_le_mul_of_nonneg_right hl h0).trans hlow
  have h₂ := hupp.trans (mul_le_mul_of_nonneg_right hh h0)
  linarith

private theorem omit_of_large_record_ratio {c : ℂ} (hc : c ≠ 0)
    (hnh : ¬ Specs.YeChenExp.Exp.Hyperbolic ⟨c, hc⟩)
    {p j : ℕ} (hj : 1 ≤ j) (hjp : j ≤ p)
    {δ τ : ℝ} (hδ : 0 < δ) (hτ : 0 < τ) (hτδ : τ ≤ δ)
    (havoid : ∀ z : ℂ, δ * ‖a c p‖ ≤ max ‖z‖ ‖(f c)^[p] z‖)
    (hlarge : max 1 (δ * Real.exp (9 * Real.log (1 / δ))) * ‖a c p‖ < ‖a c j‖) :
    ∃ w : ℂ, ‖w‖ = 2 ∧ ∀ z ∈ ball (0 : ℂ) 1,
      (f c)^[j] ((↑(τ * ‖a c p‖) : ℂ) * z) / a c j ≠ w := by
  let s := ‖a c p‖
  let A := ‖a c j‖
  have hp0 : 0 < p := hj.trans hjp
  have hpne : a c p ≠ 0 := iterate_ne_zero hc hp0 _
  have hjne : a c j ≠ 0 := iterate_ne_zero hc hj _
  have hs : 0 < s := norm_pos_iff.mpr hpne
  have hA : 0 < A := norm_pos_iff.mpr hjne
  have hr : 0 < δ * s := mul_pos hδ hs
  have hjlt : j < p := by
    have hle : s ≤ max 1 (δ * Real.exp (9 * Real.log (1 / δ))) * s := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (le_max_left (1 : ℝ) (δ * Real.exp (9 * Real.log (1 / δ)))) hs.le
    by_contra! h
    obtain rfl : j = p := le_antisymm hjp h
    exact (not_lt_of_ge hle) hlarge
  set T := (f c)^[p-j]
  have hT : Differentiable ℂ T := iterate_differentiable c _
  have hTne (z : ℂ) : T z ≠ 0 := iterate_ne_zero hc (by omega) z
  have hsplit (z : ℂ) : T ((f c)^[j] z) = (f c)^[p] z := by
    dsimp [T]
    rw [← iterate_add_apply, Nat.sub_add_cancel hjp]
  by_contra! hcover
  have hboundary (z : ℂ) (hz : z ∈ sphere (0 : ℂ) (2 * A)) : δ * s ≤ ‖T z‖ := by
    have hz' : ‖z‖ = 2 * A := mem_sphere_zero_iff_norm.mp hz
    have hw : ‖z / a c j‖ = 2 := by
      rw [norm_div, hz']
      exact (div_eq_iff hA.ne').mpr rfl
    obtain ⟨v, hv, hvz⟩ := hcover (z / a c j) hw
    have hvz' : (f c)^[j] ((↑(τ * s) : ℂ) * v) = z :=
      (div_left_inj' hjne).mp hvz
    have hsmall : ‖(↑(τ * s) : ℂ) * v‖ < δ * s := by
      refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right hτδ hs.le)
      have hτs := mul_pos hτ hs
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτs]
      simpa only [mul_one] using mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hv) hτs
    have hh := havoid ((↑(τ * s) : ℂ) * v)
    rw [← hsplit, hvz', le_max_iff] at hh
    exact hh.resolve_left (not_le_of_gt hsmall)
  have hlower (z : ℂ) (hz : z ∈ ball (0 : ℂ) (2 * A)) : δ * s ≤ ‖T z‖ := by
    have hinv : Differentiable ℂ (fun z => (T z)⁻¹) := hT.inv hTne
    have hh := Complex.norm_le_of_forall_mem_frontier_norm_le
      (U := ball (0 : ℂ) (2 * A)) isBounded_ball hinv.diffContOnCl
      (C := (δ * s)⁻¹) (by
        intro w hw
        rw [frontier_ball (0 : ℂ) (by positivity : 2 * A ≠ 0)] at hw
        rw [norm_inv]
        exact inv_anti₀ hr (hboundary w hw)) (subset_closure hz)
    rw [norm_inv] at hh
    exact le_of_not_gt (fun hlt => (not_lt_of_ge hh)
      (inv_strictAnti₀ (norm_pos_iff.mpr (hTne z)) hlt))
  let u := fun z => Real.log ‖T z / (↑(δ * s) : ℂ)‖
  have hu : HarmonicOn (ball 0 (2 * A)) u := by
    have hne (z : ℂ) : T z / (↑(δ * s) : ℂ) ≠ 0 :=
      div_ne_zero (hTne z) (Complex.ofReal_ne_zero.mpr hr.ne')
    simpa only [u, show {z : ℂ | T z / (↑(δ * s) : ℂ) ≠ 0} = univ from
      eq_univ_of_forall hne, inter_univ] using
      log_norm_harmonic (ball 0 (2 * A)) (fun z => T z / (↑(δ * s) : ℂ))
        ⟨isOpen_ball, fun z _ => (hT z).div_const _⟩
  have hu_formula (z : ℂ) : u z = Real.log (‖T z‖ / (δ * s)) := by
    simp only [u, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  have hpos (z : ℂ) (hz : z ∈ ball (0 : ℂ) (2 * A)) : 0 ≤ u z := by
    rw [hu_formula]
    exact Real.log_nonneg ((le_div_iff₀ hr).mpr (by simpa using hlower z hz))
  have hcenter : u (a c j) = Real.log (1 / δ) := by
    rw [hu_formula, show T (a c j) = a c p from hsplit 0]
    change Real.log (s / (δ * s)) = _
    congr 1
    field_simp
  apply no_trapping_closedBall (c := ⟨c, hc⟩) hnh (n := p-j) (x := 0) (by omega) hA
  intro z hz
  have hzn : ‖z‖ ≤ A := mem_closedBall_zero_iff.mp hz
  have hupper := harnack_half_disk hA hu hpos (x := a c j) (y := z) le_rfl hzn
  rw [hcenter, hu_formula] at hupper
  have hratio : 0 < ‖T z‖ / (δ * s) := div_pos (norm_pos_iff.mpr (hTne z)) hr
  have hval := Real.exp_le_exp.mpr hupper
  rw [Real.exp_log hratio] at hval
  apply mem_ball_zero_iff.mpr
  change ‖T z‖ < A
  calc
    ‖T z‖ ≤ Real.exp (9 * Real.log (1 / δ)) * (δ * s) := (div_le_iff₀ hr).mp hval
    _ = (δ * Real.exp (9 * Real.log (1 / δ))) * s := by ring
    _ ≤ max 1 (δ * Real.exp (9 * Real.log (1 / δ))) * s :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hs.le
    _ < A := hlarge

private theorem record_ratio_control {c : ℂ} (hc : c ≠ 0)
    (hnh : ¬ Specs.YeChenExp.Exp.Hyperbolic ⟨c, hc⟩)
    {δ τ : ℝ} (hδ : 0 < δ) (hτ : 0 < τ) (hτδ : τ ≤ δ) (hδ1 : δ ≤ 1) :
    let B := max 1 (δ * Real.exp (9 * Real.log (1 / δ)))
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ {p j : ℕ}, 1 ≤ j → j ≤ p →
      (∀ v : ℂ, δ * ‖a c p‖ ≤ max ‖v‖ ‖(f c)^[p] v‖) →
      (‖a c j‖ ≤ B * ‖a c p‖ → ∀ v : ℂ, τ * ‖a c p‖ ≤ max ‖v‖ ‖(f c)^[j] v‖) →
      ∀ z ∈ ball (0 : ℂ) η,
        ‖(f c)^[j] ((↑(τ * ‖a c p‖) : ℂ) * z) / a c j - 1‖ < 1 / 2 := by
  intro B
  have hB1 : 1 ≤ B := le_max_left _ _
  have hB : 0 < B := zero_lt_one.trans_le hB1
  let L := τ / (2 * B)
  have hL : 0 < L := by dsimp [L]; positivity
  have hL2 : L ≤ 2 := (div_le_iff₀ (by positivity : 0 < 2 * B)).mpr (by linarith)
  obtain ⟨η, hη, hη1, hclose⟩ := normalized_bound_of_omission hL
    (show (0 : ℝ) < 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num)
  refine ⟨η, hη, hη1, ?_⟩
  intro p j hj hjp hp hav
  let s := ‖a c p‖
  let G (z : ℂ) := (f c)^[j] ((↑(τ * s) : ℂ) * z) / a c j
  have ha : a c j ≠ 0 := iterate_ne_zero hc hj 0
  have hG0 : G 0 = 1 := by simp only [G, mul_zero]; exact div_self ha
  have hG : D12Complex.HolomorphicOn (ball 0 1) G :=
    ⟨isOpen_ball, fun z _ =>
      (((iterate_differentiable c j).comp
        (differentiable_id.const_mul (↑(τ * s) : ℂ))).div_const (a c j)) z⟩
  have homit : ∃ β : ℂ, L ≤ ‖β‖ ∧ ‖β‖ ≤ 2 ∧ ∀ v ∈ ball 0 1, G v ≠ β := by
    by_cases hsmall : ‖a c j‖ ≤ B * s
    · refine ⟨(L : ℂ), (Complex.norm_of_nonneg hL.le).ge,
        (Complex.norm_of_nonneg hL.le).le.trans hL2, ?_⟩
      intro v hv he
      have hs : 0 < s := norm_pos_iff.mpr (iterate_ne_zero hc (hj.trans hjp) 0)
      have ht := mul_pos hτ hs
      have hlt : ‖(↑(τ * s) : ℂ) * v‖ < τ * s := by
        rw [norm_mul, Complex.norm_of_nonneg ht.le]
        simpa only [mul_one] using mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hv) ht
      have hv' := (le_max_iff.mp (hav hsmall ((↑(τ * s) : ℂ) * v))).resolve_left hlt.not_ge
      have hgt : L < ‖G v‖ := by
        dsimp only [G]
        rw [norm_div, lt_div_iff₀ (norm_pos_iff.mpr ha)]
        calc
          L * ‖a c j‖ ≤ L * (B * s) := mul_le_mul_of_nonneg_left hsmall hL.le
          _ = τ * s / 2 := by dsimp only [L]; field_simp
          _ < τ * s := half_lt_self ht
          _ ≤ _ := hv'
      rw [he, Complex.norm_of_nonneg hL.le] at hgt
      exact lt_irrefl _ hgt
    · obtain ⟨w, hw, ho⟩ := omit_of_large_record_ratio hc hnh hj hjp hδ hτ hτδ hp
        (lt_of_not_ge hsmall)
      exact ⟨w, hL2.trans hw.ge, hw.le, ho⟩
  obtain ⟨β, hβ, hβ', ho⟩ := homit
  exact hclose G β hβ hβ' hG0 hG fun v hv =>
    ⟨div_ne_zero (iterate_ne_zero hc hj _) ha, ho v hv⟩

private theorem normal_at_records {c : ℂ} {μ : ℂ → ℂ}
    (hreg : Specs.YeChenExp.MRegime.MRegime c μ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    (hav₀ : ∀ p, Specs.YeChenExp.MRegime.StrictRecord c p →
      ∀ j, 1 ≤ j → j ≤ p → ∀ z : ℂ,
        δ * (b c p).toReal ≤ max ‖z‖ ‖(f c)^[j] z‖) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ p, Specs.YeChenExp.MRegime.StrictRecord c p →
      ∀ j, 1 ≤ j → j ≤ p → ∀ z ∈ ball (0 : ℂ) η,
        ‖(f c)^[j] ((↑(δ * (b c p).toReal) : ℂ) * z) / a c j - 1‖ < 1 / 2 := by
  have hc : c ≠ 0 := hreg.1.1
  have hnh : ¬ Specs.YeChenExp.Exp.Hyperbolic ⟨c, hc⟩ :=
    not_hyperbolic_of_all_repelling hreg.1.2.2.1
  obtain ⟨η, hη, hη1, hclose⟩ := record_ratio_control hc hnh hδ hδ le_rfl hδ1.le
  refine ⟨η, hη, hη1, ?_⟩
  intro p hp j hj hjp
  have hp' := hav₀ p hp
  have hb : (b c p).toReal = ‖a c p‖ := record_norm hp
  rw [hb] at hp' ⊢
  exact hclose hj hjp (hp' p hp.1 le_rfl) (fun _ => hp' j hj hjp)

theorem record_normal_conditional :
    Specs.YeChenExp.MAvoid.disk_avoidance_type →
      Specs.YeChenExp.MRecordNormal.record_normal_type := by
  intro diskAvoid c μ hreg
  obtain ⟨δ, hd, hav⟩ := diskAvoid c μ hreg
  have ht : 0 < min δ (1 / 2) := lt_min hd (by norm_num)
  have ht₁ : min δ (1 / 2) < 1 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨η, hη, hη₁, hb⟩ := normal_at_records hreg ht ht₁
    (fun p _ j hj hjp z => (mul_le_mul_of_nonneg_right (min_le_left _ _) ENNReal.toReal_nonneg).trans
      (hav p j hj hjp z))
  exact ⟨min δ (1 / 2), η, ht, ht₁, hη, hη₁, hb⟩

open private return_scales_on_support from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MAdjacent
open private compact_or_support from
  MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MCompactWitness
open private compact_witness_impossible from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.M121

theorem _root_.«YeChenExp».«record_normal» : _root_.«Specs».«YeChenExp».«MRecordNormal».«record_normal_type» := by
  intro c μ hc
  rcases compact_or_support hc.1 with ⟨⟨d⟩⟩ | ⟨S, hS, hpos, hgood⟩
  · exact (compact_witness_impossible d).elim
  obtain ⟨_, δ, _, hd, hd₁, _, hav⟩ := return_scales_on_support hc hS hpos hgood
  obtain ⟨η, hη, hη₁, hb⟩ := normal_at_records hc hd hd₁
    (fun p hp j hj hjp z => hav p hp.1 j hj (Nat.le_succ_of_le hjp) z)
  exact ⟨δ, η, hd, hd₁, hη, hη₁, hb⟩

end YeChenExp

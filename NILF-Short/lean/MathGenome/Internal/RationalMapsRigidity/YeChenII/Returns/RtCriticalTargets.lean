import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtCriticalTargets
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.Lag
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Maps
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Proper
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Koebe
import Mathlib.Analysis.Convex.Contractible
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Quarter
import Batteries.Tactic.OpenPrivate

noncomputable section

open Set Filter Function Metric Topology
open scoped Topology

namespace YeChenII

open GermSpec (Holomorphic degree criticalPoints)
open private coordinate_degree_id analytic_germ from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs

private theorem iterateHolomorphic {d : ℕ} (f : Rat d) (k : ℕ) :
    Holomorphic (M := .sphere) (N := .sphere) univ (f.val^[k]) := by
  obtain ⟨g, hg⟩ := rat_iterate f k
  change g.val = f.val^[k] at hg
  rw [← hg]
  exact rat_holomorphic g

private theorem iterateComponentwiseNonconstant {d : ℕ} (f : Rat d) (k : ℕ) :
    GermSpec.ComponentwiseNonconstant (univ : Set DiskSpec.S) (f.val^[k]) := by
  obtain ⟨g, hg⟩ := rat_iterate f k
  change g.val = f.val^[k] at hg
  rw [← hg]
  apply Proper.sphere_componentwiseNonconstant
  by_contra! h
  exact rat_nonconstant g ⟨g.val DiskSpec.sphereInfty, funext fun x => h x DiskSpec.sphereInfty⟩

-- The local-degree chain rule locates a critical point along the orbit.
private theorem criticalIterateImage {d : ℕ} (f : Rat d) (k : ℕ) (x : DiskSpec.S)
    (hx : x ∈ criticalPoints (M := .sphere) (N := .sphere) univ (f.val^[k])) :
    ∃ c ∈ DegreeDefsSpec.criticalSet univ f.val, ∃ t : ℕ,
      1 ≤ t ∧ t ≤ k ∧ (f.val^[t]) c = (f.val^[k]) x := by
  induction k generalizing x with
  | zero =>
    have h : 1 < degree (M := .sphere) (N := .sphere) id x := hx.2
    simp only [GermSpec.degree, id_eq] at h
    rw [coordinate_degree_id (Germs.chart_valid .sphere x) (Germs.chart_valid .sphere x)] at h
    exact (lt_irrefl _ h).elim
  | succ k ih =>
    rw [iterate_succ] at hx ⊢
    have hd := Germs.degree_comp (M := .sphere) (N := .sphere) (P := .sphere)
      (U := univ) (V := univ) (f := f.val) (g := f.val^[k]) (x := x)
      (rat_holomorphic f) (iterateHolomorphic f k)
      (mapsTo_univ _ _) (by simpa using iterateComponentwiseNonconstant f 1)
      (iterateComponentwiseNonconstant f k) (mem_univ x)
    have hx' := hx.2
    rw [hd] at hx'
    by_cases hc : 1 < degree (M := .sphere) (N := .sphere) f.val x
    · exact ⟨x, ⟨mem_univ _, hc⟩, k + 1, by omega, le_rfl, iterate_succ_apply _ _ _⟩
    · have hz : 1 < degree (M := .sphere) (N := .sphere) (f.val^[k]) (f.val x) := by
        by_contra! hz
        exact (not_lt_of_ge (show _ ≤ 1 from (Nat.mul_le_mul (by omega : degree (M := .sphere) (N := .sphere) f.val x ≤ 1) hz))) hx'
      obtain ⟨c, hc, t, ht, htk, he⟩ := ih (f.val x) ⟨mem_univ _, hz⟩
      exact ⟨c, hc, t, ht, htk.trans (Nat.le_succ k), he⟩

private theorem targetCenterExp (v : ℂ) (hv : ‖v‖ = 1) (j : ℤ) :
    Complex.exp (-(Complex.I * (((2 * (j : ℝ) + 1) * Real.pi - v.arg : ℝ) : ℂ))) =
      -v := by
  have hv' : Complex.exp ((v.arg : ℂ) * Complex.I) = v := by
    simpa [hv] using Complex.norm_mul_exp_arg_mul_I v
  have hj : Complex.exp (-(j : ℂ) * (2 * Real.pi * Complex.I)) = 1 :=
    Complex.exp_eq_one_iff.mpr ⟨-j, by push_cast; ring⟩
  rw [show -(Complex.I * (((2 * (j : ℝ) + 1) * Real.pi - v.arg : ℝ) : ℂ)) =
    (v.arg : ℂ) * Complex.I + (-(Real.pi : ℂ) * Complex.I +
      (-(j : ℂ) * (2 * Real.pi * Complex.I))) by push_cast; ring,
    Complex.exp_add, Complex.exp_add, hj, mul_one,
    show -(Real.pi : ℂ) * Complex.I = -((Real.pi : ℂ) * Complex.I) by ring,
    Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one, hv']
  ring

private def affineFinite (y s : ℂ) (z : ℂ) : DiskSpec.S :=
  DiskSpec.sphereFinite (y + s * z)

private def affineCoordinate (y s : ℂ) (w : DiskSpec.S) : ℂ :=
  (D12Complex.finiteCoordinate w - y) / s

private theorem affineFinite_embedding (y s : ℂ) (hs : s ≠ 0) :
    IsOpenEmbedding (affineFinite y s) := by
  let H := (Homeomorph.mulLeft₀ s hs).trans (Homeomorph.addLeft y)
  exact (OnePoint.isOpenEmbedding_coe (X := ℂ)).comp H.isOpenEmbedding

private theorem affineFinite_coordinate (y s : ℂ) (hs : s ≠ 0)
    {w : DiskSpec.S} (hw : w ≠ DiskSpec.sphereInfty) :
    affineFinite y s (affineCoordinate y s w) = w := by
  cases w using OnePoint.rec with
  | infty => exact (hw rfl).elim
  | coe z =>
    change DiskSpec.sphereFinite (y + s * ((z - y) / s)) = DiskSpec.sphereFinite z
    rw [mul_div_cancel₀ _ hs, add_sub_cancel]

private theorem affineCoordinate_finite (y s : ℂ) (hs : s ≠ 0) (z : ℂ) :
    affineCoordinate y s (affineFinite y s z) = z := by
  change (y + s * z - y) / s = z
  rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hs]

private theorem affineCoordinate_differentiable {U : Set DiskSpec.S} {g : DiskSpec.S → DiskSpec.S}
    (hg : Holomorphic (M := .sphere) (N := .sphere) U g)
    {y s : ℂ} {z : ℂ} (hz : affineFinite y s z ∈ U)
    (hgz : g (affineFinite y s z) ≠ DiskSpec.sphereInfty) :
    DifferentiableAt ℂ (fun u => affineCoordinate y s (g (affineFinite y s u))) z := by
  have h := ((Germs.holomorphic_iff (M := .sphere) (N := .sphere) U g).mp hg).2 _ hz |>.2
    D12Complex.SphereCoordinate.finite D12Complex.SphereCoordinate.finite
    (OnePoint.coe_ne_infty _) hgz
  have hd : DifferentiableAt ℂ (fun w => D12Complex.finiteCoordinate (g (DiskSpec.sphereFinite w)))
      (y + s * z) := h.differentiableAt
  exact (((hd.comp z (by fun_prop : DifferentiableAt ℂ (fun u : ℂ => y + s * u) z)).sub
    (differentiableAt_const y)).div_const s)

private theorem affineFinite_holomorphic {U : Set ℂ} {K : ℂ → ℂ}
    (hK : DiskSpec.HolomorphicOn U K) (y s : ℂ) :
    Holomorphic (M := .plane) (N := .sphere) U (affineFinite y s ∘ K) := by
  refine (Germs.holomorphic_iff (M := .plane) (N := .sphere) U _).mpr ⟨hK.1, ?_⟩
  intro z hz
  have hd : ∀ w ∈ U, DifferentiableAt ℂ (fun u => y + s * K u) w :=
    fun w hw => (differentiableAt_const y).add ((differentiableAt_const s).mul (hK.2 w hw))
  have ha : AnalyticAt ℂ (fun u => y + s * K u) z :=
    DifferentiableOn.analyticAt (fun w hw => (hd w hw).differentiableWithinAt) (hK.1.mem_nhds hz)
  refine ⟨OnePoint.isOpenEmbedding_coe.continuous.continuousAt.comp (hd z hz).continuousAt, ?_⟩
  intro c e _ he
  cases c
  cases e with
  | finite =>
    exact analytic_germ.mpr ha
  | reciprocal =>
    have hn : y + s * K z ≠ 0 := fun h => he (congrArg DiskSpec.sphereFinite h)
    exact analytic_germ.mpr (ha.inv hn)

private theorem inverseOnAffineDisk {d : ℕ} (f : Rat d) {y s a : ℂ} (hs : s ≠ 0)
    {r : ℝ} (hr : 0 < r)
    (hinfty : DiskSpec.sphereInfty ∈ DegreeDefsSpec.criticalSet univ f.val)
    {N k : ℕ} (hk : 1 ≤ k) (hkN : k ≤ N)
    (havoid : ∀ c ∈ DegreeDefsSpec.criticalSet univ f.val, ∀ t : ℕ,
      1 ≤ t → t ≤ N → (f.val^[t]) c ∉ affineFinite y s '' ball a r)
    {x : ℂ} (hx : (f.val^[k]) (affineFinite y s x) = affineFinite y s a) :
    ∃ K : ℂ → ℂ, K a = x ∧ DiskSpec.UnivalentOn (ball a r) K ∧
      ∀ z ∈ ball a r, (f.val^[k]) (affineFinite y s (K z)) = affineFinite y s z := by
  let V := affineFinite y s '' ball a r
  have he := affineFinite_embedding y s hs
  have hV : IsOpen V := he.isOpenMap _ isOpen_ball
  have hVc : IsSimplyConnected V := he.isEmbedding.isSimplyConnected_image.mpr (by
    let : ContractibleSpace (ball a r) :=
      (convex_ball a r).contractibleSpace ⟨a, mem_ball_self hr⟩
    exact (inferInstance : SimplyConnectedSpace (ball a r)))
  -- The avoided disk contains no critical value of this iterate.
  have hhol := iterateHolomorphic f k
  have hsub : V ⊆ univ \ ProperSpec.CriticalValues (M := .sphere) (N := .sphere)
      univ (f.val^[k]) := by
    intro z hz
    refine ⟨mem_univ _, ?_⟩
    rintro ⟨w, hw, rfl⟩
    obtain ⟨c, hc, t, ht, htk, he⟩ := criticalIterateImage f k w hw
    exact havoid c hc t ht (htk.trans hkN) (he ▸ hz)
  have hx' : (f.val^[k]) (affineFinite y s x) ∈ V := by
    rw [hx]; exact mem_image_of_mem _ (mem_ball_self hr)
  obtain ⟨_,g,_,_,hga,hg,_,_,_,hright⟩ :=
    Proper.pointed_inverse hhol (iterateComponentwiseNonconstant f k)
      isOpen_univ isConnected_univ (Proper.sphere_proper hhol) hV hVc hsub (mem_univ _) hx'
  have hfinite (z : DiskSpec.S) (hz : z ∈ V) : g z ≠ DiskSpec.sphereInfty := by
    intro hz'
    apply havoid _ hinfty k hk hkN
    rwa [← hz', hright hz]
  let K := fun z => affineCoordinate y s (g (affineFinite y s z))
  have hK : ∀ z ∈ ball a r, (f.val^[k]) (affineFinite y s (K z)) = affineFinite y s z := by
    intro z hz
    have hzV : affineFinite y s z ∈ V := mem_image_of_mem _ hz
    exact (congrArg (f.val^[k]) (affineFinite_coordinate y s hs (hfinite _ hzV))).trans (hright hzV)
  refine ⟨K, ?_, ⟨⟨isOpen_ball, fun z hz => ?_⟩, ?_⟩, hK⟩
  · rw [hx] at hga
    change affineCoordinate y s (g (affineFinite y s a)) = x
    rw [hga, affineCoordinate_finite y s hs]
  · exact affineCoordinate_differentiable hg (mem_image_of_mem _ hz)
      (hfinite _ (mem_image_of_mem _ hz))
  · intro z hz w hw heq
    exact he.injective ((hK z hz).symm.trans ((congrArg ((f.val^[k]) ∘ affineFinite y s) heq).trans
      (hK w hw)))

/-- In the coordinate a + t + z the real model takes one step from t to
    t - h with h = ε exp t. Its linear contraction absorbs the quadratic
    term in the transverse error z. -/
private theorem stepError {a v z w : ℂ} {t ε h : ℝ} (ha : Complex.exp (-a) = -v)
    (he : h = ε * Real.exp t) (hh : 0 ≤ h) (hh' : h ≤ 1) (hz : ‖z‖ ≤ 1/2)
    (hfit : ‖w - (a + t + z) - (ε : ℂ) * v * Complex.exp (a + t + z)‖ ≤ ε/1000000) :
    ‖w - (a + ((t - h : ℝ) : ℂ))‖ ≤ (1-h/2)*‖z‖ + ε/1000000 := by
  have hs : v * Complex.exp a = -1 := by
    rw [← neg_eq_iff_eq_neg.mpr ha, neg_mul, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have ht : (ε : ℂ) * v * Complex.exp (a + t + z) = -(h : ℂ) * Complex.exp z := by
    rw [Complex.exp_add, Complex.exp_add, ← Complex.ofReal_exp, he, Complex.ofReal_mul,
      ← mul_assoc, ← mul_assoc, mul_assoc (ε : ℂ) v, hs]
    ring
  rw [ht] at hfit
  let E := w - (a + t + z) - -(h : ℂ) * Complex.exp z
  have heq : w - (a + ((t - h : ℝ) : ℂ)) =
      ((1-h : ℝ) : ℂ)*z - (h : ℂ)*(Complex.exp z - 1 - z) + E := by
    dsimp [E]; push_cast; ring
  rw [heq]
  refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans ?_) hfit)
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.mpr hh'), Real.norm_of_nonneg hh]
  have he' : ‖Complex.exp z - 1 - z‖ ≤ ‖z‖/2 :=
    (Complex.norm_exp_sub_one_sub_id_le (by linarith : ‖z‖ ≤ 1)).trans (by
      nlinarith [norm_nonneg z])
  linarith [mul_le_mul_of_nonneg_left he' hh]

private theorem stepDrift {t h ε : ℝ} (he : h = ε * Real.exp t) (hh : 0 ≤ h)
    (hh' : h ≤ 1/1000000) :
    Real.exp (-t) + ε ≤ Real.exp (-(t - h)) ∧
    Real.exp (-(t - h)) ≤ Real.exp (-t) + ε * (1000001/1000000) := by
  have h1 : Real.exp (-t) * h = ε := by
    rw [he, mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have h2 : Real.exp h ≤ 1 + h * (1000001/1000000) := by
    have h3 := Real.norm_exp_sub_one_sub_id_le (x := h)
      (by rw [Real.norm_of_nonneg hh]; linarith)
    rw [Real.norm_eq_abs, Real.norm_of_nonneg hh] at h3
    nlinarith [(abs_le.mp h3).2]
  rw [neg_sub, sub_eq_neg_add, Real.exp_add]
  constructor
  · linarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp h) (Real.exp_pos (-t)).le]
  · linarith [mul_le_mul_of_nonneg_left h2 (Real.exp_pos (-t)).le]

/-- Starting near the horizontal ray, shadow the real Euler orbit
    from an initial error u. In exponential coordinates its increment is between ε and
    1.000001 ε. No inverse branches are needed in this step. -/
private theorem forwardStep (F : DiskSpec.S → DiskSpec.S) (E : ℂ → DiskSpec.S)
    {a v : ℂ} {ε B : ℝ} (ha : Complex.exp (-a) = -v)
    (hε : 0 < ε) (hB : 10 ≤ B) (hsmall : ε * Real.exp B ≤ 1/1000000)
    (hfit : ∀ z ∈ closedBall a (B+3), ∃ w : ℂ,
      F (E z) = E w ∧ ‖w - z - (ε : ℂ) * v * Complex.exp z‖ ≤ ε/1000000)
    (x : ℝ) (hx : 0 ≤ x) (hxb : x ≤ B)
    (u : ℂ) (hu : ‖u‖ ≤ 1/10) (k : ℕ) (hk : k * ε ≤ 1) :
    ∃ (t : ℝ) (z : ℂ), (F^[k]) (E (a + x + u)) = E (a + t + z) ∧
      t ≤ x ∧ ‖z‖ ≤ Real.exp ((t-x)/2) * ‖u‖ + k * ε / 1000000 ∧ Real.exp (-x) + k * ε ≤ Real.exp (-t) ∧
      Real.exp (-t) ≤ Real.exp (-x) + k * ε * (1000001/1000000) := by
  induction k with
  | zero => exact ⟨x, u, by simp⟩
  | succ k ih =>
    have hk' : (k : ℝ) * ε ≤ 1 := by push_cast at hk; linarith
    obtain ⟨t,z, hF, ht, hz, hlo, hhi⟩ := ih hk'
    let h := ε * Real.exp t
    have hh : 0 ≤ h := by dsimp [h]; positivity
    have hh' : h ≤ 1/1000000 :=
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (ht.trans hxb)) hε.le).trans hsmall
    have hhx : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have ht' : ‖(t : ℂ)‖ ≤ B := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith [Real.add_one_le_exp (-t)]
    have hdec : Real.exp ((t-x)/2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hzn : ‖z‖ ≤ 1/2 := by
      linarith [mul_le_mul_of_nonneg_right hdec (norm_nonneg u)]
    have hmem : a + (t : ℂ) + z ∈ closedBall a (B+3) := by
      rw [mem_closedBall, dist_eq_norm, add_assoc, add_sub_cancel_left]
      exact (norm_add_le _ _).trans (by linarith)
    obtain ⟨w, hw, he⟩ := hfit _ hmem
    have he' := stepError ha (t := t) (h := h) rfl hh (by linarith) hzn he
    obtain ⟨hlo', hhi'⟩ := stepDrift (t := t) (ε := ε) (h := h) rfl hh hh'
    refine ⟨t-h, w - (a + ((t-h : ℝ) : ℂ)), ?_, by linarith, ?_, ?_, ?_⟩
    · rw [iterate_succ_apply', hF, hw, add_sub_cancel]
    · have hedec : (1-h/2) * Real.exp ((t-x)/2) ≤ Real.exp ((t-h-x)/2) := by
        rw [show (t-h-x)/2 = -(h/2)+(t-x)/2 by ring, Real.exp_add]
        exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (-(h/2))])
          (Real.exp_pos _).le
      have herr : (1-h/2) * (k * ε / 1000000) ≤ k * ε / 1000000 :=
        mul_le_of_le_one_left (by positivity) (by linarith)
      have hl := mul_le_mul_of_nonneg_left hz (show 0 ≤ 1-h/2 by linarith)
      rw [mul_add, ← mul_assoc] at hl
      push_cast at he' ⊢
      linarith [mul_le_mul_of_nonneg_right hedec (norm_nonneg u)]
    · push_cast; linarith
    · push_cast; linarith

/-- A two-point test for a critical orbit. Only a local affine formula near b is
needed. The omission and the differential estimate are finite-time hypotheses. -/
private theorem two_point_critical_orbit {d : ℕ} (f : Rat d) {y s a b : ℂ} (hs : s ≠ 0)
    (hinfty : DiskSpec.sphereInfty ∈ DegreeDefsSpec.criticalSet univ f.val)
    {k : ℕ} (hk : 1 ≤ k) {r : ℝ} (hr : 0 < r)
    (H : ℂ → ℂ)
    (hrep : ∀ᶠ z in 𝓝 b, (f.val^[k]) (affineFinite y s z) = affineFinite y s (H z))
    (homit : (f.val^[k]) (affineFinite y s a) ∉ affineFinite y s '' ball (H b) r)
    (hd : DifferentiableAt ℂ H b)
    (hsmall : 4 * dist a b * ‖deriv H b‖ < r) :
    ∃ c ∈ DegreeDefsSpec.criticalSet univ f.val, ∃ t : ℕ, 1 ≤ t ∧ t ≤ k ∧
      (f.val^[t]) c ∈ affineFinite y s '' ball (H b) r := by
  by_contra! hno
  obtain ⟨K,hKb,hK,hid⟩ := inverseOnAffineDisk f hs hr hinfty hk le_rfl hno
    hrep.self_of_nhds
  have dw := hK.1.2 (H b) (mem_ball_self hr)
  have eq : H ∘ K =ᶠ[𝓝 (H b)] id := by
    have he : Tendsto K (𝓝 (H b)) (𝓝 b) := by
      have ht := dw.continuousAt.tendsto
      rwa [hKb] at ht
    filter_upwards [he.eventually hrep, ball_mem_nhds (H b) hr] with z hz hzr
    exact (affineFinite_embedding y s hs).injective (hz.symm.trans (hid z hzr))
  have mul : deriv H b * deriv K (H b) = 1 := by
    have h : DifferentiableAt ℂ H (K (H b)) := hKb.symm ▸ hd
    simpa only [deriv_comp _ h dw, hKb, deriv_id] using eq.deriv_eq
  have bound : dist a b < r * ‖deriv K (H b)‖ / 4 := by
    have he : ‖deriv H b‖ * ‖deriv K (H b)‖ = 1 := by rw [← norm_mul, mul, norm_one]
    have hp : 0 < ‖deriv K (H b)‖ := norm_pos_iff.mpr (right_ne_zero_of_mul_eq_one mul)
    have := mul_lt_mul_of_pos_right hsmall hp
    rw [mul_assoc, he] at this
    linarith
  have ha : a ∈ ball (K (H b)) (r * ‖deriv K (H b)‖ / 4) := by
    rwa [mem_ball, hKb]
  obtain ⟨u,hu,hu'⟩ := quarter K (H b) r hr hK ha
  exact homit ⟨u,hu,by rw [← hu', hid u hu]⟩

/-- One orbit escapes the target and the nearby disk at a+40 is compressed.
Only the time-one map is used. -/
private theorem twoSamples (F : DiskSpec.S → DiskSpec.S) (E : ℂ → DiskSpec.S)
    {a v : ℂ} {ε : ℝ} (ha : Complex.exp (-a) = -v)
    (hε : 0 < ε) (hsmall : ε * Real.exp 40 ≤ 1/1000000)
    (hfit : ∀ z ∈ closedBall a (40+3), ∃ w : ℂ,
      F (E z) = E w ∧ ‖w - z - (ε : ℂ) * v * Complex.exp z‖ ≤ ε/1000000) :
    let L := ⌊1 / ε⌋₊
    (∃ y : ℂ, 1/10 ≤ dist y a ∧ (F^[L]) (E a) = E y) ∧
    ∀ x ∈ closedBall (a+40) (1/10), ∃ y ∈ closedBall a (1/100000), (F^[L]) (E x) = E y := by
  intro L
  have he : ε ≤ 1/1000000 :=
    (le_mul_of_one_le_right hε.le (Real.one_le_exp_iff.mpr (by norm_num))).trans hsmall
  have hlo : 999999/1000000 ≤ (L : ℝ) * ε := by
    have := (div_lt_iff₀ hε).mp (Nat.lt_floor_add_one (1 / ε))
    dsimp [L]; linarith
  have hhi : (L : ℝ) * ε ≤ 1 := (le_div_iff₀ hε).mp (Nat.floor_le (by positivity))
  have decay {x : ℝ} (h : x ≤ -19) : Real.exp x ≤ 1/500000 := by
    have he1 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    have he19 : 500000 ≤ Real.exp 19 := by
      have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) he1 19
      rw [← Real.exp_nat_mul] at this
      norm_num at this
      linarith
    rw [show x = -(-x) by ring, Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (he19.trans (Real.exp_le_exp.mpr (by linarith)))
  have step := forwardStep F E ha hε (by norm_num : (10:ℝ) ≤ 40) hsmall hfit
  constructor
  · obtain ⟨t,z,hz,_,hn,ht,_⟩ := step 0 le_rfl (by norm_num) 0 (by norm_num) L hhi
    simp only [neg_zero, Real.exp_zero, Complex.ofReal_zero, add_zero, norm_zero,
      mul_zero, zero_add] at ht hz hn
    have ht' := mul_le_mul_of_nonneg_left ht (Real.exp_pos t).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at ht'
    refine ⟨_, ?_, hz⟩
    rw [dist_eq_norm, add_assoc, add_sub_cancel_left]
    have h' := norm_sub_le ((t : ℂ) + z) z
    rw [add_sub_cancel_right, Complex.norm_real, Real.norm_eq_abs] at h'
    nlinarith [neg_le_abs t, Real.add_one_le_exp t,
      mul_le_mul_of_nonneg_right hlo (Real.exp_pos t).le]
  · intro x hx
    rw [mem_closedBall, dist_eq_norm] at hx
    obtain ⟨t,z,hz,_,hn,ht,ht'⟩ := step 40 (by norm_num) le_rfl _ hx L hhi
    have hu := mul_le_mul_of_nonneg_left ht (Real.exp_pos t).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hu
    have hb : ‖(t : ℂ)‖ ≤ 1/200000 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor
      · linarith [decay (x := -40) (by norm_num), Real.add_one_le_exp (-t)]
      · nlinarith [Real.add_one_le_exp t, mul_le_mul_of_nonneg_right hlo (Real.exp_pos t).le,
          mul_pos (Real.exp_pos t) (Real.exp_pos (-40))]
    have htop := hb
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le] at htop
    have hu' := mul_le_mul_of_nonneg_right (decay (x := (t-40)/2) (by linarith))
      (norm_nonneg (x-(a+40)))
    push_cast at hz hn
    rw [add_sub_cancel] at hz
    refine ⟨_, ?_, hz⟩
    rw [mem_closedBall, dist_eq_norm, add_assoc, add_sub_cancel_left]
    exact (norm_add_le _ _).trans (by linarith)
/-- Critical targets by the two-point test, using a finite Cauchy bound. -/
theorem criticalTargets : RtCriticalTargetsSpec.criticalTargets_type := by
  intro ι d l f y s hs p ε v m hdata hpos hlim hv hfit j
  let a := Complex.I * (((2 * (j : ℝ) + 1) * Real.pi - v.arg : ℝ) : ℂ)
  let b := a + 40
  have hsmall := hlim.eventually_lt_const (show (0:ℝ) < (1/1000000) / Real.exp 40 by positivity)
  filter_upwards [hpos, hsmall, hlim.eventually_lt_const one_pos,
    hfit (closedBall a (40+3)) (isCompact_closedBall _ _) (1/1000000) (by norm_num)]
    with n hn he he1 hlocal
  let L := ⌊1 / ε n⌋₊
  let k := p n * L
  have hL : 1 ≤ L := (Nat.le_floor_iff (by positivity)).mpr (by
    rw [Nat.cast_one, le_div_iff₀ hn, one_mul]
    exact he1.le)
  let E := affineFinite (y n) (s n)
  have hflow := twoSamples (f.val^[p n]) E (targetCenterExp v hv j) hn
    ((lt_div_iff₀ (Real.exp_pos 40)).mp he).le (by
      intro z hz
      obtain ⟨h₁, h₂⟩ := hlocal z hz
      refine ⟨m n z, ?_, by linarith⟩
      apply_fun LagSpec.affineLagChart (y n) (s n) (hs n) at h₁
      exact (Equiv.apply_symm_apply _ _).symm.trans h₁)
  dsimp only at hflow
  rw [← iterate_mul] at hflow
  obtain ⟨⟨x,hx,hFx⟩,hnear⟩ := hflow
  let H := fun u => affineCoordinate (y n) (s n) ((f.val^[k]) (E u))
  have data : ∀ z ∈ closedBall b (1/10), (f.val^[k]) (E z) = E (H z) ∧
      DifferentiableAt ℂ H z ∧ ‖H z - a‖ ≤ 1/100000 := by
    intro z hz
    obtain ⟨w,hw,hw'⟩ := hnear z hz
    have e : H z = w := by dsimp [H,k,L]; rw [hw', affineCoordinate_finite _ _ (hs n)]
    refine ⟨e.symm ▸ hw', affineCoordinate_differentiable (iterateHolomorphic f k)
      (mem_univ _) ?_, ?_⟩
    · rw [show (f.val^[k]) (affineFinite (y n) (s n) z) = E w from hw']
      exact OnePoint.coe_ne_infty _
    · rw [e, ← dist_eq_norm]; exact hw
  have bd := data b (mem_closedBall_self (by norm_num))
  have hsub : ball (H b) (1/20) ⊆ ball a (1/10) := by
    intro z hz
    exact (dist_triangle z (H b) a).trans_lt (by
      linarith [mem_ball.mp hz, show dist (H b) a ≤ 1/100000 by rw [dist_eq_norm]; exact bd.2.2])
  have homit : (f.val^[k]) (E a) ∉ E '' ball (H b) (1/20) := by
    rintro ⟨w,hw,hw'⟩
    have : w = x := (affineFinite_embedding _ _ (hs n)).injective (hw'.trans hFx)
    exact (not_lt_of_ge hx) (this ▸ mem_ball.mp (hsub hw))
  have sm : 4 * dist a b * ‖deriv H b‖ < 1/20 := by
    have hc := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
      (f := fun u => H u - a) (c := b) (R := 1/10) (C := 1/100000) (by norm_num)
      (DifferentiableOn.diffContOnCl (by
        rw [closure_ball _ (by norm_num : (1/10:ℝ) ≠ 0)]
        exact fun z hz => ((data z hz).2.1.sub_const a).differentiableWithinAt))
      (fun z hz => (data z (sphere_subset_closedBall hz)).2.2)
    rw [deriv_sub_const] at hc
    have : dist a b = 40 := by
      rw [dist_comm, dist_eq_norm, show b = a+40 by rfl, add_sub_cancel_left]; norm_num
    rw [this]; linarith
  obtain ⟨c, hc, t, ht, ht', hmem⟩ := two_point_critical_orbit f (hs n) hdata.2.1
    (Nat.mul_pos (hdata.2.2.2 n) hL) (by norm_num : (0:ℝ) < 1/20) H
    (by filter_upwards [closedBall_mem_nhds b (by norm_num : (0:ℝ) < 1/10)]
        with z hz using (data z hz).1) homit bd.2.1 sm
  exact ⟨c,hc,t,ht,ht'.trans (Nat.mul_le_mul_left _ (Nat.floor_mono
    (by gcongr; norm_num))), Set.image_mono hsub hmem⟩




end YeChenII

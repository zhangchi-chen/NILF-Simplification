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
    (he : h = ε * Real.exp t) (hh : 0 ≤ h) (hh' : h ≤ 1) (hz : ‖z‖ ≤ 1)
    (hfit : ‖w - (a + t + z) - (ε : ℂ) * v * Complex.exp (a + t + z)‖ ≤ ε/1000) :
    ‖w - (a + ((t - h : ℝ) : ℂ))‖ ≤ ‖z‖ + ε/1000 := by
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
  have he' := (Complex.norm_exp_sub_one_sub_id_le hz).trans (sq_le (norm_nonneg z) hz)
  linarith [mul_le_mul_of_nonneg_left he' hh]

private theorem stepDrift {t h ε : ℝ} (he : h = ε * Real.exp t) (hh : 0 ≤ h)
    (hh' : h ≤ 1/1000) :
    Real.exp (-t) + ε ≤ Real.exp (-(t - h)) ∧
    Real.exp (-(t - h)) ≤ Real.exp (-t) + ε * (1001/1000) := by
  have h1 : Real.exp (-t) * h = ε := by
    rw [he, mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have h2 : Real.exp h ≤ 1 + h * (1001/1000) := by
    have h3 := Real.norm_exp_sub_one_sub_id_le (x := h)
      (by rw [Real.norm_of_nonneg hh]; linarith)
    rw [Real.norm_eq_abs, Real.norm_of_nonneg hh] at h3
    nlinarith [(abs_le.mp h3).2]
  rw [neg_sub, sub_eq_neg_add, Real.exp_add]
  constructor
  · linarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp h) (Real.exp_pos (-t)).le]
  · linarith [mul_le_mul_of_nonneg_left h2 (Real.exp_pos (-t)).le]

/-- Starting on a bounded horizontal segment, shadow the real Euler
    orbit. In exponential coordinates its increment is between ε and
    1.001 ε. No inverse branches are needed in this step. -/
private theorem forwardStep (F : DiskSpec.S → DiskSpec.S) (E : ℂ → DiskSpec.S)
    {a v : ℂ} {ε B : ℝ} (ha : Complex.exp (-a) = -v)
    (hε : 0 < ε) (hB : 10 ≤ B) (hsmall : ε * Real.exp B ≤ 1/1000)
    (hfit : ∀ z ∈ closedBall a (B+3), ∃ w : ℂ,
      F (E z) = E w ∧ ‖w - z - (ε : ℂ) * v * Complex.exp z‖ ≤ ε/1000)
    (x : ℝ) (hx : 0 ≤ x) (hxb : x ≤ B) (k : ℕ) (hk : k * ε ≤ 1) :
    ∃ (t : ℝ) (z : ℂ), (F^[k]) (E (a + x)) = E (a + t + z) ∧
      t ≤ x ∧ ‖z‖ ≤ k * ε / 1000 ∧ Real.exp (-x) + k * ε ≤ Real.exp (-t) ∧
      Real.exp (-t) ≤ Real.exp (-x) + k * ε * (1001/1000) := by
  induction k with
  | zero => exact ⟨x, 0, by simp⟩
  | succ k ih =>
    have hk' : (k : ℝ) * ε ≤ 1 := by push_cast at hk; linarith
    obtain ⟨t,z, hF, ht, hz, hlo, hhi⟩ := ih hk'
    let h := ε * Real.exp t
    have hh : 0 ≤ h := by dsimp [h]; positivity
    have hh' : h ≤ 1/1000 :=
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (ht.trans hxb)) hε.le).trans hsmall
    have hhx : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have ht' : ‖(t : ℂ)‖ ≤ B := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith [Real.add_one_le_exp (-t)]
    have hzn : ‖z‖ ≤ 1 := by linarith
    have hmem : a + (t : ℂ) + z ∈ closedBall a (B+3) := by
      rw [mem_closedBall, dist_eq_norm, add_assoc, add_sub_cancel_left]
      exact (norm_add_le _ _).trans (by linarith)
    obtain ⟨w, hw, he⟩ := hfit _ hmem
    have he' := stepError ha (t := t) (h := h) rfl hh (by linarith) hzn he
    obtain ⟨hlo', hhi'⟩ := stepDrift (t := t) (ε := ε) (h := h) rfl hh hh'
    refine ⟨t-h, w - (a + ((t-h : ℝ) : ℂ)), ?_, by linarith, ?_, ?_, ?_⟩
    · rw [iterate_succ_apply', hF, hw, add_sub_cancel]
    · push_cast at he' ⊢; linarith
    · push_cast; linarith
    · push_cast; linarith

/-- At time one, the image of a lies outside the target disk while
    every point of the segment a + [10,B] lands in its inner tenth. -/
private theorem forwardImages (F : DiskSpec.S → DiskSpec.S) (E : ℂ → DiskSpec.S)
    {a v : ℂ} {ε B : ℝ} (ha : Complex.exp (-a) = -v)
    (hε : 0 < ε) (hB : 10 ≤ B) (hsmall : ε * Real.exp B ≤ 1/1000)
    (hfit : ∀ z ∈ closedBall a (B+3), ∃ w : ℂ,
      F (E z) = E w ∧ ‖w - z - (ε : ℂ) * v * Complex.exp z‖ ≤ ε/1000) :
    let L := ⌊1 / ε⌋₊
    (∃ y : ℂ, 1/10 ≤ dist y a ∧ (F^[L]) (E a) = E y) ∧
    ∀ x ∈ Icc 10 B, ∃ y ∈ ball a (1/100), (F^[L]) (E (a + x)) = E y := by
  intro L
  have he : ε ≤ 1/1000 := by
    have h1 : 1 ≤ Real.exp B := Real.one_le_exp_iff.mpr (by linarith)
    linarith [mul_le_mul_of_nonneg_left h1 hε.le]
  have hlo : 999/1000 ≤ (L : ℝ) * ε := by
    have := (div_lt_iff₀ hε).mp (Nat.lt_floor_add_one (1 / ε))
    dsimp [L]; linarith
  have hhi : (L : ℝ) * ε ≤ 1 := (le_div_iff₀ hε).mp (Nat.floor_le (by positivity))
  have hub (t : ℝ) (h : 999/1000 ≤ Real.exp (-t)) : t ≤ 1/400 := by
    have h1 := mul_le_mul_of_nonneg_left h (Real.exp_pos t).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h1
    linarith [Real.add_one_le_exp t]
  constructor
  · obtain ⟨t,z,hz,_,hn,ht,_⟩ := forwardStep F E ha hε hB hsmall hfit 0 le_rfl
      (by linarith) L hhi
    simp only [neg_zero, Real.exp_zero, Complex.ofReal_zero, add_zero] at ht hz
    have ht' := mul_le_mul_of_nonneg_left ht (Real.exp_pos t).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at ht'
    refine ⟨_, ?_, hz⟩
    rw [dist_eq_norm, add_assoc, add_sub_cancel_left]
    have h' := norm_sub_le ((t : ℂ) + z) z
    rw [add_sub_cancel_right, Complex.norm_real, Real.norm_eq_abs] at h'
    nlinarith [neg_le_abs t, Real.add_one_le_exp t,
      mul_le_mul_of_nonneg_right hlo (Real.exp_pos t).le]
  · intro x hx
    obtain ⟨t,z,hz,_,hn,ht,ht'⟩ := forwardStep F E ha hε hB hsmall hfit x
      (by linarith [hx.1]) hx.2 L hhi
    have hsmallx : Real.exp (-x) ≤ 1/1000 := by
      have he1 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
      have he10 : 1000 ≤ Real.exp 10 := by
        have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) he1 10
        rw [← Real.exp_nat_mul] at this
        norm_num at this
        linarith
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (he10.trans (Real.exp_le_exp.mpr hx.1))
    have ht0 := hub t (by linarith [Real.exp_pos (-x)])
    have hb : ‖(t : ℂ)‖ ≤ 1/400 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [Real.add_one_le_exp (-t)], ht0⟩
    refine ⟨_, ?_, hz⟩
    rw [mem_ball, dist_eq_norm, add_assoc, add_sub_cancel_left]
    exact (norm_add_le _ _).trans_lt (by linarith)

open private univalent_deriv_ne from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Koebe

/-- If an inverse is defined on a disk and a connected set maps into
    the inner half, the inverse image of that half contains either all
    or none of the connected set. -/
private theorem oneSheet (E : ℂ → DiskSpec.S) (hE : Injective E)
    (F : DiskSpec.S → DiskSpec.S) (K : ℂ → ℂ) (w : ℂ) {r : ℝ} (hr : 0 < r)
    (hK : DiskSpec.UnivalentOn (ball w r) K)
    (hright : ∀ z ∈ ball w r, F (E (K z)) = E z)
    (T : Set ℂ) (hT : IsPreconnected T) (hw : K w ∈ T)
    (himg : ∀ z ∈ T, ∃ y ∈ closedBall w (r/2), F (E z) = E y) :
    T ⊆ K '' closedBall w (r/2) := by
  let U := K '' ball w r
  let V := K '' closedBall w (r/2)
  have sub := closedBall_subset_ball (x := w) (half_lt_self hr)
  have hVU : V ⊆ U := image_mono sub
  have hVc : IsClosed V :=
    ((isCompact_closedBall w (r/2)).image_of_continuousOn
      (show ContinuousOn K (closedBall w (r/2)) from fun z hz =>
      (hK.1.2 z (sub hz)).continuousAt.continuousWithinAt)).isClosed
  have hU : IsOpen U := by
    apply Metric.isOpen_iff.mpr
    rintro _ ⟨u,hu,rfl⟩
    obtain ⟨s,hs,hball⟩ := Metric.isOpen_iff.mp isOpen_ball u hu
    have hKu : DiskSpec.UnivalentOn (ball u s) K :=
      ⟨⟨isOpen_ball,fun z hz => hK.1.2 z (hball hz)⟩, hK.2.mono hball⟩
    have hd := norm_pos_iff.mpr (univalent_deriv_ne hs hKu (mem_ball_self hs))
    exact ⟨_, by positivity, (quarter K u s hs hKu).trans (image_mono hball)⟩
  intro z hz
  by_contra hbad
  obtain ⟨_, ht, ⟨x,hx,rfl⟩, hn⟩ := hT U Vᶜ hU hVc.isOpen_compl
    (fun y _ => or_iff_not_imp_left.mpr fun hy => fun hv => hy (hVU hv))
    ⟨K w,hw,w,mem_ball_self hr,rfl⟩ ⟨z,hz,hbad⟩
  obtain ⟨y, hy, he⟩ := himg _ ht
  exact hn (mem_image_of_mem K (show x ∈ closedBall w (r/2) from
    hE ((hright x hx).symm.trans he) ▸ hy))

private theorem forwardContradiction {d : ℕ} (f : Rat d) {y s a : ℂ} (hs : s ≠ 0)
    (hinfty : DiskSpec.sphereInfty ∈ DegreeDefsSpec.criticalSet univ f.val)
    {k N : ℕ} (hk : 1 ≤ k) (hkN : k ≤ N)
    (havoid : ∀ c ∈ DegreeDefsSpec.criticalSet univ f.val, ∀ t : ℕ,
      1 ≤ t → t ≤ N → (f.val^[t]) c ∉ affineFinite y s '' ball a (1 / 10))
    {C : ℝ} (hC : 1 ≤ C)
    (htwo : ∀ K : ℂ → ℂ, ∀ w : ℂ, DiskSpec.UnivalentOn (ball w (1/20)) K →
      ∀ z ∈ closedBall w (1/40), ‖K z - K w‖ ≤ C * ‖deriv K w‖ * ‖z - w‖)
    (hflow : let E := affineFinite y s
      (∃ x : ℂ, 1/10 ≤ dist x a ∧ (f.val^[k]) (E a) = E x) ∧
      ∀ t ∈ Icc 10 (11 + 20 * C), ∃ z ∈ ball a (1/100),
        (f.val^[k]) (E (a + t)) = E z) : False := by
  let E := affineFinite y s
  have hE := (affineFinite_embedding y s hs).injective
  let B := 11 + 20 * C
  have hB : 10 ≤ B := by dsimp [B]; linarith
  obtain ⟨⟨x,hx,hFx⟩,hseg⟩ := hflow
  obtain ⟨w, hw, hFw⟩ := hseg 10 (left_mem_Icc.mpr hB)
  have hwa : dist w a < 1/100 := hw
  have havoid' : ∀ c ∈ DegreeDefsSpec.criticalSet univ f.val, ∀ t : ℕ,
      1 ≤ t → t ≤ N → (f.val^[t]) c ∉ E '' ball w (1/20) := by
    rintro c hc t ht htN ⟨z,hz,he⟩
    exact havoid c hc t ht htN ⟨z,mem_ball.mpr
      ((dist_triangle _ w _).trans_lt (by linarith [mem_ball.mp hz])),he⟩
  obtain ⟨K,hKw,hK,hright⟩ := inverseOnAffineDisk f hs (by norm_num : (0:ℝ) < 1/20)
    hinfty hk hkN havoid' hFw
  have hder : ‖deriv K w‖ ≤ 800 := by
    by_contra! hlarge
    have ha : a ∈ ball (K w) (1/20 * ‖deriv K w‖ / 4) := by
      rw [hKw, mem_ball, dist_comm, dist_eq_norm, add_sub_cancel_left, Complex.norm_real]
      norm_num
      linarith
    obtain ⟨z,hz,he⟩ := quarter K w (1/20) (by norm_num) hK ha
    have he' := hright z hz
    rw [he] at he'
    have hz' : x = z := hE (hFx.symm.trans he')
    rw [hz'] at hx
    exact (not_lt_of_ge hx) ((dist_triangle z w a).trans_lt (by linarith [mem_ball.mp hz]))
  let T := (fun t : ℝ => a + (t : ℂ)) '' Icc 10 B
  have hT : IsPreconnected T := isPreconnected_Icc.image _ (by fun_prop)
  have hmem : K w ∈ T := ⟨10,left_mem_Icc.mpr hB,hKw.symm⟩
  have hsub := oneSheet E hE (f.val^[k]) K w (by norm_num : (0:ℝ) < 1/20)
    hK hright T hT hmem (by
      rintro _ ⟨t,ht,rfl⟩
      obtain ⟨z,hz,he⟩ := hseg t ht
      exact ⟨z,mem_closedBall.mpr ((dist_triangle z a w).trans (by
        linarith [mem_ball.mp hz, dist_comm a w])),he⟩)
  obtain ⟨z,hz,hz'⟩ := hsub (mem_image_of_mem _ (right_mem_Icc.mpr hB))
  have hz'' : z ∈ closedBall w (1/40) := by convert hz using 1; norm_num
  have hkn := htwo K w hK z hz''
  rw [hz', hKw, add_sub_add_left_eq_sub, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_of_nonneg (sub_nonneg.mpr hB)] at hkn
  have hzw : ‖z-w‖ ≤ 1/40 := by rw [← dist_eq_norm]; exact hz''
  have hbound : C * ‖deriv K w‖ * ‖z - w‖ ≤ C * 800 * (1/40) := by gcongr
  dsimp [B] at hkn
  linarith

theorem criticalTargets : RtCriticalTargetsSpec.criticalTargets_type := by
  intro ι d l f y s hs p ε v m hdata hpos hlim hv hfit j
  obtain ⟨C, hC, htwo⟩ := koebeTwoPoint (1 / 2) (by norm_num) (by norm_num)
  let a := Complex.I * (((2 * (j : ℝ) + 1) * Real.pi - v.arg : ℝ) : ℂ)
  let B := 11 + 20 * C
  have hB : 10 ≤ B := by dsimp [B]; linarith
  have hsmall := hlim.eventually_lt_const (show (0:ℝ) < (1/1000) / Real.exp B by positivity)
  filter_upwards [hpos, hsmall, hlim.eventually_lt_const one_pos,
    hfit (closedBall a (B+3)) (isCompact_closedBall _ _) (1/1000) (by norm_num)]
    with n hn he he1 hlocal
  let L := ⌊1 / ε n⌋₊
  have hL : 1 ≤ L := (Nat.le_floor_iff (by positivity)).mpr (by
    rw [Nat.cast_one, le_div_iff₀ hn, one_mul]
    exact he1.le)
  let E := affineFinite (y n) (s n)
  have hflow := forwardImages (f.val^[p n]) E (targetCenterExp v hv j) hn hB
    ((lt_div_iff₀ (Real.exp_pos B)).mp he).le (by
      intro z hz
      obtain ⟨h₁, h₂⟩ := hlocal z hz
      refine ⟨m n z, ?_, by linarith⟩
      apply_fun LagSpec.affineLagChart (y n) (s n) (hs n) at h₁
      exact (Equiv.apply_symm_apply _ _).symm.trans h₁)
  dsimp only at hflow
  rw [← iterate_mul] at hflow
  by_contra hno
  have hav : ∀ c ∈ DegreeDefsSpec.criticalSet univ f.val, ∀ t : ℕ,
      1 ≤ t → t ≤ p n * ⌊2 / ε n⌋₊ → (f.val^[t]) c ∉ E '' ball a (1/10) :=
    fun c hc t ht htN hmem => hno ⟨c,hc,t,ht,htN,hmem⟩
  refine forwardContradiction f (hs n) hdata.2.1
    (Nat.mul_pos (hdata.2.2.2 n) hL) (Nat.mul_le_mul_left _ (Nat.floor_mono
      (by gcongr; norm_num))) hav hC ?_ hflow
  intro K w hK z hz
  exact (htwo K w (1/20) (by norm_num) hK z (by convert hz using 1; norm_num)
    w (mem_closedBall_self (by norm_num))).2.2.2

end YeChenII

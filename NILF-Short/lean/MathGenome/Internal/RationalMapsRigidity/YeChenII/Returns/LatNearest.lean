import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.LatNearest
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtRotation
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtPrefix
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtIsometries

open Filter Set Function Metric
open scoped Topology

noncomputable section

namespace YeChenII
namespace LatNearestProof

open DiskSpec RtIsometriesProof RtTwoSpec RtIsometriesSpec
open LimitSpec (FreeUltrafilter)
open RatdefsSpec (ratIterate)
open RtPrefixSpec (affineChart affinePrefix)

open private finite_source_coe from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.UniRadius
open private univalent_deriv_ne from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Koebe
open private affine_comp_at iterate_apply_add
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtPrefix
open private valid totalIdentity step_eq affineError localPrefixDomain movingPoint prefixComp
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtIsometries

/-- Follow the center through any fixed number of returns. -/
private theorem normalizedPowers (A : NearestReturnData) {l : Filter ℕ}
    (a : ℕ → ℕ) (G : ℂ → ℂ) (hG : Continuous G)
    (h : LimitSpec.TendstoLocallyUniformlyOn l dist
      (fun n => A.prefixDomain n (a n)) (fun n => A.prefix n (a n)) univ G)
    (hd : ∀ᶠ n in l, A.step n ≠ 0) (j : ℕ) :
    (∀ᶠ n in l, (0 : ℂ) ∈ A.prefixDomain n (j * a n)) ∧
    Tendsto (fun n => A.prefix n (j * a n) 0) l (𝓝 (G^[j] 0)) := by
  induction j with
  | zero =>
    constructor
    · filter_upwards [hd] with n hn
      refine ⟨hn, ?_⟩
      simpa [returnChart] using finite_source_coe (A.p n)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hd] with n hn
      rw [zero_mul]
      change (0 : ℂ) = (A.p n + A.step n * 0 - A.p n) / A.step n
      simp
  | succ j ih =>
    let x n := A.prefix n (j * a n) 0
    have hcomp := movingPoint h ih.2 hG.continuousAt
    constructor
    · filter_upwards [ih.1, Metric.tendsto_nhds.mp ih.2 1 zero_lt_one,
        h.1 _ (isCompact_closedBall (G^[j] 0) 1) (subset_univ _)] with n hz hx hh
      have hx' := (hh (show x n ∈ closedBall (G^[j] 0) 1 from mem_closedBall.mpr hx.le)).2
      have he : returnChart (A.p n) (A.step n) (x n) =
          A.f.val^[j * a n] (returnChart (A.p n) (A.step n) 0) := by
        unfold x NearestReturnData.prefix normalizedReturn returnChart
        rw [mul_div_cancel₀ _ hz.1, add_sub_cancel]
        exact finiteChart.left_inv hz.2
      refine ⟨hz.1, ?_⟩
      rw [Nat.succ_mul, add_comm, Function.iterate_add_apply, ← he]
      exact hx'
    · rw [Function.iterate_succ_apply']
      refine hcomp.congr' ?_
      filter_upwards [ih.1] with n hn
      rw [Nat.succ_mul, add_comm]
      exact prefixComp A n _ _ _ hn

private def chartScale (A : NearestReturnData) (n : ℕ) : ℂ :=
  A.step n / (A.radius n : ℂ)

private theorem scale_tendsto {A : NearestReturnData} {l : Filter ℕ}
    (h : LimitSpec.ScaleIsLittleO l A.step A.radius) :
    Tendsto (chartScale A) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h.1, h.2.bound (show 0 < ε / 2 by positivity)] with n hn hb
  rw [dist_zero_right, chartScale, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hn, div_lt_iff₀ hn]
  rw [Real.norm_eq_abs, abs_of_pos hn] at hb
  exact hb.trans_lt (mul_lt_mul_of_pos_right (by linarith) hn)

private theorem prefix_center_one (A : NearestReturnData) {n : ℕ}
    (h : (0 : ℂ) ∈ A.prefixDomain n (A.k n)) :
    A.prefix n (A.k n) 0 = 1 := by
  have hf := h.2
  rw [returnChart, mul_zero, add_zero] at hf
  unfold NearestReturnData.prefix normalizedReturn
  rw [returnChart, mul_zero, add_zero, ← step_eq hf]
  exact div_self h.1

/-- At zero, the limits distinguish all pairs of fixed powers with positive short exponent. -/
private theorem denominator_tendsto (A : NearestReturnData) {l : Filter ℕ}
    (s : ℝ) (H : NearestReturnHypotheses A l s)
    (hF : RtAffineIsolationSpec.AffineIdentityLimit l
      (fun _ => A.f.val) A.h A.p A.step univ)
    (hG : LimitSpec.TendstoLocallyUniformlyOn l dist
      (fun n => A.prefixDomain n (A.k n)) (fun n => A.prefix n (A.k n))
      univ (fun z => z + 1)) :
    Tendsto (fun n => returnDenominator (A.h n) (A.k n)) l atTop := by
  let q := fun n => returnDenominator (A.h n) (A.k n)
  let m := fun n => returnNumerator (A.h n) (A.k n)
  have hrel : ∀ᶠ n in l, 0 < q n ∧ m n < q n ∧ q n * A.k n = m n * A.h n := by
    filter_upwards [H.minimizing_time] with n hn
    have hh : q n * (A.h n).gcd (A.k n) = A.h n :=
      Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
    have hk : m n * (A.h n).gcd (A.k n) = A.k n :=
      Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
    have hlt : m n < q n := by
      by_contra! hf
      exact (not_le_of_gt hn.2.1) (hh.symm.trans_le
        ((Nat.mul_le_mul_right _ hf).trans_eq hk))
    refine ⟨Nat.zero_lt_of_lt hlt, hlt, ?_⟩
    calc
      q n * A.k n = q n * (m n * (A.h n).gcd (A.k n)) := congrArg _ hk.symm
      _ = m n * (q n * (A.h n).gcd (A.k n)) := mul_left_comm _ _ _
      _ = m n * A.h n := congrArg _ hh
  have hd := H.minimizing_time.mono fun _ hk => norm_pos_iff.mp hk.2.2.1
  have hval (b : ℕ) : ((fun z : ℂ => z + 1)^[b]) 0 = (b : ℂ) := by
    induction b with
    | zero => simp
    | succ b hb => rw [Function.iterate_succ_apply', hb, Nat.cast_succ]
  refine tendsto_atTop.2 fun N => ?_
  have hsep : ∀ᶠ n in l, ∀ i j : Fin N, 0 < j.val →
      j.val * A.k n ≠ i.val * A.h n := by
    refine Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => ?_
    by_cases hj : 0 < j.val
    · have hlong := (normalizedPowers A A.h id continuous_id hF hd i.val).2
      have hshort := (normalizedPowers A A.k (fun z => z + 1)
        (continuous_id.add continuous_const) hG hd j.val).2
      have hdiff := hshort.sub hlong
      rw [hval, Function.iterate_id, id_eq, sub_zero] at hdiff
      filter_upwards [hdiff.eventually_ne (Nat.cast_ne_zero.mpr hj.ne')] with n hn _ he
      exact hn (by rw [he, sub_self])
    · exact Eventually.of_forall fun _ h => (hj h).elim
  filter_upwards [hsep, hrel] with n hn hr
  by_contra! hb
  exact hn ⟨m n, hr.2.1.trans hb⟩ ⟨q n, hb⟩ hr.1 hr.2.2

/- The slopes from 0 to y for K, and from 0 to x and w for J, where
   x = K(0), y = J(0), u = K(y) = J(x) and v = J(w). -/
private theorem secant_bound (x y w v u : ℂ)
    (hx : x ≠ 0) (hy : y ≠ 0) (hw : w ≠ 0) (hmin : ‖x‖ ≤ ‖y‖) :
    ‖(u - x) / y - 1‖ ≤
      ‖(u - y) / x - (v - y) / w‖ + ‖(v - w) / w‖ + ‖x / w‖ := by
  have h : (u - x) / y - 1 =
      ((u - y) / x - (v - y) / w + (v - w) / w) * (x / y) - x / w := by
    field_simp
    ring
  have hxy : ‖x / y‖ ≤ 1 := by
    rw [norm_div]
    exact (div_le_one (norm_pos_iff.mpr hy)).mpr hmin
  rw [h]
  refine (norm_sub_le _ _).trans (add_le_add_left ?_ _)
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) hxy).trans (norm_add_le _ _)

/-- An off-center collision at radius t, accurate to order t², forces the derivative
    of the shortest return at zero to lie within O(t) of 1. -/
private theorem collisionEstimate (K J : ℂ → ℂ) (w : ℂ) {t C B : ℝ}
    (ht : 0 < t) (hc : 0 ≤ C) (hb : 2 ≤ B)
    (hx : 0 < ‖K 0‖) (hxy : ‖K 0‖ ≤ ‖J 0‖)
    (hxt : ‖K 0‖ ≤ t ^ 2) (hyt : ‖J 0‖ ≤ B * t)
    (hw : t / 2 ≤ ‖w‖) (hw' : ‖w‖ ≤ 2 * t)
    (hd : ‖J w - w‖ ≤ 4 * t ^ 2) (hcomm : K (J 0) = J (K 0))
    (hsec : ∀ F : ℂ → ℂ, F = K ∨ F = J → ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ B * t →
      ‖(F z - F 0) / z - deriv F 0‖ ≤ C * ‖z‖) :
    ‖deriv K 0 - 1‖ ≤ (3 * C * B + 10) * t := by
  have hn := norm_pos_iff.mp hx
  have hy := norm_pos_iff.mp (hx.trans_le hxy)
  have hp : 0 < ‖w‖ := by linarith
  have hwB := hw'.trans (mul_le_mul_of_nonneg_right hb ht.le)
  have bound (F : ℂ → ℂ) (hF : F = K ∨ F = J) (z : ℂ) (hz : z ≠ 0) (h : ‖z‖ ≤ B*t) :=
    (hsec F hF z hz h).trans (mul_le_mul_of_nonneg_left h hc)
  have he := secant_bound (K 0) (J 0) w (J w) (J (K 0)) hn hy (norm_pos_iff.mp hp) hxy
  have he₁ : ‖(J w - w) / w‖ ≤ 8 * t := by
    rw [norm_div, div_le_iff₀ hp]
    linarith [mul_le_mul_of_nonneg_left hw ht.le]
  have he₂ : ‖K 0 / w‖ ≤ 2 * t := by
    rw [norm_div, div_le_iff₀ hp]
    linarith [mul_le_mul_of_nonneg_left hw ht.le]
  have hJ := norm_sub_le_norm_sub_add_norm_sub
    ((J (K 0) - J 0) / K 0) (deriv J 0) ((J w - J 0) / w)
  rw [norm_sub_rev (deriv J 0)] at hJ
  have hK := norm_sub_le_norm_sub_add_norm_sub
    (deriv K 0) ((K (J 0) - K 0) / J 0) 1
  rw [norm_sub_rev (deriv K 0) ((K (J 0) - K 0) / J 0)] at hK
  have hK' := bound K (.inl rfl) _ hy hyt
  rw [hcomm] at hK hK'
  linarith only [he, he₁, he₂, hJ, hK, hK', bound J (.inr rfl) _ hn (hxy.trans hyt),
    bound J (.inr rfl) w (norm_pos_iff.mp hp) hwB]

/-- A fixed off-center disk gives a short return near its center.
    Apply the complementary iterate on the sphere before taking coordinates. -/
private theorem offCenter (A : NearestReturnData) {n : ℕ} (hR : 0 < A.radius n)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/4)
    (hf : ∀ z ∈ disk t (t^2),
      ratIterate A.f (A.h n) (affineChart (A.p n) (A.radius n) z) ∈ finiteChart.source)
    (hid : ∀ z ∈ disk t (t^2), dist (affinePrefix A.f (A.p n)
      (A.radius n) (A.h n) z) z < t^2)
    (hno : ¬ IsolationSpec.IsolatedUpTo A.f.val (A.h n)
      (returnChart (A.p n) (A.radius n : ℂ) '' disk t (t^2))) :
    let M := affinePrefix A.f (A.p n) (A.radius n)
    ∃ a : ℕ, 0 < a ∧ a < A.h n ∧ ∃ w : ℂ,
      t/2 ≤ ‖w‖ ∧ ‖w‖ ≤ 2*t ∧ ‖M a w‖ ≤ 2*t ∧ ‖M a w - w‖ ≤ 4*t^2 := by
  intro M
  let P := affineChart (A.p n) (A.radius n)
  have hclose (z : ℂ) (hz : z ∈ disk t (t^2)) : ‖M (A.h n) z - t‖ ≤ 2*t^2 := by
    rw [← dist_eq_norm, two_mul]
    exact (dist_triangle _ z _).trans (add_le_add (hid _ hz).le (mem_ball.mp hz).le)
  have hnorm (z : ℂ) (hz : z ∈ disk t (t^2)) :
      t / 2 ≤ ‖M (A.h n) z‖ ∧ ‖M (A.h n) z‖ ≤ 2*t := by
    have h := (abs_norm_sub_norm_le (M (A.h n) z) (t : ℂ)).trans (hclose _ hz)
    rw [Complex.norm_real, Real.norm_of_nonneg ht.le, abs_le] at h
    constructor <;> nlinarith
  by_contra hbad
  apply hno
  refine ⟨A.h_pos n, fun i j hij hj => Set.disjoint_left.mpr ?_⟩
  rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩ ⟨_, ⟨w, hw, rfl⟩, heq⟩
  let a := j - i
  have he := congrArg (ratIterate A.f (A.h n - i))
    (show ratIterate A.f j (P w) = ratIterate A.f i (P v) from heq)
  rw [← iterate_apply_add, ← iterate_apply_add, Nat.sub_add_cancel (by omega : i ≤ A.h n),
    show A.h n - i + j = a + A.h n by dsimp [a]; omega] at he
  have hc : M a (M (A.h n) w) = M (A.h n) v := by
    refine (affine_comp_at A.f (A.p n) hR (A.h n) a (hf _ hw)).trans ?_
    exact congrArg (fun z => (finiteChart z - A.p n) / (A.radius n : ℂ)) he
  apply hbad
  refine ⟨a, by omega, by omega, M (A.h n) w, (hnorm w hw).1, (hnorm w hw).2, ?_⟩
  rw [hc]
  refine ⟨(hnorm v hv).2, ?_⟩
  have := norm_sub_le_norm_sub_add_norm_sub (M (A.h n) v) (t : ℂ) (M (A.h n) w)
  rw [norm_sub_rev (t : ℂ)] at this
  linarith [hclose _ hv, hclose _ hw]

/-- The normalized derivative tends to 1 without extracting an isometry
    or enumerating the rotations it commutes with. -/
private theorem slope_one (A : NearestReturnData) (u : Option FreeUltrafilter) {s : ℝ}
    (H : NearestReturnHypotheses A (fixedReturnFilter u) s)
    (small : LimitSpec.ScaleIsLittleO (fixedReturnFilter u) A.step A.radius)
    (hno : rtNoIsolatedDisk_type) :
    Tendsto (fun n => deriv (affinePrefix A.f (A.p n) (A.radius n) (A.k n)) 0)
      (fixedReturnFilter u) (𝓝 1) := by
  let l := fixedReturnFilter u
  obtain ⟨r, hr, hr1, hrs, _, _, ⟨δ, _, C, hδ, hδr, _, hnear⟩, _⟩ :=
    affineReturnPrefixesAlong l A.f A.degree_ge_two A.infinity_critical
      A.h A.h_pos A.p s H.time H.radius_pos H.neighborhood_pos (totalIdentity A H)
  obtain ⟨D, hD, hsec⟩ := koebeHalfDiskQuotients
  rw [Metric.tendsto_nhds]
  intro ε hε
  let B := 2 * (1 + |C|)
  let Q := 3 * (D * |C|) * B + 10
  have hB : 2 ≤ B := by dsimp [B]; linarith [abs_nonneg C]
  have hQ : 0 < Q := by dsimp [Q, B]; positivity
  obtain ⟨t, ht, hbound⟩ := exists_pos_mul_lt (lt_min (lt_min hδ hε)
    (show (0 : ℝ) < 1/4 by norm_num)) (B + Q)
  have hBt : 2*t ≤ B*t := mul_le_mul_of_nonneg_right hB ht.le
  have htQ := mul_pos hQ ht
  rcases lt_min_iff.mp hbound with ⟨hδε, hq⟩
  obtain ⟨hd, he⟩ := lt_min_iff.mp hδε
  have ht' : t ≤ 1/4 := by linarith
  have hδ' : B * t < min δ (1 / 2) := by apply lt_min <;> linarith
  have hsum : t + t^2 < r := by nlinarith
  have hsub : disk t (t^2) ⊆ closedBall (0 : ℂ) r := by
    intro z hz
    have hh := norm_le_norm_sub_add z (t : ℂ)
    rw [← dist_eq_norm, Complex.norm_real, Real.norm_of_nonneg ht.le] at hh
    exact mem_closedBall_zero_iff.mpr (by linarith [show dist z (t : ℂ) < t^2 from hz])
  have hstep : ∀ᶠ n in l, ‖chartScale A n‖ < t^2 :=
    (scale_tendsto small).norm.eventually_lt_const (by simp [sq_pos_of_pos ht])
  have hnt := hno A u s H (t : ℂ) (t^2) (by positivity)
    (by simpa [Real.norm_of_nonneg ht.le] using hsum.trans hrs)
  have hi := H.identity.2 _ (isCompact_closedBall (0 : ℂ) r)
    (closedBall_subset_ball hrs) (t^2) (by positivity)
  filter_upwards [H.radius_pos, H.minimizing_time, valid A H, hnear, hstep, hnt, hi]
    with n hR hk hv hn hx hh hid
  let M := affinePrefix A.f (A.p n) (A.radius n)
  obtain ⟨a, ha, hah, w, hw, hw', hv', hwv⟩ := offCenter A hR ht ht'
    (fun z hz => (hv _ le_rfl).1 z (closedBall_subset_ball hr1 (hsub hz)))
    (fun z hz => hid z (hsub hz)) hh
  have hz : (0 : ℂ) ∈ unitDisk := mem_ball_self zero_lt_one
  have hcenter (j : ℕ) (hj : j ≤ A.h n) :
      M j 0 = returnStep A.f.val j (A.p n) / (A.radius n : ℂ) := by
    have hf := (hv j hj).1 0 hz
    change ratIterate A.f j (sphereFinite (A.p n + (A.radius n : ℂ) * 0)) ∈
      finiteChart.source at hf
    simp only [mul_zero, add_zero] at hf
    simp only [M, affinePrefix, affineChart, mul_zero, add_zero,
      step_eq (f := A.f.val) (a := j) (p := A.p n) hf]
    rfl
  have h0 : M (A.k n) 0 = chartScale A n := hcenter _ hk.2.1.le
  have hk0 : 0 < ‖M (A.k n) 0‖ := by
    rw [h0, chartScale, norm_div]
    exact div_pos hk.2.2.1 (norm_pos_iff.mpr (Complex.ofReal_ne_zero.mpr hR.ne'))
  have hmin : ‖M (A.k n) 0‖ ≤ ‖M a 0‖ := by
    rw [hcenter _ hk.2.1.le, hcenter _ hah.le, norm_div, norm_div]
    exact div_le_div_of_nonneg_right (hk.2.2.2 a ha hah) (norm_nonneg _)
  have hsmall (z : ℂ) (h : ‖z‖ ≤ B*t) : z ∈ disk 0 δ :=
    mem_ball_zero_iff.mpr (h.trans_lt (lt_min_iff.mp hδ').1)
  have hy : ‖M a 0‖ ≤ B * t := by
    have hb := (hn a ha hah w (hsmall _ (hw'.trans hBt))
      (hsmall _ (hv'.trans hBt))).2.2.2.2
    have hmul := mul_le_mul (le_abs_self C) hw' (norm_nonneg _) (abs_nonneg C)
    dsimp [B]
    change ‖M a 0‖ ≤ ‖M a w‖ + C * ‖w‖ at hb
    linarith
  have comm : M (A.k n) (M a 0) = M a (M (A.k n) 0) := by
    have h₁ := affine_comp_at A.f (A.p n) hR a (A.k n) ((hv _ hah.le).1 _ hz)
    have h₂ := affine_comp_at A.f (A.p n) hR (A.k n) a ((hv _ hk.2.1.le).1 _ hz)
    rw [add_comm a (A.k n)] at h₂
    exact h₁.trans h₂.symm
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (collisionEstimate (M (A.k n)) (M a) w ht
    (mul_nonneg hD.le (abs_nonneg C)) hB hk0 hmin (h0 ▸ hx.le) hy hw hw' hwv comm ?_)
    (show Q * t < ε by linarith)
  intro F hF z hz' hzB
  have hFC : UnivalentOn unitDisk F ∧ ‖deriv F 0‖ ≤ |C| := by
    have h (j : ℕ) (hj : 0 < j) (hjh : j < A.h n) (hjB : ‖M j 0‖ ≤ B*t) :
        UnivalentOn unitDisk (M j) ∧ ‖deriv (M j) 0‖ ≤ |C| :=
      ⟨(hv _ hjh.le).2, (hn j hj hjh 0 (mem_ball_self hδ)
        (hsmall _ hjB)).2.1.trans (le_abs_self _)⟩
    rcases hF with rfl | rfl
    · exact h _ hk.1 hk.2.1 (hmin.trans hy)
    · exact h _ ha hah hy
  have hdF := univalent_deriv_ne zero_lt_one hFC.1 hz
  have hq := (hsec F 0 1 zero_lt_one hFC.1 z
    (mem_closedBall_zero_iff.mpr (hzB.trans (lt_min_iff.mp hδ').2.le)) 0 (by simp)).2 hz'
  rw [sub_zero, div_one] at hq
  calc
    _ = ‖(((F z - F 0) / z) / deriv F 0 - 1) * deriv F 0‖ := by
      rw [sub_mul, one_mul, div_mul_cancel₀ _ hdF]
    _ ≤ D * ‖z‖ * |C| := by rw [norm_mul]; gcongr; exact hFC.2
    _ = _ := by ring

private theorem translation_limit (A : NearestReturnData) (u : Option FreeUltrafilter)
    {s : ℝ} (H : NearestReturnHypotheses A (fixedReturnFilter u) s)
    (small : LimitSpec.ScaleIsLittleO (fixedReturnFilter u) A.step A.radius)
    (hno : rtNoIsolatedDisk_type) :
    LimitSpec.TendstoLocallyUniformlyOn (fixedReturnFilter u) dist
      (fun n => A.prefixDomain n (A.k n)) (fun n => A.prefix n (A.k n))
      univ (fun z => z + 1) := by
  let m n := deriv (affinePrefix A.f (A.p n) (A.radius n) (A.k n)) 0
  have hm := slope_one A u H small hno
  have hk := H.minimizing_time.mono fun _ hn => hn.2.1.le
  have hb : ∀ᶠ n in fixedReturnFilter u, m n ≠ 0 ∧ ‖m n‖ ≤ 2 := by
    filter_upwards [Metric.tendsto_nhds.mp hm 1 zero_lt_one] with n hn
    change dist (m n) 1 < 1 at hn
    refine ⟨fun h => by simp [h] at hn, ?_⟩
    rw [dist_eq_norm] at hn
    linarith [norm_le_norm_sub_add (m n) 1, norm_one (α := ℂ)]
  refine ⟨fun K hK _ => localPrefixDomain A H small A.k hk K hK, ?_⟩
  intro K hK _ ε hε
  obtain ⟨L, hL⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  have he := affineError A H small A.k (fun _ => 0) hk 0 2 (by simp)
    (by simpa [m] using hb) L (ε / 2) (by positivity)
  obtain ⟨δ, hδ, hδε⟩ := exists_pos_mul_lt (half_pos hε) L
  have hzero := localPrefixDomain A H small A.k hk {(0 : ℂ)} isCompact_singleton
  filter_upwards [he, Metric.tendsto_nhds.mp hm δ hδ, hzero] with n hn hd hn' z hz
  have hzL := mem_closedBall_zero_iff.mp (hL hz)
  have h₁ := hn z hzL
  simp only [sub_zero, mul_zero, prefix_center_one A (hn' (mem_singleton (0 : ℂ)))] at h₁
  have h₂ : ‖1 + m n * z - (z + 1)‖ < ε / 2 := by
    rw [show 1 + m n * z - (z + 1) = (m n - 1) * z by ring, norm_mul, mul_comm]
    exact (mul_le_mul hzL ((dist_eq_norm _ _).symm.trans_le hd.le)
      (norm_nonneg _) ((norm_nonneg z).trans hzL)).trans_lt hδε
  rw [dist_eq_norm]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (1 + m n * z) _).trans_lt
    ((add_lt_add h₁ h₂).trans_eq (add_halves ε))

private theorem nearest_from_collision (hscale : rtDisplacementScale_type)
    (hno : rtNoIsolatedDisk_type) : LatNearestSpec.latNearest_type := by
  intro A u s H
  obtain ⟨hstep, hF⟩ := hscale A u s H
  have hG := translation_limit A u H hstep hno
  exact ⟨hstep, denominator_tendsto A s H hF hG, hF, hG⟩

end LatNearestProof

/- Keep all four named arguments for existing callers. The new proof needs only the first two. -/
open LatNearestProof RtIsometriesSpec in
theorem latNearest_conditional (hscale : rtDisplacementScale_type)
    (hno : rtNoIsolatedDisk_type) (hiso : rtPrefixIsometries_type)
    (hrot : RtRotationSpec.rtRotation_type) : LatNearestSpec.latNearest_type := by
  exact (fun _ _ => nearest_from_collision hscale hno) hiso hrot

end YeChenII

theorem _root_.«YeChenII».«latNearest» : _root_.«YeChenII».«LatNearestSpec».«latNearest_type» :=
  YeChenII.LatNearestProof.nearest_from_collision YeChenII.rtDisplacementScale YeChenII.rtNoIsolatedDisk

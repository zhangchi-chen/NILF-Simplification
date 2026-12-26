import MathGenome.Internal.ExponentialMapsRigidity.FixedCenter.FixedGain
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LocalEquivalence
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.NoInvariantLineFields
import MathGenome.Internal.ExponentialMapsRigidity.FixedCenter.RowGeometry
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.L234
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LLiftData

noncomputable section
open Filter Function Set MeasureTheory
open scoped ENNReal Function Topology
namespace YeChenExp.FixedFinish
open Specs.YeChenExp
open Specs.YeChenExp.CReturnDef (returnTime returnHeight)
open Specs.YeChenExp.CAnnulusDef (annulusPhi annulusInnerDisk)
open Specs.YeChenExp.Limits (FreeUltrafilter freeFilter jointUltrafilter)
open Specs.YeChenExp.LRecordChart (recordChart recordChartIterate RecordChartHypotheses)
open Specs.YeChenExp.LLiftData (liftDisk IsFirstLiftEntry)
open Specs.YeChenExp.LEntries
open private oriented_rectangle_depth
  from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LMovingDisks
open private source_liftLebesgueSet from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.L231
open private period_positive from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CNesting

private theorem compact_univ {ι : Type} {l : Filter ι}
    {M : ι → ℂ → ℂ} {g : ℂ → ℂ} (h : TendstoLocallyUniformlyOn M g l univ) :
    TendstoLocallyUniformly M g l := by
  apply tendstoLocallyUniformly_iff_forall_isCompact.mpr
  intro K hK
  exact (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).mp h K (subset_univ _) hK

private theorem past {c x : ℂ} {Q T j : ℕ} (hj : j ≤ T) (hT : T ≤ Q) :
    LRecordChart.recordPastPoint c T (CPuzzleDef.lagPoint c x Q T) j =
      CPuzzleDef.lagPoint c x Q j := by
  change (Exp.f c)^[T-j] ((Exp.f c)^[Q-T] x) = (Exp.f c)^[Q-j] x
  rw [← iterate_add_apply, show T-j + (Q-T) = Q-j by omega]

private theorem chart_covers {w : ℂ} {A r s : ℝ} (hA : 0 < A) (hw : ‖w‖ = A)
    (hs : 0 < s) {D : Set ℂ}
    (hd : recordChart r s w (w / (A : ℂ)) '' Metric.closedBall 0 (1/2) ⊆ D) :
    ∀ z ∈ Metric.ball w (s/2), (r : ℂ) * z ∈ D := by
  intro z hz
  rw [Metric.mem_ball, dist_eq_norm] at hz
  have hu : ‖w / (A : ℂ)‖ = 1 := by
    rw [norm_div, hw, Complex.norm_real, Real.norm_of_nonneg hA.le, div_self hA.ne']
  have hn := mul_ne_zero (Complex.ofReal_ne_zero.mpr hs.ne')
    (norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero))
  refine hd ⟨(z - w) / ((s : ℂ) * (w / (A : ℂ))), ?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right, norm_div, norm_mul, hu, mul_one,
      Complex.norm_real, Real.norm_of_nonneg hs.le]
    exact (div_lt_iff₀ hs).mpr (by linarith) |>.le
  · change (r : ℂ) * (w + (s : ℂ) * (w / (A : ℂ)) *
      ((z-w) / ((s : ℂ) * (w / (A : ℂ))))) = _
    rw [mul_div_cancel₀ _ hn]
    ring

theorem centers_of_records : CenterLemma := by
  classical
  intro c Γ E μ U r A ν reg hb hr src hrad hlaw τ hτ w hw
  have hA1 := hrad.1.1.le
  have hA : 0 < A := zero_lt_one.trans_le hA1
  have hwA : ‖w‖ = A := (entrySupportCircle reg.1.1 src hr hrad hlaw).2.2.2 hw
  have hwB := (entrySupport_subset_closedSingularSet reg hb src hr hrad hlaw).1 hw
  obtain ⟨x,hx,hxlim⟩ := (entrySupportApproximation src.2.1 hlaw w hw).2
  have hmark : LMarkedBranches.IsMarkedEntrySequence c U r A E ν w x := ⟨hw,hx,hxlim⟩
  obtain ⟨V⟩ := (freeUltrafilter_nonempty : Nonempty FreeUltrafilter)
  let l := jointUltrafilter V.1 U.1
  let F := l.toFilter
  have hl : F = Limits.jointFilter (freeFilter V) (freeFilter U) := jointUltrafilter_toFilter _ _
  let Q₀ n := orbitFirstEntryTime c r A n (x n)
  obtain ⟨p₀,T,s,ξ,β,htimes,hs,hsz,⟨hbz,_,_⟩,hξ,hβ,
    ⟨hMp,hMT,hyT⟩,hdist,hmod⟩ :=
      consecutiveRecordTranslations reg hb hr src hrad hlaw 0 hmark V
  rw [← hl] at hbz hMp hMT hyT hdist hmod
  let r' (i : ℕ × ℕ) := r i.2
  let s' (i : ℕ × ℕ) := s i.1
  let y (i : ℕ × ℕ) := CPuzzleDef.lagPoint c (x i.2) (Q₀ i.2) (T i)
  have htime : ∀ᶠ i in F, 1 ≤ p₀ i ∧ p₀ i < T i ∧ T i ≤ Q₀ i.2 := by
    rw [hl]
    exact Filter.eventually_curry_iff.mpr (Eventually.of_forall fun h =>
      (htimes h).2.2.mono fun _ hn => ⟨hn.1,hn.2.1,hn.2.2.1⟩)
  have hr₀ : Tendsto r' F (𝓝 0) := by
    rw [hl]
    intro s₀ hs₀
    change ∀ᶠ _ in freeFilter V, ∀ᶠ n in freeFilter U, r n ∈ s₀
    exact Eventually.of_forall fun _ => hr.2 hs₀
  have hs₀ : Tendsto s' F (𝓝 0) := by
    rw [hl]
    intro s₀ hs₀
    change ∀ᶠ h in freeFilter V, ∀ᶠ _ in freeFilter U, s h ∈ s₀
    exact ((hsz.mono_left V.2).eventually hs₀).mono fun _ hh => Eventually.of_forall fun _ => hh
  have hrec : RecordChartHypotheses F c A β r' s' (fun _ => w)
      (fun _ => ξ) (fun _ => β) p₀ T y := by
    refine ⟨hA,hβ,tendsto_const_nhds,hr₀,hs₀,?_,compact_univ hMp,compact_univ hMT,hyT,?_⟩
    · exact htime.mono fun i hi => ⟨hr.1 _,(hs _).1,hwA,hξ,hβ,hi.1,hi.2.1⟩
    · intro ε hε
      filter_upwards [htime,hdist ε hε,hmod ε hε] with i hi hdi hmi
      constructor
      · intro j hj hjT
        dsimp only [y]
        rw [past hjT.le hi.2.2, show s' i - ε * s' i = (1-ε) * s' i by ring]
        exact (hdi j hj hjT).2
      · intro j hj
        dsimp only [y]
        rw [past hj hi.2.2]
        obtain ⟨hprev,hnext⟩ := hmi j hj
        change A - ε * s' i ≤
          ‖CPuzzleDef.lagPoint c (x i.2) (Q₀ i.2) j / (r i.2 : ℂ)‖ at hprev
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hr.1 i.2).le] at hprev
        exact ⟨hprev,hnext⟩
  obtain ⟨σ,a,b,p,q,hcase,ht,_,ret,_,_,_,hM⟩ :=
    recordInwardDirection l c A β r' s' (fun _ => w) (fun _ => ξ) (fun _ => β)
      p₀ T y reg.1.1 reg.1.2.2.1 hrec
  have hab : a ∈ Icc (1 : ℝ) 2 ∧ b ∈ Icc (1 : ℝ) 2 ∧ (a = 1 ∨ b = 1) := by
    have hβ' : 1 + β ∈ Icc (1 : ℝ) 2 := ⟨by linarith [hβ.1],by linarith [hβ.2]⟩
    rcases hcase with ⟨_,_,_,rfl,rfl⟩ | ⟨_,_,_,rfl,rfl⟩
    · exact ⟨by norm_num,hβ',Or.inl rfl⟩
    · exact ⟨hβ',by norm_num,Or.inr rfl⟩
  let f := Exp.f c
  let C i := recordChart (r' i) (s' i) w (w / (A : ℂ))
  let T' i := returnTime (p i) (q i)
  have hT : ∀ᶠ i in F, T' i = T i := ht.mono fun _ h => h.2
  have hsize : ∀ᶠ i in F, 0 < r' i ∧ 0 < s' i ∧ ‖w‖ = A :=
    Eventually.of_forall fun i => ⟨hr.1 i.2,(hs i.1).1,hwA⟩
  have hbound (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ i in F, ∀ t ≤ T' i,
      r' i * (A - δ * s' i) ≤ ‖(f^[t]) ((r' i : ℂ) * w)‖ := by
    filter_upwards [hT,hmod δ hδ] with i hi hmi t ht'
    rw [hi] at ht'
    have h := (hmi t ht').2
    rw [Specs.YeChenExp.Scales.rescaledIterate, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (hr.1 i.2).le] at h
    exact (mul_comm _ _).le.trans ((le_div_iff₀ (hr.1 i.2)).mp h)
  have hsmall : ∀ᶠ i in F, s' i < 1/100 := hs₀.eventually_lt_const (by norm_num)
  have hAff : Specs.YeChenExp.LLiftData.AffineLiftData l c r' C p q
      (fun _ => w) (fun _ => w / (A : ℂ)) (fun _ => 0) s' := by
    refine ⟨⟨⟨A,hA,?_⟩,⟨1/A,by positivity,?_⟩⟩,hs₀,?_,?_,0,A/2,half_pos hA,?_⟩
    · exact Eventually.of_forall fun _ => by simp [hwA]
    · exact Eventually.of_forall fun _ => by
        change (1:ℝ) ≤ 1 / A * ‖w‖
        rw [hwA, div_mul_cancel₀ _ hA.ne']
    · exact Eventually.of_forall fun i => ⟨(hs i.1).1,by
        rw [norm_div, hwA, Complex.norm_real, Real.norm_of_nonneg hA.le,
          div_self hA.ne'],fun _ => rfl⟩
    · have hlb := ENNReal.tendsto_ofReal hbz
      rw [ENNReal.ofReal_zero] at hlb
      refine hlb.congr' ?_
      filter_upwards [hT,htime] with i he hi
      have hfinite : Exp.b c (T i) ≠ ⊤ := (b_finite c (show 0 < T i from lt_of_le_of_lt (Nat.zero_le _) hi.2.1)).ne
      change ENNReal.ofReal ((Exp.b c (T i)).toReal / r i.2) =
        Exp.b c (T' i) / ENNReal.ofReal (r i.2)
      rw [he, ENNReal.ofReal_div_of_pos (hr.1 i.2), ENNReal.ofReal_toReal hfinite]
    · filter_upwards [hbound 1 zero_lt_one,hsmall,hsize] with i hi hsi hri
      refine ⟨by simp, fun j hj => ?_⟩
      have hle : A/2 ≤ A - 1 * s' i := by linarith
      have h0 : C i 0 = (r' i : ℂ) * w := by simp [C, Specs.YeChenExp.LRecordChart.recordChart]
      rw [h0,mul_comm]
      exact (mul_le_mul_of_nonneg_left hle hri.1.le).trans (hi j hj)
  -- The same sections control depth and crossing.
  obtain ⟨W,z,hdisk,hnest,hcenter,htrans,hdepth⟩ :=
    oriented_rectangle_depth (l := l) (w := fun _ => w) annulusDepthRotations
      reg.1.1 hA hs₀ hsize hbound ret
  let H i := returnHeight (p i) (q i) a b
  let Φ i := annulusPhi f (C i) univ (W i) (p i) (q i) a b
  let D i := annulusInnerDisk (Φ i) (-1)
  let φ i := (Geometry.normalizedRiemannPair (D i) (z i)).2
  let ψ i := (Geometry.normalizedRiemannPair (D i) (z i)).1
  have hn := hnest (-3) 3 le_rfl le_rfl
  have hc : ∀ᶠ i in F, Continuous (C i) := Eventually.of_forall fun i => by
    change Continuous (fun Z : ℂ => (r' i : ℂ) * (w + (s' i : ℂ) * (w / (A : ℂ)) * Z))
    fun_prop
  have hslices := closed_slices (C := C) (W := W) ret hc hn (htrans (-3) 3 le_rfl le_rfl)
  obtain ⟨K,hsetup,heq⟩ :=
    same_disk_setup (φ := φ) (ψ := ψ) (z := z) (C := C) (W := W)
      reg.1 (hsize.mono fun _ hi => hi.1) hr₀ ret hAff hslices hn
      (hdisk.mono fun _ hi => hi.2) ((hcenter (-1) le_rfl).mono fun _ hi => hi.2.2)
  let D' i := liftDisk f (C i) univ K (p i) (q i) a b (-1)
  have ⟨_,_,_,_,_,ha,hb',hpq,_⟩ := ret
  have hsec : ∀ δ > (0 : ℝ), ∀ᶠ i in F, Completed (Φ i) f (T i) w A (r' i) (s' i) δ :=
    completed_sections (W := W) (c := c) (p := p) (q := q) (r := r') (s := s')
      (T := T) hab.1 hab.2.1 hA hwA
      ((hpq.and hT).mono fun i hi => ⟨hi.1.1,hi.1.2,hi.2,(hs i.1).1⟩) hslices hM
  let P (i : ℕ × ℕ) (v : ℂ) (k : ℕ) :=
    v ∈ E ∧ (f^[k]) v ∈ D i ∧ (∀ j < k, (f^[j]) v ∉ D i) ∧
      Safe f (r' i) A ((s' i)^2) v (k + T i)
  have hdeep := YeChenExp.ShortProof.depth_from_sections (l := F)
    (H := H) (Φ := Φ) (D := D') (φ := φ) (f := f) (T := T) (r := r') hA1 hs₀
    (by
      filter_upwards [hpq,hn,heq] with i hi hni hei
      exact ⟨period_positive hi.1 hi.2 ha hb', (hs i.1).1,hni,hei⟩)
    (fun δ hδ => (hsec δ hδ).mono fun i hi =>
      completed_to_depth (hr.1 i.2) hA hwA hi)
    hdepth P (by
      filter_upwards [heq] with i hi v k hv
      have he : D' i = D i := hi
      rw [he]
      exact ⟨hv.2.1,hv.2.2.2⟩)
  have hentry : ∀ᶠ i in F, ∀ v k, P i v k →
      v ∈ E ∧ IsFirstLiftEntry c (D' i) (r' i) (A/2) v k ((f^[k]) v) := by
    filter_upwards [heq,hsmall,hsize] with i he hsi hri v k hv
    have he' : D' i = D i := he
    rw [he']
    refine ⟨hv.1,rfl,hv.2.1,fun j hj => ⟨hv.2.2.1 j hj,?_⟩⟩
    have hlower := hv.2.2.2 j (hj.le.trans (Nat.le_add_right _ _))
    have hcut : A/2 ≤ A - (s' i)^2 := by
      nlinarith [mul_lt_mul_of_pos_left hsi hri.2.1]
    exact (le_div_iff₀ hri.1).mp (hcut.trans hlower)
  obtain ⟨hR,hdom,hQ,hsub,hball⟩ := fixed_ball
  have geom : DiskGeometry := ⟨hdom,hR.2.1,hQ,hsub,hball⟩
  obtain ⟨U', hre⟩ := jointUltrafilter_free_reindex V U
  have hshort := YeChenExp.ShortProof.uniform_short (W := U') (e := Nat.pairEquiv.symm)
    hre hR hsub hτ hab.2.2 (source_liftLebesgueSet src) (half_pos hA) hsetup hb P hentry hdeep
  refine freeze (V := V) (T := T) (s := s) geom reg hb hr src ⟨x 0,hx 0⟩
    hA1 hwA hwB (fun h => (hs h).1) (fun h => (htimes h).2.1) ?_
  change ∀ᶠ i in Limits.jointFilter (freeFilter V) (freeFilter U),
    Ready c w E A (r' i) (s' i) τ (T i)
  rw [← hl]
  filter_upwards [hsmall,hdisk,hshort,heq,hT,hsec (1/8) (by norm_num)]
    with i hsi hdi hui hei hti hci
  refine ⟨(hs i.1).1,hsi,H i,Φ i,φ i,ψ i,chart_covers hA hwA (hs i.1).1 hdi.1,
    hdi.2.2.2.1,?_,hci⟩
  intro v hv k hhit hfirst hsafe
  have hu := hui v k ⟨hv,hhit,hfirst,hsafe⟩
  change Small f (D' i) (φ i) v k (T' i) τ at hu
  have he : D' i = D i := hei
  rwa [he,hti] at hu

theorem proposed_no_standing : LContradiction.no_standing_type :=
  finish YeChenExp.exists_compact_first_entry_source centers_of_records

end YeChenExp.FixedFinish
end

namespace YeChenExp.FixedFinish
open Specs.YeChenExp
open private standing_of_line_field from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LocalEquivalence

theorem fixed_center_nilf : NoInvariantLineFields.no_invariant_line_fields_type := by
  intro c hc μ hμ
  exact proposed_no_standing c μ (standing_of_line_field ⟨c, hc⟩ μ hμ)

end YeChenExp.FixedFinish

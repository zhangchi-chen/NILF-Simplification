import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiPuncture
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiAction
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiInner
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiDiscreteAffine
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiInnerDisk
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiSourceFill
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.SpecialFunctions.Complex.Log

import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiAction
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiInner
noncomputable section

namespace YeChenII
open D12Complex.HalfplaneAutomorphisms (pair_comp pair_symm)
open private orientedHalfPlane_pair from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Schwarz

namespace HiPuncture

open Set Filter MeasureTheory
open scoped Topology
open DiskSpec HiDiscreteAffineSpec
open D12Complex (BiholomorphicPair DiskPhi)

private def period : ℂ := 2 * (Real.pi : ℂ) * Complex.I

private theorem period_ne_zero : period ≠ 0 := by
  unfold period
  exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero

private theorem exp_eq_exp_iff_shift {x y : ℂ} :
    Complex.exp x = Complex.exp y ↔ ∃ n : ℤ, x - y = (n : ℂ) * period := by
  rw [Complex.exp_eq_exp_iff_exp_sub_eq_one, Complex.exp_eq_one_iff]
  rfl

private theorem integerPeriods_discrete : IsDiscrete (range fun n : ℤ => (n : ℂ) * period) := by
  have he := (Homeomorph.mulRight₀ period period_ne_zero).isEmbedding.comp
    Complex.isClosedEmbedding_intCast.isEmbedding
  exact he.isInducing.isDiscrete_range

private theorem constant_log_difference {X : Type*} [TopologicalSpace X]
    {S : Set X} {L G : X → ℂ}
    (hS : IsPreconnected S) (hL : ContinuousOn L S) (hG : ContinuousOn G S)
    (he : EqOn (Complex.exp ∘ L) (Complex.exp ∘ G) S) :
    ∃ n : ℤ, ∀ z ∈ S, L z - G z = (n : ℂ) * period := by
  have hm : MapsTo (fun z => L z - G z) S (range fun n : ℤ => (n : ℂ) * period) :=
    fun z hz => by
      obtain ⟨n, hn⟩ := exp_eq_exp_iff_shift.mp (he hz)
      exact ⟨n, hn.symm⟩
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ := hS.eqOn_const_of_mapsTo integerPeriods_discrete (hL.sub hG) hm
    ⟨0, ⟨0, by simp⟩⟩
  exact ⟨n, hn⟩

open private YeChenII.slope halfTurn_sq halfTurn_formula chartFlow chartFlow_continuous
  chartFlow_zero chartFlow_add from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiDiscreteAffine
open private signed_chart orbit_probe from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiSectors
open private pair_inverse pair_left pair_right
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.ClCentralizer

private lemma no_period_of_drift {L : ℝ → ℝ} (hL : Continuous L)
    {a b c : ℝ} (hc : c ≠ 0)
    (ha : ∀ y, L (y + a) = L y + c) (hb : ∀ y, L (y + b) = L y) : b = 0 := by
  by_contra hn
  let B (x : ℝ) := L (x * b)
  have per : Function.Periodic B 1 := by
    intro x
    simp only [B, add_mul, one_mul, hb]
  have hB : Continuous B := hL.comp (continuous_id.mul continuous_const)
  obtain ⟨m, _, hmax⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMaxOn
    ⟨0, le_rfl, zero_le_one⟩ hB.continuousOn
  have le (x : ℝ) : L x ≤ L (m * b) := by
    obtain ⟨n, hn', _⟩ := existsUnique_add_zsmul_mem_Ioc (show (0 : ℝ) < 1 from zero_lt_one)
      (x / b) 0
    have hx : x / b + n • (1 : ℝ) ∈ Icc (0 : ℝ) 1 :=
      ⟨hn'.1.le, by simpa using hn'.2⟩
    have hx' : B (x / b) ≤ B m := by
      rw [← per.zsmul n (x / b)]
      exact hmax hx
    simpa [B, hn] using hx'
  have h₁ := le (m * b + a)
  have h₂ := ha (m * b - a)
  rw [sub_add_cancel] at h₂
  exact hc (by linarith [ha (m * b), le (m * b - a)])

private theorem nonzero_character_injective {C : Set ℂ} {Γ : AffinePermGroup}
    {ψ φ : ℂ → ℂ} (hψ : BiholomorphicPair unitDisk C ψ φ)
    (hΓ : IsDiscreteRealAffineGroupOn C Γ)
    (χ : Γ →* Multiplicative ℤ) (hne : ∃ g, χ g ≠ 1)
    {Φ : ℂ → ℂ} (hΦ : HolomorphicOn C Φ)
    (hlog : ∀ g : Γ, ∀ z ∈ C, Φ (g.val z) - Φ z = ((χ g).toAdd : ℂ) * period) :
    Function.Injective χ := by
  obtain ⟨t, ht⟩ := hne
  have hn : (χ t).toAdd ≠ 0 := fun he => ht (Multiplicative.toAdd.injective
    (show (χ t).toAdd = (1 : Multiplicative ℤ).toAdd from he))
  have hs : YeChenII.slope t.val ≠ -1 := by
    intro he
    have hsq : t * t = 1 := Subtype.ext (halfTurn_sq (halfTurn_formula hΓ t.property he))
    have eq := congrArg (fun g => (χ g).toAdd) hsq
    simp only [map_mul, map_one, toAdd_mul, toAdd_one] at eq
    omega
  have hf : ¬ ∃ z ∈ C, t.val z = z := by
    rintro ⟨z, hz, he⟩
    have eq := hlog t z hz
    rw [he, sub_self] at eq
    exact mul_ne_zero (show ((χ t).toAdd : ℂ) ≠ 0 by exact_mod_cast hn) period_ne_zero eq.symm
  obtain ⟨A, Ai, hA, d, law⟩ := signed_chart hψ hΓ t.property hs hf
  have step (g : Γ) : g.val * t.val = t.val * g.val ∧
      ∃ s : ℝ, ∀ z ∈ C, A (g.val z) = chartFlow d s (A z) := by
    rcases law g.val g.property with hc | hr
    · exact hc
    have eq : t * g * t = g := Subtype.ext hr.1
    have hx := congrArg (fun q => (χ q).toAdd) eq
    simp only [map_mul, toAdd_mul] at hx
    omega
  let Y (x : ℝ) := chartFlow d x Complex.I
  have hY (x : ℝ) : Y x ∈ D12Complex.upperHalfPlane := by
    change chartFlow d x Complex.I ∈ D12Complex.upperHalfPlane
    cases d <;> simp [chartFlow, D12Complex.upperHalfPlane, Complex.mul_im]
    rw [← Complex.ofReal_exp, Complex.ofReal_re]
    exact Real.exp_pos x
  let L (x : ℝ) := (Φ (Ai (Y x))).im
  have hL : Continuous L := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have h₁ : ContinuousAt (Ai ∘ Y) x :=
      (hA.2.1.2 _ (hY x)).continuousAt.comp (x := x) (f := Y)
        (chartFlow_continuous d Complex.I).continuousAt
    have h₂ : ContinuousAt (Φ ∘ (Ai ∘ Y)) x :=
      (hΦ.2 _ (pair_inverse hA (hY x))).continuousAt.comp (x := x) (f := Ai ∘ Y) h₁
    exact Complex.continuous_im.continuousAt.comp (x := x) (f := Φ ∘ (Ai ∘ Y)) h₂
  have drift (g : Γ) {s : ℝ} (he : ∀ z ∈ C, A (g.val z) = chartFlow d s (A z))
      (x : ℝ) : L (x + s) = L x + ((χ g).toAdd : ℝ) * period.im := by
    have hmem := pair_inverse hA (hY x)
    have eq : A (g.val (Ai (Y x))) = Y (x + s) := by
      rw [he _ hmem, pair_right hA (hY x), add_comm x s]
      exact (chartFlow_add d s x Complex.I).symm
    have hi := congrArg Complex.im (hlog g _ hmem)
    have hh : (Φ (g.val (Ai (Y x)))).im - (Φ (Ai (Y x))).im =
        ((χ g).toAdd : ℝ) * period.im := by simpa [Complex.mul_im] using hi
    unfold L
    rw [← eq, pair_left hA (hΓ.preserves _ g.property hmem)]
    linarith
  obtain ⟨_, a, ha⟩ := step t
  have hc : ((χ t).toAdd : ℝ) * period.im ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hn) (by simp [period, Complex.mul_im, Real.pi_ne_zero])
  apply (injective_iff_map_eq_one χ).mpr
  intro g hg
  obtain ⟨comm, b, hb⟩ := step g
  have hz : b = 0 := no_period_of_drift hL hc (drift t ha) (b := b)
    (fun x => by simpa [hg] using drift g hb x)
  let p := ψ 0
  have hp : p ∈ C := hψ.2.2.1 (show (0 : ℂ) ∈ unitDisk from Metric.mem_ball_self zero_lt_one)
  have hneq : t.val p ≠ p := fun e => hf ⟨p, hp, e⟩
  have hfix : g.val p = p := by
    apply hA.2.2.2.2.1.injOn (hΓ.preserves _ g.property hp) hp
    rw [hb p hp, hz, chartFlow_zero]
  exact Subtype.ext ((orbit_probe hΓ t.property hneq).self_of_nhds _ g.property comm hfix)


open private RadialNorm radial_disk_range circleMap_mem_disk eventually_positive_lt_one
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiInnerDisk
open private radial_nt from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.Fiber

private def halfPlane : Set ℂ := {w | 0 < w.re}
private def diskCoordinate (w : ℂ) : ℂ := (w - 1) / (w + 1)
private def halfPlaneCoordinate := SchwarzSpec.halfPlaneFromDisk 0 Complex.I

private theorem coordinatePair :
    BiholomorphicPair halfPlane unitDisk diskCoordinate halfPlaneCoordinate := by
  have h := orientedHalfPlane_pair 0 Complex.I Complex.I_ne_zero
  have eH : SchwarzSpec.orientedHalfPlane 0 Complex.I = halfPlane := by
    ext z
    simp [SchwarzSpec.orientedHalfPlane, halfPlane, Complex.mul_im]
  have eF : SchwarzSpec.halfPlaneToDisk 0 Complex.I = diskCoordinate := by
    funext z
    change (Complex.I * (z - 0) - Complex.I) / (Complex.I * (z - 0) + Complex.I) =
      (z - 1) / (z + 1)
    rw [sub_zero, show Complex.I * z - Complex.I = Complex.I * (z - 1) by ring,
      show Complex.I * z + Complex.I = Complex.I * (z + 1) by ring,
      mul_div_mul_left _ _ Complex.I_ne_zero]
  rw [eH, eF] at h
  exact h

private theorem lift_injective {C : Set ℂ} {F Φ : ℂ → ℂ} {Γ : AffinePermGroup}
    (hC : IsDomain C) {ψ φ : ℂ → ℂ} (hψ : BiholomorphicPair unitDisk C ψ φ)
    (hΓ : IsDiscreteRealAffineGroupOn C Γ)
    (hpres : ∀ g ∈ Γ, ∀ z ∈ C, F (g z) = F z)
    (htrans : ∀ z ∈ C, ∀ w ∈ C, F z = F w → ∃ g ∈ Γ, g z = w)
    (hΦ : HolomorphicOn C Φ) (hm : MapsTo Φ C halfPlane)
    (ho : IsOpen (Φ '' C)) (hd : halfPlane ⊆ closure (Φ '' C))
    (hfiber : ∀ z ∈ C, ∀ w ∈ C, Complex.exp (Φ z) = Complex.exp (Φ w) ↔ F z = F w) :
    InjOn Φ C := by
  have shift (g : Γ) : ∃ n : ℤ, ∀ z ∈ C, Φ (g.val z) - Φ z = (n : ℂ) * period := by
    have hc : ContinuousOn Φ C := fun z hz => (hΦ.2 z hz).continuousAt.continuousWithinAt
    have hg : Continuous g.val := by
      obtain ⟨a, b, _, he⟩ := hΓ.affine g g.property
      rw [show (g.val : ℂ → ℂ) = fun z => (a : ℂ) * z + b from funext he]
      fun_prop
    exact constant_log_difference hC.2.2 (hc.comp hg.continuousOn (hΓ.preserves _ g.property))
      hc (fun z hz => (hfiber _ (hΓ.preserves _ g.property hz) _ hz).mpr (hpres _ g.property _ hz))
  choose n hn using shift
  obtain ⟨z₀, hz₀⟩ := hC.1
  have cast_inj : Function.Injective (fun k : ℤ => (k : ℂ) * period) :=
    fun i j hij => Int.cast_injective (mul_right_cancel₀ period_ne_zero hij)
  let χ : Γ →* Multiplicative ℤ :=
    { toFun := fun g => Multiplicative.ofAdd (n g)
      map_one' := by
        change n 1 = (0 : ℤ)
        apply cast_inj
        simpa using (hn 1 z₀ hz₀).symm
      map_mul' := by
        intro g h
        change n (g * h) = n g + n h
        apply cast_inj
        simp only [Int.cast_add, add_mul]
        rw [← hn (g * h) z₀ hz₀, ← hn h z₀ hz₀,
          ← hn g (h.val z₀) (hΓ.preserves _ h.property hz₀)]
        change Φ (g.val (h.val z₀)) - Φ z₀ = _
        ring }
  have hχne : ∃ g, χ g ≠ 1 := by
    have hd₀ : Φ z₀ + period ∈ halfPlane := by
      change 0 < (Φ z₀ + period).re
      have hz : 0 < (Φ z₀).re := hm hz₀
      simpa [period, Complex.mul_re, Complex.mul_im] using hz
    have hU : IsOpen ((fun z : ℂ => z + period) '' (Φ '' C)) :=
      (Homeomorph.addRight period).isOpenMap _ ho
    obtain ⟨_, ⟨v, ⟨z, hz, rfl⟩, rfl⟩, ⟨w, hw, hzw⟩⟩ :=
      mem_closure_iff_nhds.mp (hd hd₀) _ (hU.mem_nhds ⟨Φ z₀, mem_image_of_mem _ hz₀, rfl⟩)
    have hexp : Complex.exp (Φ z) = Complex.exp (Φ w) := by
      apply exp_eq_exp_iff_shift.mpr
      exact ⟨(-1 : ℤ), by rw [hzw]; push_cast; ring⟩
    obtain ⟨g, hg, hgw⟩ := htrans z hz w hw ((hfiber z hz w hw).mp hexp)
    refine ⟨⟨g, hg⟩, fun hk => period_ne_zero ?_⟩
    have hn0 : n (⟨g, hg⟩ : Γ) = 0 := congrArg Multiplicative.toAdd hk
    have he := hn ⟨g, hg⟩ z hz
    change Φ (g z) - Φ z = _ at he
    rw [hgw, hzw, hn0] at he
    simpa using he
  have hinj := nonzero_character_injective hψ hΓ χ hχne
    (Φ := Φ) hΦ (fun g z hz => hn g z hz)
  intro z hz w hw he
  obtain ⟨g, hg, hgw⟩ := htrans z hz w hw ((hfiber z hz w hw).mp (congrArg Complex.exp he))
  have hχ : χ ⟨g, hg⟩ = 1 := by
    apply Multiplicative.toAdd.injective
    apply cast_inj
    change (n ⟨g, hg⟩ : ℂ) * period = ((0 : ℤ) : ℂ) * period
    rw [← hn ⟨g, hg⟩ z hz]
    change Φ (g z) - Φ z = ((0 : ℤ) : ℂ) * period
    rw [hgw, he]
    simp
  have hg1 := hinj (hχ.trans (map_one χ).symm)
  have heval := congrArg (fun v : Γ => v.val z) hg1
  exact heval.symm.trans hgw

private theorem puncture {C : Set ℂ} {F : ℂ → ℂ} {α : ℝ}
    (hα : 0 < α) (hC : IsDomain C) (hsc : IsSimplyConnected C)
    (hF : HolomorphicOn C F) (hm : MapsTo F C (disk 0 α))
    {Γ : AffinePermGroup} (hΓ : IsDiscreteRealAffineGroupOn C Γ)
    (hpres : ∀ g ∈ Γ, ∀ z ∈ C, F (g z) = F z)
    (htrans : ∀ z ∈ C, ∀ w ∈ C, F z = F w → ∃ g ∈ Γ, g z = w)
    {ψ φ : ℂ → ℂ} (hψ : BiholomorphicPair unitDisk C ψ φ)
    (hb : ∀ᵐ θ : ℝ ∂volume, ∃ y : ℂ, α ≤ ‖y‖ ∧
      HiReflectionSpec.nontangentialLimit (F ∘ ψ) unitDisk
        (HiRadialWeightSpec.radialPoint 1 θ) y)
    {a : ℂ} (ha : a ∈ disk 0 α) (ha' : a ∉ F '' C) :
    ∃ M Mi Φ Φi : ℂ → ℂ, BiholomorphicPair (disk 0 α) unitDisk M Mi ∧ M a = 0 ∧
      BiholomorphicPair C halfPlane Φ Φi ∧ EqOn (M ∘ F) (fun z => Complex.exp (-Φ z)) C := by
  let b := a / (α : ℂ)
  have hN : BiholomorphicPair (disk 0 α) unitDisk
      (fun z => z / (α : ℂ)) (fun z => (α : ℂ) * z) := by
    have h := D12Complex.ClassicalDomains.disk_biholomorphicPair 0 α hα
    simp only [D12Complex.HalfplaneAutomorphisms.unitDisk_eq_ball, sub_zero, zero_add] at h
    exact h
  have hb' : b ∈ unitDisk := hN.2.2.1 ha
  let M := DiskPhi b ∘ fun z => z / (α : ℂ)
  have hM := pair_comp hN (D12Complex.DiskAutomorphisms.phi_biholomorphicPair b hb')
  have hMa : M a = 0 := by simp [M, D12Complex.DiskPhi, b]
  have hM_inj : InjOn M (disk 0 α) := hM.2.2.2.2.1.injOn
  have hMF : HolomorphicOn C (M ∘ F) :=
    ⟨hC.2.1, fun z hz => (hM.1.2 _ (hm hz)).comp z (hF.2 z hz)⟩
  obtain ⟨L, hL, hLog⟩ := (simply_connected_planar_calculus C hC hsc).2.1
    (M ∘ F) hMF (fun z hz h => ha' ⟨z, hz, hM_inj (hm hz) ha (h.trans hMa.symm)⟩)
  let Φ := fun z => -L z
  have hΦ : HolomorphicOn C Φ := ⟨hL.1, fun z hz => (hL.2 z hz).neg⟩
  have hΦm : MapsTo Φ C halfPlane := by
    intro z hz
    have h := mem_ball_zero_iff.mp (hM.2.2.1 (hm hz))
    change ‖(M ∘ F) z‖ < 1 at h
    rw [← hLog z hz, Complex.norm_exp, Real.exp_lt_one_iff] at h
    change 0 < (-L z).re
    simpa using neg_pos.mpr h
  let Q := diskCoordinate ∘ (Φ ∘ ψ)
  have hQm : MapsTo Q unitDisk unitDisk :=
    coordinatePair.2.2.1.comp (hΦm.comp hψ.2.2.1)
  have hQ : HolomorphicOn unitDisk Q :=
    ⟨hψ.1.1, fun z hz => (coordinatePair.1.2 _ (hΦm (hψ.2.2.1 hz))).comp z
      ((hΦ.2 _ (hψ.2.2.1 hz)).comp z (hψ.1.2 z hz))⟩
  have hQb : ∀ a ∈ unitDisk, RadialNorm (DiskPhi a ∘ Q) := by
    intro a ha
    have p := D12Complex.DiskAutomorphisms.phi_biholomorphicPair a ha
    let H := halfPlaneCoordinate ∘ D12Complex.DiskPhiInv a
    have hH : ContinuousOn H unitDisk := fun z hz =>
      ((coordinatePair.2.1.2 _ (p.2.2.2.1 hz)).comp z
        (p.2.1.2 z hz)).continuousAt.continuousWithinAt
    let E := fun z => Complex.exp (-(H z))
    have hE : ContinuousOn E unitDisk :=
      Complex.continuous_exp.comp_continuousOn hH.neg
    have hED : MapsTo E unitDisk unitDisk := by
      intro z hz
      have hp : 0 < (H z).re := coordinatePair.2.2.2.1 (p.2.2.2.1 hz)
      apply mem_ball_zero_iff.mpr
      change ‖Complex.exp (-(H z))‖ < 1
      rw [Complex.norm_exp, Real.exp_lt_one_iff, Complex.neg_re]
      exact neg_lt_zero.mpr hp
    let T := (fun z : ℂ => (α : ℂ) * z) ∘ D12Complex.DiskPhiInv b
    have hT : ContinuousOn T unitDisk :=
      fun z hz => (hM.2.1.2 z hz).continuousAt.continuousWithinAt
    have he (z : ℂ) (hz : z ∈ unitDisk) :
        (T ∘ E) (DiskPhi a (Q z)) = F (ψ z) := by
      have hz' := hψ.2.2.1 hz
      have e : E (DiskPhi a (Q z)) = M (F (ψ z)) := by
        change Complex.exp (-halfPlaneCoordinate (D12Complex.DiskPhiInv a (DiskPhi a (Q z)))) = _
        rw [p.2.2.2.2.1 (hQm hz)]
        change Complex.exp (-halfPlaneCoordinate (diskCoordinate (Φ (ψ z)))) = _
        rw [coordinatePair.2.2.2.2.1 (hΦm hz')]
        simpa only [Φ, neg_neg, Function.comp_apply] using hLog _ hz'
      exact (congrArg T e).trans (hM.2.2.2.2.1 (hm hz'))
    unfold RadialNorm
    filter_upwards [ae_restrict_of_ae (s := Ioc (0 : ℝ) (2 * Real.pi)) hb] with θ hθ
    obtain ⟨w, hw, hwlim⟩ := hθ
    have hrad : Tendsto (fun t => F (ψ (circleMap 0 t θ)))
        (𝓝[<] (1 : ℝ)) (𝓝 w) := by
      simpa [Function.comp_def, HiRadialWeightSpec.radialPoint, circleMap, mul_comm]
        using radial_nt hwlim
    refine tendsto_order.2 ⟨?_, ?_⟩
    · intro s hs
      have hsub : Metric.closedBall (0 : ℂ) s ⊆ unitDisk :=
        fun _ hz => mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz).trans_lt hs)
      have hK := (isCompact_closedBall (0 : ℂ) s).image_of_continuousOn
        ((hT.comp hE hED).mono hsub)
      have hn : w ∈ ((T ∘ E) '' Metric.closedBall (0 : ℂ) s)ᶜ := by
        rintro ⟨z, hz, e⟩
        have hlt : ‖(T ∘ E) z‖ < α :=
          mem_ball_zero_iff.mp (hM.2.2.2.1 (hED (hsub hz)))
        exact (not_lt_of_ge hw) (e ▸ hlt)
      filter_upwards [eventually_positive_lt_one, hrad.eventually
        (hK.isClosed.isOpen_compl.mem_nhds hn)] with t ht hout
      exact lt_of_not_ge fun h => hout ⟨_, mem_closedBall_zero_iff.mpr h,
        he _ (circleMap_mem_disk ht.1.le ht.2 θ)⟩
    · intro s hs
      filter_upwards [eventually_positive_lt_one] with t ht
      exact (mem_ball_zero_iff.mp (p.2.2.1 (hQm
        (circleMap_mem_disk ht.1.le ht.2 θ)))).trans hs
  obtain ⟨hdQ, hfull⟩ := radial_disk_range Q hQ hQm hQb
  have hdΦ : halfPlane ⊆ closure (Φ '' C) := by
    intro w hw
    have hc : ContinuousAt halfPlaneCoordinate (diskCoordinate w) :=
      (coordinatePair.2.1.2 _ (coordinatePair.2.2.1 hw)).continuousAt
    have hh := mem_closure_image hc (hdQ (coordinatePair.2.2.1 hw))
    rw [coordinatePair.2.2.2.2.1 hw] at hh
    refine closure_mono ?_ hh
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨ψ z, hψ.2.2.1 hz, (coordinatePair.2.2.2.2.1 (hΦm (hψ.2.2.1 hz))).symm⟩
  have hoΦ : IsOpen (Φ '' C) := by
    have hd : DifferentiableOn ℂ Φ C := fun z hz => (hΦ.2 z hz).differentiableWithinAt
    rcases (hd.analyticOnNhd hC.2.1).is_constant_or_isOpen hC.2.2 with ⟨c, hc⟩ | ho
    · have hsub : Φ '' C ⊆ {c} := by
        rintro _ ⟨z, hz, rfl⟩
        exact hc z hz
      have h : halfPlane ⊆ {c} := by
        have hh := hdΦ.trans (closure_mono hsub)
        rwa [isClosed_singleton.closure_eq] at hh
      have h1 : (1 : ℂ) = c := h (by norm_num [halfPlane])
      have h2 : (2 : ℂ) = c := h (by norm_num [halfPlane])
      exact (by norm_num : (1 : ℂ) ≠ 2) (h1.trans h2.symm) |>.elim
    · exact ho C subset_rfl hC.2.1
  have hfiber (z : ℂ) (hz : z ∈ C) (w : ℂ) (hw : w ∈ C) :
      Complex.exp (Φ z) = Complex.exp (Φ w) ↔ F z = F w := by
    simp only [Φ, Complex.exp_neg, inv_inj, hLog z hz, hLog w hw, Function.comp_apply]
    exact ⟨hM_inj (hm hz) (hm hw), congrArg M⟩
  have hΦi := lift_injective hC hψ hΓ hpres htrans hΦ hΦm hoΦ hdΦ hfiber
  have hQi : InjOn Q unitDisk := coordinatePair.2.2.2.2.1.injOn.comp
    (hΦi.comp hψ.2.2.2.2.1.injOn hψ.2.2.1) (hΦm.comp hψ.2.2.1)
  obtain ⟨Qi, hQi'⟩ := hfull hQi
  let Ψ := ψ ∘ (Qi ∘ diskCoordinate)
  have hΨ := pair_comp (pair_comp (pair_symm hψ) hQi') (pair_symm coordinatePair)
  have hEq : EqOn (halfPlaneCoordinate ∘ (Q ∘ φ)) Φ C := by
    intro z hz
    change halfPlaneCoordinate (diskCoordinate (Φ (ψ (φ z)))) = Φ z
    rw [hψ.2.2.2.2.2 hz, coordinatePair.2.2.2.2.1 (hΦm hz)]
  refine ⟨M, _, Φ, Ψ, hM, hMa, ?_, fun z hz => by simpa [Φ] using (hLog z hz).symm⟩
  refine ⟨hΦ, hΨ.2.1, hΦm, hΨ.2.2.2.1, ?_, ?_⟩
  · intro z hz
    rw [← hEq hz]
    exact hΨ.2.2.2.2.1 hz
  · intro w hw
    rw [← hEq (show Ψ w ∈ C from hΨ.2.2.2.1 hw)]
    exact hΨ.2.2.2.2.2 hw

end HiPuncture

open Set DiskSpec HiDiscreteAffineSpec HiPuncture HiRescaledSpec

open private FiberOrbits action_full_fiber orbits_of_fibers action_hyperbolic
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiAction
open private sectors_of_orbits domain_of_pair affinePerm coefficientGroup
  coefficientGroup_discrete from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiSectors
open private circle_mem_iff outer_from_sectors from
  MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiInner

private theorem puncture_of_orbits :
    FiberOrbits → HiActionSpec.rescaledFiberGroup_geometry_type →
    (HiInnerSpec.rescaledFiberInner_type ∨ HiContinuationSpec.rescaledComponentRelationGap_type) →
    HiPunctureSpec.rescaledFiberPuncture_type := by
  intro fibers geometry source d f u h α hp h₀ hα a ha ha'
  let C := h.positiveComponent α
  have hCsub : C ⊆ h.kernel ∩ h.F ⁻¹' disk 0 α := connectedComponentIn_subset _ _
  have hF : HolomorphicOn h.kernel h.F := hp.1.2.2.2.2.2.2.1.1
  have hK₀ : (0 : ℂ) ∈ h.kernel := mem_connectedComponentIn hp.1.2.2.2.1.2.1
  have h₀C : (0 : ℂ) ∈ C := mem_connectedComponentIn
    (show (0 : ℂ) ∈ h.kernel ∩ h.F ⁻¹' disk 0 α from ⟨hK₀, mem_ball_zero_iff.mpr h₀⟩)
  have hm : MapsTo h.F C (disk 0 α) := fun z hz => (hCsub hz).2
  have hce : HiActionSpec.rescaledFiberDomain_value h α = C := by
    simp [HiActionSpec.rescaledFiberDomain_value, hp.2.1, C]
  have hz : (0 : ℂ) ∈ HiActionSpec.rescaledFiberDomain_value h α := by rwa [hce]
  obtain ⟨ψ, φ, hψ', _⟩ :=
    (action_hyperbolic (h := h) α (Or.inl hp) (fun _ => ⟨h₀, hα⟩)).2 0 hz
  rw [hce] at hψ'
  obtain ⟨hC, hsc, _⟩ := domain_of_pair hψ'
  have hgeom := geometry (h := h) α (Or.inl hp) (fun _ => ⟨h₀, hα⟩)
  have hfib := fibers (h := h) α (Or.inl hp) (fun _ => ⟨h₀, hα⟩)
  dsimp only at hgeom hfib
  rw [hce] at hgeom hfib
  obtain ⟨_, hid, hmul, hinv, hd, _, _⟩ := hgeom
  let Γ := coefficientGroup (HiActionSpec.affineFiberGroup_value C h.F) hid hmul hinv
  have hΓ : IsDiscreteRealAffineGroupOn C Γ :=
    coefficientGroup_discrete (U := C) (F := h.F)
      (Γ := HiActionSpec.affineFiberGroup_value C h.F) rfl hid hmul hinv hd
  have hpres : ∀ g ∈ Γ, ∀ z ∈ C, h.F (g z) = h.F z := by
    rintro g ⟨p, hp, he⟩ z hz
    rw [he]
    exact (hp.2.2 hz).symm
  have htrans : ∀ z ∈ C, ∀ w ∈ C, h.F z = h.F w → ∃ g ∈ Γ, g z = w := by
    intro z hz w hw he
    obtain ⟨p, hp, hzw⟩ := hfib z hz w hw he
    exact ⟨affinePerm p.1 p.2 hp.1, ⟨p, hp, fun _ => rfl⟩, hzw⟩
  refine puncture ((norm_nonneg _).trans_lt h₀) hC hsc
    ⟨hC.2.1, fun z hz => hF.2 z (hCsub hz).1⟩ hm hΓ hpres htrans hψ' ?_ ha ha'
  rcases source with old | gap
  · filter_upwards [(old (h := h) α hp h₀ hα ψ φ hψ').2.2] with θ ht
    obtain ⟨w, hw, hwlim⟩ := ht
    have hpos : 0 < α := (norm_nonneg _).trans_lt h₀
    have hn : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
    refine ⟨w * (α : ℂ), ?_, fun M hM => ?_⟩
    · simp [circle_mem_iff.mp hw, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hpos]
    · simpa only [Function.comp_def, div_mul_cancel₀ _ hn] using (hwlim M hM).mul_const (α : ℂ)
  · exact outer_from_sectors fiberSectorBoundary gap (sectors_of_orbits geometry fibers)
      hp h₀ hα hψ'

theorem rescaledFiberPuncture_conditional :
    HiActionSpec.rescaledFiberGroup_fibers_type →
    HiActionSpec.rescaledFiberGroup_geometry_type →
    HiInnerSpec.rescaledFiberInner_type →
    HiPunctureSpec.rescaledFiberPuncture_type := by
  intro fibers geometry inner
  exact puncture_of_orbits (orbits_of_fibers fibers) geometry (Or.inl inner)

theorem _root_.«YeChenII».«rescaledFiberPuncture» : _root_.«YeChenII».«HiPunctureSpec».«rescaledFiberPuncture_type» := by
  exact puncture_of_orbits (action_full_fiber rescaledZeroLagRelation_automorphism)
    rescaledFiberGroup_geometry (Or.inr rescaledComponentRelationGap)

end YeChenII

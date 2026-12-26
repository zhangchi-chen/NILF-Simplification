import MathGenome.Internal.RationalMapsRigidity.YeChenII.Branching.Obstacles
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.BaseTransport
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiPrepended
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.JuliaExist
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.Mark
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.EnThick
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Normal
import Batteries.Tactic.OpenPrivate

noncomputable section

open Filter Set Function MeasureTheory
open scoped Topology ENNReal
open D12Complex (SphereCoordinate sphereCoordinate)

namespace YeChenII

open DiskSpec CoverdefsSpec GermSpec
open LimitSpec (FreeUltrafilter freeFilter chartInverse chartInverseDomain)
open HiPrependedSpec (prependedRadius)
open HiFlightDataSpec (CriticalFlightData FlightWitnessPrefix FlightUnitLebesguePoint)
open HiFlightDataSpec.CriticalFlightSegment

open private thicknessData distance_bound_from_center from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.EnThick
open private physical_center physical_holomorphic physical_derivative physical_normalizer boundary_pos
  boundary_le_dist from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Thickness
open private sphericalSpace sphericalSpace_dist from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Normal
attribute [local instance] sphericalSpace
open private holomorphic_restrict from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs
open private holContinuous id_norm from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Radius

private theorem prepended_preimage {d : ℕ} {f : Rat d} {u : FreeUltrafilter}
    (a : CriticalFlightData f u) (n L M : ℕ) :
    a.toCriticalFlightSegment.level n (L + M) =
      ratIterate f L ⁻¹' a.toCriticalFlightSegment.level n M := by
  ext x
  change (f.val^[((a.levels.history n).base + (L + M))]) x ∉ (a.levels.history n).seed ↔
    (f.val^[((a.levels.history n).base + M)]) ((f.val^[L]) x) ∉ (a.levels.history n).seed
  rw [← Function.iterate_add_apply]
  rw [show (a.levels.history n).base + (L + M) = (a.levels.history n).base + M + L by omega]

private theorem prepended_iterate_holomorphic {d : ℕ} (f : Rat d) (k : ℕ) :
    Holomorphic (M := .sphere) (N := .sphere) univ (ratIterate f k) := by
  obtain ⟨g, hg⟩ := rat_iterate f k
  change Holomorphic (M := .sphere) (N := .sphere) univ (RatdefsSpec.ratIterate f k)
  rw [← hg]
  exact rat_holomorphic g

private theorem prepended_iterate_julia {d : ℕ} (f : Rat d) (k : ℕ) {x : S}
    (hx : ratIterate f k x ∈ juliaSet f) : x ∈ juliaSet f := by
  induction k generalizing x with
  | zero => exact hx
  | succ k ih =>
    change (f.val^[k + 1]) x ∈ juliaSet f at hx
    rw [Function.iterate_succ_apply] at hx
    have h := ih (x := f.val x) hx
    change x ∈ f.val ⁻¹' DynSpec.juliaSet f at h
    rwa [juliaSet_preimage f] at h

private theorem inverse_norm_product {d : ℕ} (f : Rat d) (k : ℕ)
    {V : Set S} {p : S} {I : S → S} (hI : Holomorphic (M := .sphere) (N := .sphere) V I)
    (hp : p ∈ V) (hinv : EqOn (ratIterate f k ∘ I) id V) :
    sphereSphericalDeriv (ratIterate f k) (I p) * sphereSphericalDeriv I p = 1 := by
  have hF := prepended_iterate_holomorphic f k
  have hm := mapsTo_univ I V
  exact (Germs.derivative_norm_comp hI hF hm hp).symm.trans
    (id_norm (Germs.holomorphic_comp hI hF hm) hp hinv)

private theorem radius_positive {U : Set S} {x : S} (hU : IsHyperbolic U) (hx : x ∈ U) :
    0 < coveringRadius U x := by
  obtain ⟨p, hp⟩ := hU.2 x hx
  exact (pointedDiskCover_radius (M := .sphere) hp).2

private theorem flightLevels_hyperbolic {d : ℕ} {f : Rat d} {u : FreeUltrafilter}
    (a : CriticalFlightData f u) :
    ∃ l : ℝ, 0 < l ∧ ∀ n i,
      IsHyperbolic (a.toCriticalFlightSegment.level n i) ∧
      (a.toCriticalFlightSegment.level n i)ᶜ.Nonempty ∧
      ∀ x ∈ a.toCriticalFlightSegment.level n i,
        l * coveringRadius (a.toCriticalFlightSegment.level n i) x ≤
          boundaryDistance (a.toCriticalFlightSegment.level n i) x := by
  obtain ⟨l, hl, h⟩ := thicknessData a.levels.uniform_thickness
  exact ⟨l, hl, fun n i => h _ ⟨(n, (a.levels.history n).base + i), rfl⟩⟩

private theorem source_mem_segment {d : ℕ} {f : Rat d} {u : FreeUltrafilter}
    (a : CriticalFlightData f u) :
    ∀ᶠ n in freeFilter u,
      a.p.val ∈ a.toCriticalFlightSegment.level n (a.toCriticalFlightSegment.length n) := by
  filter_upwards [a.critical_source] with n hn
  rw [← hn]
  exact (a.levels.history n).source_mem_level

/-- Compare both radii using disks in the current level system. -/
private theorem witness_radius_comparison {d : ℕ} {f : Rat d} {u : FreeUltrafilter}
    (a : CriticalFlightData f u) (b : FlightWitnessPrefix) (hb : a.witnessPrefix = some b) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ n in freeFilter u,
      a.source n ∈ juliaSet f ∧
      a.source n ∈ a.toCriticalFlightSegment.level n (a.totalLength n) ∧
      ratIterate f (a.prefixLength n) (a.source n) = a.p.val ∧
      0 < prependedRadius a n ∧
      κ * a.toCriticalFlightSegment.sourceRadius n *
        sphereSphericalDeriv (b.inverse n) a.p.val ≤ prependedRadius a n ∧
      prependedRadius a n ≤ a.toCriticalFlightSegment.sourceRadius n *
        sphereSphericalDeriv (b.inverse n) a.p.val ∧
      sphericalDist (a.source n) a.xStar ≤
        b.bound * a.toCriticalFlightSegment.sourceRadius n * sphereSphericalDeriv (b.inverse n) a.p.val := by
  have hw := a.source_case
  rw [hb] at hw
  obtain ⟨hB, hw, _⟩ := hw
  obtain ⟨l, hl, ht⟩ := flightLevels_hyperbolic a
  have hBpos : 0 < b.bound := by linarith
  let κ := min l (1 / b.bound)
  have hκ : 0 < κ := lt_min hl (by positivity)
  refine ⟨κ, hκ, ?_⟩
  filter_upwards [hw, source_mem_segment a] with n hn hp
  let M := a.toCriticalFlightSegment.length n
  let L := b.time n
  let U := a.toCriticalFlightSegment.level n (L + M)
  let V := a.toCriticalFlightSegment.level n M
  let p := a.p.val
  let x := b.inverse n p
  let s := a.toCriticalFlightSegment.sourceRadius n
  let I := b.inverse n
  let F := ratIterate f L
  let W := sphericalDisk p (s / b.bound)
  obtain ⟨_, _, _, hs, _, _, hI, hFI, hxd⟩ := hn.1
  have hW : p ∈ W := by
    change sphericalDist p p < _
    rw [← sphericalSpace_dist]
    simpa using (div_pos hs hBpos : 0 < s / b.bound)
  have hFp : F x = p := hFI hW
  have hUV : U = F ⁻¹' V := prepended_preimage a n L M
  have hx : x ∈ U := by rw [hUV]; change F x ∈ V; rwa [hFp]
  have hxJ : x ∈ juliaSet f := prepended_iterate_julia f L (by change F x ∈ juliaSet f; rw [hFp]; exact a.p_julia)
  have hU := (ht n (L + M)).1
  have hV := (ht n M).1
  have hρ := radius_positive hU hx
  have hρx : prependedRadius a n = coveringRadius U x := by
    simp only [prependedRadius, CriticalFlightData.totalLength, CriticalFlightData.prefixLength,
      CriticalFlightData.source, hb]
    rfl
  have hxl : a.source n = x := by simp [CriticalFlightData.source, hb, x, p]
  have hL : a.prefixLength n = L := by simp [CriticalFlightData.prefixLength, hb, L]
  have hN : a.totalLength n = L + M := by simp [CriticalFlightData.totalLength, hL, M]
  refine ⟨hxl ▸ hxJ, by simpa only [hxl,hN] using hx, by simpa only [hxl,hL] using hFp,
    hρx.symm ▸ hρ, ?_, ?_, by simpa only [hxl] using hxd⟩
  · let P := A a.pCoord a.pPhase p (κ * s)
    have hPs := mul_pos hκ hs
    have hIH : Holomorphic (M := .sphere) (N := .sphere) W I := hI.1
    have hP := physical_holomorphic a.pCoord a.pPhase p (κ * s) hPs unitDisk Metric.isOpen_ball
    have hP0 := physical_center a.pCoord a.pPhase p a.p_in_chart (κ * s)
    have hPv (z : ℂ) (hz : z ∈ unitDisk) : sphericalDist p (P z) < κ * s := by
      have hz' : ‖z‖ < 1 := by simpa [DiskSpec.unitDisk, DiskSpec.disk, Metric.mem_ball] using hz
      change DiskSpec.sphericalDist p (DiskSpec.A a.pCoord a.pPhase p (κ * s) z) < _
      rw [physicalChart_dist a.pCoord a.pPhase p a.p_in_chart _ hPs]
      exact (Real.arctan_le_self (by positivity)).trans_lt (by nlinarith only [hPs, hz'])
    have hPW : MapsTo P unitDisk W := fun z hz =>
      (hPv z hz).trans_le (by
        simpa [κ, s, div_eq_mul_inv, mul_comm] using
          mul_le_mul_of_nonneg_right (min_le_right l (1 / b.bound)) hs.le)
    have hPV : MapsTo P unitDisk V := by
      intro z hz
      by_contra hnV
      have hbd := (ht n M).2.2 p hp
      have hcompl : P z ∈ Vᶜ := hnV
      have h := boundary_le_dist (x := p) hcompl
      exact (not_lt_of_ge ((mul_le_mul_of_nonneg_right (min_le_left l (1 / b.bound)) hs.le).trans
        (hbd.trans h))) (hPv z hz)
    have hIP := Germs.holomorphic_comp hP hIH hPW
    have hIPU : MapsTo (I ∘ P) unitDisk U := by
      intro z hz
      rw [hUV]
      change F (I (P z)) ∈ V
      rw [show F (I (P z)) = P z from hFI (hPW hz)]
      exact hPV hz
    have hD := Germs.derivative_norm_comp hP hIH hPW
      (Metric.mem_ball_self (show (0 : ℝ) < 1 by norm_num) : (0 : ℂ) ∈ unitDisk)
    rw [hP0, physical_derivative a.pCoord a.pPhase p a.p_in_chart _ hPs] at hD
    rw [hρx]
    apply (coveringRadius_isGreatest (M := .sphere) hU hx).2
    refine ⟨I ∘ P, hIP, hIPU, congrArg I hP0, ?_⟩
    rw [hD]
    change κ * s * sphereSphericalDeriv I p =
      sphereSphericalDeriv I p * (κ * s / (1 + (κ * s) ^ 2 * ‖(0 : ℂ)‖ ^ 2))
    simp [mul_comm]
  · have hmaps : MapsTo F U V := by rw [hUV]; exact mapsTo_preimage F V
    have hle := coveringRadius_comp_le (M := .sphere) (N := .sphere) hU hV
      (holomorphic_restrict (prepended_iterate_holomorphic f L) hU.1 (subset_univ U))
      hmaps x hx
    have hIH : Holomorphic (M := .sphere) (N := .sphere) W I := hI.1
    have hprod := inverse_norm_product f L hIH hW hFI
    have hD : 0 ≤ sphereSphericalDeriv I p := by
      change 0 ≤ DiskSpec.sphereSphericalDeriv I p
      unfold DiskSpec.sphereSphericalDeriv
      split <;> exact div_nonneg (D12Complex.SphericalDerivative.sphericalDeriv_nonneg _ _) (by
        unfold DiskSpec.sphericalDensity
        positivity)
    rw [hρx]
    change DiskSpec.sphereSphericalDeriv F x * coveringRadius U x ≤ coveringRadius V (F x) at hle
    rw [hFp] at hle
    have h := mul_le_mul_of_nonneg_right hle hD
    change DiskSpec.sphereSphericalDeriv F x * coveringRadius U x * DiskSpec.sphereSphericalDeriv I p ≤ _ at h
    rw [mul_right_comm, hprod, one_mul] at h
    exact h


private theorem radius_vanishes {d : ℕ} {f : Rat d} {u : FreeUltrafilter}
    (a : CriticalFlightData f u) (k : ℕ → ℕ) (x : ℕ → S)
    (hx : ∀ᶠ n in freeFilter u, x n ∈ juliaSet f) :
    Tendsto (fun n => CoverdefsSpec.coveringRadius (a.toCriticalFlightSegment.level n (k n)) (x n))
      (freeFilter u) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨K, hK⟩ := a.levels.uniform_decay ε hε
  filter_upwards [a.levels.base_tendsto.eventually (eventually_ge_atTop K), hx] with n hn hx
  rw [Real.dist_eq, sub_zero]
  exact hK n ((a.levels.history n).base + k n) (hn.trans (Nat.le_add_right _ _)) (x n) hx

theorem prependedGeometry : HiPrependedSpec.prependedGeometry_type := by
  intro d f u a
  cases hw : a.witnessPrefix with
  | none =>
    have hx (n : ℕ) : a.source n = a.p.val := by simp [CriticalFlightData.source, hw]
    have hL (n : ℕ) : a.prefixLength n = 0 := by simp [CriticalFlightData.prefixLength, hw]
    have hN (n : ℕ) : a.totalLength n = a.toCriticalFlightSegment.length n := by
      simp [CriticalFlightData.totalLength, hL]
    have he : ∀ᶠ n in freeFilter u, a.source n ∈ juliaSet f ∧
        a.source n ∈ a.toCriticalFlightSegment.level n (a.totalLength n) ∧
        ratIterate f (a.prefixLength n) (a.source n) = a.p.val ∧ 0 < prependedRadius a n := by
      obtain ⟨_, _, ht⟩ := flightLevels_hyperbolic a
      filter_upwards [source_mem_segment a] with n hn
      rw [hx, hL, hN]
      exact ⟨a.p_julia, hn, rfl, by
        rw [prependedRadius, hx, hN]
        exact radius_positive (ht n _).1 hn⟩
    exact ⟨he, radius_vanishes a a.totalLength a.source (he.mono fun _ h => h.1),
      funext fun n => by simp [prependedRadius, hN, hx, HiFlightDataSpec.CriticalFlightSegment.sourceRadius]⟩
  | some b =>
    obtain ⟨κ, hκ, he⟩ := witness_radius_comparison a b hw
    have hmem : ∀ᶠ n in freeFilter u, a.source n ∈ juliaSet f ∧
        a.source n ∈ a.toCriticalFlightSegment.level n (a.totalLength n) ∧
        ratIterate f (a.prefixLength n) (a.source n) = a.p.val ∧ 0 < prependedRadius a n := he.mono fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
    have hbig : LimitSpec.ScaleIsBigO (freeFilter u) (fun n => sphericalDist (a.source n) a.xStar)
        (prependedRadius a) := by
      refine ⟨he.mono fun _ h => h.2.2.2.1, Asymptotics.isBigO_iff.mpr ⟨b.bound / κ, ?_⟩⟩
      filter_upwards [he] with n hn
      have hB := a.source_case
      rw [hw] at hB
      have hbpos : 0 < b.bound := by linarith [hB.1]
      have hd : 0 ≤ sphericalDist (a.source n) a.xStar := by
        rw [← sphericalSpace_dist]; exact dist_nonneg
      rw [Real.norm_eq_abs, abs_of_nonneg hd, Real.norm_eq_abs, abs_of_pos hn.2.2.2.1]
      refine hn.2.2.2.2.2.2.trans ?_
      calc
        _ = (b.bound / κ) *
            (κ * a.toCriticalFlightSegment.sourceRadius n *
              sphereSphericalDeriv (b.inverse n) a.p.val) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hn.2.2.2.2.1 (by positivity)
    exact ⟨hmem, radius_vanishes a a.totalLength a.source (he.mono fun _ h => h.1),
      ⟨κ, hκ, he.mono fun _ h => ⟨h.2.2.2.2.1, h.2.2.2.2.2.1⟩⟩, hbig⟩

private theorem lebesgueValue_of_flight {μ : CoefficientSpec.SphereCoefficient univ} {x : S}
    (h : FlightUnitLebesguePoint μ x) :
    ∃ (c : SphereCoordinate) (ω : UnitPhase),
      MarkSpec.coefficientLebesgueValue c μ x (ω : ℂ) := by
  obtain ⟨c, ω, hc, _, hlim⟩ := h
  refine ⟨c, ω, hc, ?_⟩
  intro ε hε
  have he := hlim.eventually (gt_mem_nhds hε)
  change ∀ᶠ r in 𝓝[Set.Ioi 0] (0 : ℝ), _ at he
  change {r | _} ∈ 𝓝[Set.Ioi 0] (0 : ℝ) at he
  obtain ⟨B, hB, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp he
  obtain ⟨δ, hδ, hδB⟩ := Metric.mem_nhds_iff.mp hB
  refine ⟨δ, hδ, fun r hr hrδ => ?_⟩
  have hrB : r ∈ B := hδB (by simpa [Real.dist_eq, abs_of_pos hr] using hrδ)
  have h := hsub (show r ∈ B ∩ Ioi 0 from ⟨hrB, hr⟩)
  rw [mem_ofPred_eq, setAverage_eq] at h
  simpa [DiskSpec.disk, DiskSpec.planeArea, measureReal_def, Complex.volume_ball,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr.le, div_eq_inv_mul,
    mul_comm Real.pi] using h


private theorem prependedField {d : ℕ} {f : Rat d} {u : FreeUltrafilter}
    (a : CriticalFlightData f u) :
    ∃ (c : SphereCoordinate) (v ω : UnitPhase),
      (∃ x ∈ (sphereCoordinate c).source, Tendsto a.source (freeFilter u) (𝓝 x)) ∧
      (∀ᶠ n in freeFilter u, a.source n ∈ (sphereCoordinate c).source) ∧
      CoefficientSpec.CoefficientTendstoLocallyL1 (freeFilter u) (fun _ => univ)
        (fun n => CoefficientSpec.planeSphereBeltramiPull
          (A c v (a.source n) (prependedRadius a n)) a.μ) univ (fun _ => (ω : ℂ)) := by
  obtain ⟨_, hρ, hcase⟩ := prependedGeometry a
  have hs := a.source_case
  cases h : a.witnessPrefix with
  | none =>
    rw [h] at hs hcase
    obtain ⟨ω, hω⟩ := hs
    have hx (n : ℕ) : a.source n = a.p.val := by simp [CriticalFlightData.source, h]
    exact ⟨a.pCoord, a.pPhase, ω,
      ⟨a.p.val, a.p_in_chart, tendsto_const_nhds.congr (fun n => (hx n).symm)⟩,
      Eventually.of_forall fun n => hx n ▸ a.p_in_chart,
      by simpa only [hcase, hx] using hω⟩
  | some b =>
    rw [h] at hcase
    obtain ⟨_, hbig⟩ := hcase
    obtain ⟨c, ω, hω⟩ := lebesgueValue_of_flight a.xStar_lebesgue
    have hzero := hbig.2.trans_tendsto hρ
    have hxlim : Tendsto a.source (freeFilter u) (𝓝 a.xStar) :=
      tendsto_iff_dist_tendsto_zero.mpr (by simpa only [sphericalSpace_dist] using hzero)
    have hxc := hxlim.eventually (((localPhysicalRotations.2 c ω).1).mem_nhds hω.1)
    let v : UnitPhase := ⟨1, norm_one⟩
    refine ⟨c, v, ω, ⟨a.xStar, hω.1, hxlim⟩, hxc, ?_⟩
    simpa [v, CoefficientSpec.beltramiPullValue] using
      lebesgueMark_blowup (freeFilter u) c v a.μ a.xStar (ω : ℂ)
        a.normalized.2 hω ω.property a.source (prependedRadius a) hxc hρ hbig


open private distance_off_component from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Metric
open private tan_le_twice from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.EnThick

/-- A small source disk has bounded hyperbolic radius, which contracts under
the prefix. Thickness converts the resulting target distance to physical units. -/
private theorem prefix_bounded {d : ℕ} {f : Rat d} {u : FreeUltrafilter}
    (a : CriticalFlightData f u) (c : SphereCoordinate) (v : UnitPhase)
    (hc : ∀ᶠ n in freeFilter u, a.source n ∈ (sphereCoordinate c).source) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ᶠ n in freeFilter u, ∀ z ∈ disk 0 ε,
      ∃ w : ℂ, ‖w‖ ≤ C ∧
        A a.pCoord a.pPhase a.p.val (a.toCriticalFlightSegment.sourceRadius n) w =
          ratIterate f (a.prefixLength n) (A c v (a.source n) (prependedRadius a n) z) := by
  obtain ⟨hgeom, _, _⟩ := prependedGeometry a
  have hs0 : Tendsto a.toCriticalFlightSegment.sourceRadius (freeFilter u) (𝓝 0) :=
    radius_vanishes a a.toCriticalFlightSegment.length (fun _ => a.p.val)
      (Eventually.of_forall fun _ => a.p_julia)
  obtain ⟨l, hl, ht⟩ := flightLevels_hyperbolic a
  obtain ⟨ε, K, hε, hK, hsmall⟩ := thick_smallBall a.levels.uniform_thickness
  let C := Real.exp (K * ε / l)
  have hC : 0 < C := Real.exp_pos _
  refine ⟨ε, 2 * C, hε, by positivity, ?_⟩
  have hnsmall : ∀ᶠ n in freeFilter u,
      a.toCriticalFlightSegment.sourceRadius n < Real.pi / (3 * C) :=
    hs0.eventually (gt_mem_nhds (by positivity))
  filter_upwards [hgeom, hc, hnsmall, source_mem_segment a] with n hn hcn hsn hp z hz
  let M := a.toCriticalFlightSegment.length n
  let L := a.prefixLength n
  let U := a.toCriticalFlightSegment.level n (L + M)
  let V := a.toCriticalFlightSegment.level n M
  let x := a.source n
  let p := a.p.val
  let s := a.toCriticalFlightSegment.sourceRadius n
  let ρ := prependedRadius a n
  let F := ratIterate f L
  let y := A c v x ρ z
  have hU := ht n (L + M)
  have hV := ht n M
  have hmap : MapsTo F U V := by
    change MapsTo F (a.toCriticalFlightSegment.level n (L + M)) V
    rw [prepended_preimage]
    exact mapsTo_preimage F V
  have hF := holomorphic_restrict (prepended_iterate_holomorphic f L) hU.1.1 (subset_univ U)
  have hρ : 0 < ρ := hn.2.2.2
  have hs : 0 < s := radius_positive hV.1 hp
  have hu_range : U ∈ Set.range (fun q : ℕ × ℕ =>
      LeveldefsSpec.levelDomain f (a.levels.history q.1).seed q.2) :=
    ⟨(n, (a.levels.history n).base + L + M), by
      change LeveldefsSpec.levelDomain f _ _ = LeveldefsSpec.levelDomain f _ _
      rw [Nat.add_assoc]⟩
  have h := hsmall U hu_range x hn.2.1 ε hε le_rfl
  have hxy : y ∈ sphericalDisk x (ε * ρ) := by
    change DiskSpec.sphericalDist x (DiskSpec.A c v x ρ z) < _
    rw [physicalChart_dist c v x hcn ρ hρ]
    have hz' : ‖z‖ < ε := by simpa [DiskSpec.disk, Metric.mem_ball] using hz
    exact (Real.arctan_le_self (by positivity)).trans_lt (by nlinarith only [hρ, hz'])
  have hxx : x ∈ sphericalDisk x (ε * ρ) := by
    change sphericalDist x x < _
    rw [← sphericalSpace_dist, dist_self]
    positivity
  have hy : y ∈ U := connectedComponentIn_subset U x (h.1 hxy)
  have hdist := (distance_contract (M := .sphere) (N := .sphere) hU.1 hV.1 hF
    hmap x hn.2.1 y hy).trans (h.2 x hxx y hxy)
  change hyperbolicDistance V (F x) (F y) ≤ ENNReal.ofReal (K * ε) at hdist
  have hFx : F x = p := hn.2.2.1
  rw [hFx] at hdist
  have hcomp : F y ∈ connectedComponentIn V p := by
    by_contra hc'
    have htop := distance_off_component (M := .sphere) V p (F y) hc'
    change hyperbolicDistance V p (F y) = ⊤ at htop
    rw [htop] at hdist
    exact ENNReal.ofReal_ne_top (top_le_iff.mp hdist)
  have hd := (distance_bound_from_center hl hV.1 hV.2.1 hV.2.2 hp hcomp).trans hdist
  have hδ := boundary_pos hV.1.1 hV.2.1 hp
  have hlog : l * Real.log (1 + DiskSpec.sphericalDist p (F y) / boundaryDistance V p) ≤ K * ε :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hd
  have hnonneg : 0 ≤ DiskSpec.sphericalDist p (F y) := by
    change 0 ≤ sphericalDist p (F y)
    rw [← sphericalSpace_dist]
    exact dist_nonneg
  have hlog' : Real.log (1 + DiskSpec.sphericalDist p (F y) / boundaryDistance V p) ≤ K * ε / l :=
    (le_div_iff₀ hl).mpr ((mul_comm _ _).le.trans hlog)
  have hb : sphericalDist p (F y) < C * s := by
    have hb' : 1 + DiskSpec.sphericalDist p (F y) / boundaryDistance V p ≤ C := by
      rw [← Real.exp_log (show 0 < 1 + DiskSpec.sphericalDist p (F y) / boundaryDistance V p from add_pos_of_pos_of_nonneg one_pos (div_nonneg hnonneg hδ.le))]
      exact Real.exp_le_exp.mpr hlog'
    have hle := (div_le_iff₀ hδ).mp (show DiskSpec.sphericalDist p (F y) / boundaryDistance V p ≤ C - 1 by linarith)
    have hbd := boundaryDistance_le_coveringRadius hV.1 hV.2.1 p hp
    exact (hle.trans_lt (by nlinarith)).trans_le (mul_le_mul_of_nonneg_left hbd hC.le)
  have hπ : C * s < Real.pi / 3 := by
    change s < _ at hsn
    have hh := (lt_div_iff₀ (show 0 < 3 * C by positivity)).mp hsn
    linarith
  have hdisk := physicalChart_disk a.pCoord a.pPhase p a.p_in_chart s hs (C * s)
    (by positivity) (by linarith [Real.pi_pos])
  obtain ⟨w, hw, hwy⟩ := hdisk.symm ▸ (show F y ∈ DiskSpec.sphericalDisk p (C * s) from hb)
  have hwn : ‖w‖ < Real.tan (C * s) / s := by
    simpa [DiskSpec.disk, Metric.mem_ball] using hw
  refine ⟨w, hwn.le.trans ((div_le_iff₀ hs).mpr ?_), hwy⟩
  simpa only [mul_assoc] using tan_le_twice (mul_nonneg hC.le hs.le) hπ.le



open private bounded_holomorphic_ultralimit from MathGenome.Internal.RationalMapsRigidity.YeChenII.Branching.Obstacles
open private compact_convergence_complex from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.CompactConvergence
open private degree_one_of_chart_derivative from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.BaseTransport
open private holomorphic_id from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs

private theorem prefix_derivative_lower {d : ℕ} {f : Rat d} {u : FreeUltrafilter}
    (a : CriticalFlightData f u) :
    ∃ κ > 0, ∀ᶠ n in freeFilter u,
      κ * a.toCriticalFlightSegment.sourceRadius n ≤
        DiskSpec.sphereSphericalDeriv (ratIterate f (a.prefixLength n)) (a.source n) *
          prependedRadius a n := by
  obtain ⟨_, _, hcase⟩ := prependedGeometry a
  have hw := a.source_case
  cases h : a.witnessPrefix with
  | none =>
    rw [h] at hcase
    refine ⟨1, one_pos, Eventually.of_forall fun n => ?_⟩
    have hL : a.prefixLength n = 0 := by simp [CriticalFlightData.prefixLength, h]
    rw [hL, hcase, one_mul]
    change _ ≤ DiskSpec.sphereSphericalDeriv id (a.source n) * _
    have he : DiskSpec.sphereSphericalDeriv id (a.source n) = 1 :=
      id_norm (M := .sphere) (holomorphic_id (M := .sphere))
        (mem_univ (a.source n)) (fun _ _ => rfl)
    rw [he, one_mul]
  | some b =>
    rw [h] at hw hcase
    obtain ⟨⟨κ, hκ, hr⟩, _⟩ := hcase
    refine ⟨κ, hκ, ?_⟩
    filter_upwards [hw.2.1, hr] with n hn hn'
    have hL : a.prefixLength n = b.time n := by simp [CriticalFlightData.prefixLength, h]
    have hx : a.source n = b.inverse n a.p.val := by simp [CriticalFlightData.source, h]
    rw [hL, hx]
    let s := a.toCriticalFlightSegment.sourceRadius n
    let p := a.p.val
    let F := ratIterate f (b.time n)
    let I := b.inverse n
    have hp : p ∈ DiskSpec.sphericalDisk p (s / b.bound) := by
      change DiskSpec.sphericalDist p p < _
      change sphericalDist p p < _
      rw [← sphericalSpace_dist, dist_self]
      exact div_pos hn.1.2.2.2.1 (by linarith [hw.1])
    have hI : Holomorphic (M := .sphere) (N := .sphere) (DiskSpec.sphericalDisk p (s / b.bound)) I :=
      hn.1.2.2.2.2.2.2.1.1
    have hprod := inverse_norm_product f (b.time n) hI hp hn.1.2.2.2.2.2.2.2.1
    have hd : 0 ≤ DiskSpec.sphereSphericalDeriv F (I p) := by
      unfold DiskSpec.sphereSphericalDeriv
      split <;> exact div_nonneg (D12Complex.SphericalDerivative.sphericalDeriv_nonneg _ _) (by
        unfold DiskSpec.sphericalDensity
        positivity)
    have hm := mul_le_mul_of_nonneg_left hn'.1 hd
    change DiskSpec.sphereSphericalDeriv F (I p) * (κ * s * DiskSpec.sphereSphericalDeriv I p) ≤ _ at hm
    rwa [mul_left_comm, mul_assoc, hprod, mul_one] at hm

private theorem prependedLimitAt {d : ℕ} {f : Rat d} {u : FreeUltrafilter}
    (a : CriticalFlightData f u) (c : SphereCoordinate) (v : UnitPhase)
    (hc : ∀ᶠ n in freeFilter u, a.source n ∈ (sphereCoordinate c).source) :
    let P := fun n => A a.pCoord a.pPhase a.p.val (a.toCriticalFlightSegment.sourceRadius n)
    let Sₙ := fun n => A c v (a.source n) (prependedRadius a n)
    let F := fun n => ratIterate f (a.prefixLength n)
    let H := fun n => F n ∘ Sₙ n
    let D := fun n => H n ⁻¹' chartInverseDomain univ (P n)
    let G := fun n => chartInverse univ (P n) ∘ H n
    ∃ R : ℝ, ∃ g : ℂ → ℂ, 0 < R ∧ g 0 = 0 ∧ UnivalentOn (disk 0 R) g ∧
      CompactConvergenceSpec.HolomorphicConvergence (M := .plane) (N := .plane)
        (freeFilter u) D G (disk 0 R) g ∧
      ∀ᶠ n in freeFilter u, UnivalentOn (disk 0 R) (G n) := by
  classical
  have : (freeFilter u).NeBot := inferInstanceAs u.val.toFilter.NeBot
  intro P Sₙ F H D G
  obtain ⟨R, C, hR, hC, hb⟩ := prefix_bounded a c v hc
  obtain ⟨κ, hκ, hκa⟩ := prefix_derivative_lower a
  obtain ⟨_, _, ht⟩ := flightLevels_hyperbolic a
  have hsh := (source_mem_segment a).mono fun n hn => radius_positive (ht n _).1 hn
  have he : ∀ᶠ n in freeFilter u,
      DiskSpec.HolomorphicOn (D n) (G n) ∧ disk 0 R ⊆ D n ∧
      (∀ z ∈ disk 0 R, ‖G n z‖ ≤ C) ∧ G n 0 = 0 ∧ κ ≤ ‖deriv (G n) 0‖ := by
    filter_upwards [hsh, (prependedGeometry a).1, hc, hb, hκa] with n hs hn hcn hbn hκn
    let s := a.toCriticalFlightSegment.sourceRadius n
    let ρ := prependedRadius a n
    let p := a.p.val
    let x := a.source n
    have hρ : 0 < ρ := hn.2.2.2
    obtain ⟨Q, hQ, hQi, hQP, hQd⟩ := physical_normalizer a.pCoord a.pPhase p a.p_in_chart hs
    change ∀ z, Q (P n z) = DiskSpec.sphereFinite z at hQP
    have hPi : Injective (P n) := by
      intro z w heq
      have heq' := congrArg Q heq
      rw [hQP, hQP] at heq'
      exact OnePoint.coe_injective heq'
    let T := Q ∘ H n
    have hS := physical_holomorphic c v x ρ hρ univ isOpen_univ
    have hH : Holomorphic (M := .plane) (N := .sphere) univ (H n) :=
      Germs.holomorphic_comp hS (prepended_iterate_holomorphic f (a.prefixLength n)) (mapsTo_univ _ _)
    have hT : Holomorphic (M := .plane) (N := .sphere) univ T :=
      Germs.holomorphic_comp hH hQ (mapsTo_univ _ _)
    have hD : D n = T ⁻¹' {DiskSpec.sphereInfty}ᶜ := by
      ext z
      change H n z ∈ P n '' univ ↔ T z ≠ DiskSpec.sphereInfty
      constructor
      · rintro ⟨w, _, hw⟩
        change Q (H n z) ≠ _
        rw [← hw]
        exact fun heq => OnePoint.coe_ne_infty w ((hQP w).symm.trans heq)
      · intro hz
        obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.mp hz
        change DiskSpec.sphereFinite w = Q (H n z) at hw
        exact ⟨w, trivial, hQi ((hQP w).trans hw)⟩
    have hDo : IsOpen (D n) := by rw [hD]; exact (continuousOn_univ.mp (holContinuous hT)).isOpen_preimage _ isClosed_singleton.isOpen_compl
    have hGapply {w z : ℂ} (hw : P n w = H n z) : G n z = w := by
      change invFunOn (P n) univ (H n z) = w
      rw [← hw]
      exact hPi.injOn.leftInvOn_invFunOn (mem_univ w)
    have hcoord (z : ℂ) (hz : z ∈ D n) :
        G n z = coordinateMap (M := .plane) (N := .sphere) () .finite T z := by
      change H n z ∈ P n '' univ at hz
      obtain ⟨w, _, hw⟩ := hz
      change G n z = D12Complex.finiteChart (Q (H n z))
      rw [hGapply hw, ← hw, hQP w]
      rfl
    have hGh : DiskSpec.HolomorphicOn (D n) (G n) := by
      refine ⟨hDo, fun z hz => ?_⟩
      have hTz : T z ∈ (chart (M := .sphere) .finite).source := by
        rw [hD] at hz
        exact hz
      have hcharts := (Germs.holomorphic_iff (M := .plane) (N := .sphere) univ T).mp hT
      have hd := (hcharts.2 z (mem_univ z)).2 () SphereCoordinate.finite (by trivial) hTz
      exact hd.differentiableAt.congr_of_eventuallyEq
        ((show ∀ᶠ w in 𝓝 z, w ∈ D n from hDo.mem_nhds hz).mono fun w hw => hcoord w hw)
    have hRD : disk 0 R ⊆ D n := by
      intro z hz
      obtain ⟨w, _, hw⟩ := hbn z hz
      exact ⟨w, trivial, hw⟩
    have h0R : (0 : ℂ) ∈ disk 0 R := Metric.mem_ball_self hR
    have h0D := hRD h0R
    have hS0 : Sₙ n 0 = x := physical_center c v x hcn ρ
    have hH0 : H n 0 = p := by change F n (Sₙ n 0) = p; rw [hS0]; exact hn.2.2.1
    have hP0 : P n 0 = p := physical_center a.pCoord a.pPhase p a.p_in_chart s
    have hQp : Q p = DiskSpec.sphereFinite 0 := hP0 ▸ hQP 0
    have hT0 : T 0 = DiskSpec.sphereFinite 0 := by change Q (H n 0) = _; rwa [hH0]
    have hG0 := hGapply (hP0.trans hH0.symm)
    refine ⟨hGh, hRD, fun z hz => ?_, hG0, ?_⟩
    · obtain ⟨w, hwb, hw⟩ := hbn z hz
      rwa [hGapply hw]
    · have hTfin : T 0 ∈ (chart (M := .sphere) .finite).source := by
        rw [hT0]
        exact OnePoint.coe_ne_infty _
      have hev : G n =ᶠ[𝓝 (0 : ℂ)] coordinateMap (M := .plane) (N := .sphere) () .finite T :=
        (show ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ D n from hDo.mem_nhds h0D).mono hcoord
      have hGd := hev.deriv_eq
      have hTder := Germs.derivative_norm_in_charts (M := .plane) (N := .sphere)
        () .finite hT (mem_univ 0) trivial hTfin
      have hHder := Germs.derivative_norm_comp hS (prepended_iterate_holomorphic f (a.prefixLength n))
        (mapsTo_univ _ _) (mem_univ (0 : ℂ))
      have hTcomp := Germs.derivative_norm_comp hH hQ (mapsTo_univ _ _) (mem_univ (0 : ℂ))
      change derivativeNorm (M := .plane) (N := .sphere) T 0 = _ at hTcomp
      have hS0' : DiskSpec.A c v x ρ 0 = x := hS0
      rw [hH0, hHder, hS0', physical_derivative c v x hcn ρ hρ] at hTcomp
      have hTder' : derivativeNorm (M := .plane) (N := .sphere) T 0 = ‖deriv (G n) 0‖ := by
        change _ = ‖deriv (coordinateMap (M := .plane) (N := .sphere) () .finite T) 0‖ *
          density .sphere (chart (M := .sphere) .finite (T 0)) / 1 at hTder
        rw [hTder, ← hGd, hT0]
        change ‖_‖ * DiskSpec.sphericalDensity 0 / 1 = _
        simp [DiskSpec.sphericalDensity]
      rw [hTder'] at hTcomp
      change derivativeNorm (M := .sphere) (N := .sphere) Q p * s = 1 at hQd
      have hnrm : ‖deriv (G n) 0‖ * s =
          DiskSpec.sphereSphericalDeriv (F n) x * ρ := by
        rw [hTcomp]
        simp only [norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero, div_one]
        change _ * (DiskSpec.sphereSphericalDeriv (F n) x * ρ) * s = _
        rw [mul_right_comm, hQd, one_mul]
      exact (le_of_mul_le_mul_right (hκn.trans_eq hnrm.symm) hs)
  have hlocal : ∀ᶠ n in freeFilter u, DiskSpec.HolomorphicOn (disk 0 R) (G n) :=
    he.mono fun _ h => ⟨Metric.isOpen_ball, fun z hz => h.1.2 z (h.2.1 hz)⟩
  obtain ⟨g, hg, hl⟩ := bounded_holomorphic_ultralimit u.val (U := disk 0 R)
    Metric.isOpen_ball G hC ((hlocal.and he).mono fun _ hh => ⟨hh.1, hh.2.2.2.1⟩)
  have hcvg : CompactConvergenceSpec.HolomorphicConvergence (M := .plane) (N := .plane)
      (freeFilter u) D G (disk 0 R) g :=
    ⟨Metric.isOpen_ball, he.mono fun _ h => h.1,
      fun K _ hK => he.mono fun _ h => hK.trans h.2.1, hl.2⟩
  have hz : (0 : ℂ) ∈ disk 0 R := Metric.mem_ball_self hR
  have hlu := compact_convergence_complex hg.1 hl
  have h0 : ∀ᶠ n in freeFilter u, G n 0 = 0 := he.mono fun _ h => h.2.2.2.1
  have hg0 := tendsto_nhds_unique (hlu.tendsto_at hz)
    (tendsto_const_nhds.congr' (EventuallyEq.symm h0))
  have hd := hlu.deriv (hlocal.mono fun _ h z hx => (h.2 z hx).differentiableWithinAt) hg.1
  have hpos : κ ≤ ‖deriv g 0‖ :=
    ge_of_tendsto (hd.tendsto_at hz).norm (he.mono fun _ h => h.2.2.2.2)
  have hdeg : degree (M := .plane) (N := .plane) g 0 = 1 := by
    apply degree_one_of_chart_derivative (M := .plane) (N := .plane)
      (c := ()) (d := ()) hg hz trivial trivial
    change deriv g 0 ≠ 0
    exact norm_pos_iff.mp (hκ.trans_le hpos)
  obtain ⟨r, _, hr, _, hclosed, hi, _, hGi, _⟩ :=
    regularInverseGermConvergence (M := .plane) (N := .plane) (x := (0 : ℂ)) () ()
      hcvg hz trivial trivial hdeg
  have hsub : disk 0 r ⊆ disk 0 R :=
    fun _ hx => (hclosed (Metric.ball_subset_closedBall hx)).2.1
  refine ⟨r, g, hr, hg0, ⟨⟨Metric.isOpen_ball, fun z hx => hg.2 z (hsub hx)⟩, hi⟩,
    ⟨Metric.isOpen_ball, hcvg.2.1, fun K hK h => hcvg.2.2.1 K hK (h.trans hsub),
      fun K hK h => hcvg.2.2.2 K hK (h.trans hsub)⟩, ?_⟩
  filter_upwards [hlocal, hGi] with n hn hinj
  exact ⟨⟨Metric.isOpen_ball, fun z hx => hn.2 z (hsub hx)⟩, hinj.2.1⟩

theorem prependedLimit : HiPrependedSpec.prependedLimit_type := by
  intro d f u a
  obtain ⟨c, v, ω, _, hc, hfield⟩ := prependedField a
  exact ⟨c, v, ω, hc, hfield, prependedLimitAt a c v hc⟩

end YeChenII

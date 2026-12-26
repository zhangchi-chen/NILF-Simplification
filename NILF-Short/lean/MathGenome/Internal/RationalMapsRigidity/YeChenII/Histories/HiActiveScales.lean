import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.TrAngular
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiActiveScales
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.IndTwo
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiWitnessScale
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.TrWitness
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.TrGlue
import Mathlib.Analysis.Real.Sqrt

import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.IndAll
open Filter Set
open scoped Topology
open D12Complex (SphereCoordinate sphereCoordinate)

namespace YeChenII

open DiskSpec RatdefsSpec DynSpec DegreeDefsSpec CoefficientSpec FieldsSpec MarkSpec
open HiActiveDefsSpec HiTwoDefsSpec TrDefWitnessSpec LimitSpec AngularSpec

open private entry_interpolate from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiIntermediate
open private active_finite active_subset_julia from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiTestChoices

private theorem exists_uniform_positive_lower_bound {X : Type*} {C : Set X}
    (hC : C.Finite) (r : X → ℝ) (hr : ∀ x, 0 < r x) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ C, ε ≤ r x := by
  have he : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ C, ε ≤ r x :=
    (eventually_all_finite hC).2 fun x _ => eventually_nhdsWithin_of_eventually_nhds
      ((eventually_lt_nhds (hr x)).mono fun _ hx => hx.le)
  exact ((show ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε from self_mem_nhdsWithin).and he).exists

-- At a fixed active point, unbounded witness constants give a bad diagonal.
private theorem point_witness {d : ℕ} {f : Rat d} {x p : S} {H : Fin 2 → Set S}
    (hH : IsTwoLevelSystem f x H) (hpJ : p ∈ juliaSet f)
    (good : ∀ (u : FreeUltrafilter) (b : ℕ → ℕ), Tendsto b atTop atTop →
      p ∈ HiTestsSpec.firstEntryGood f x H u b) :
    ∃ B ε : ℝ, 8 ≤ B ∧ 0 < ε ∧ ∀ s : ℝ, 0 < s → s < ε →
      ∃ L I, WeakWitness f x p s B L I := by
  classical
  obtain ⟨hpos, hanti, _, hdecay⟩ := maxLevelRadius_properties f x H hH
  obtain ⟨σ, hσ⟩ := exists_twoLevelSeparation f x H hH
  obtain ⟨_, ⟨c, hc, hstep⟩, _⟩ := ind_two f x H σ hH hσ
  have hc₁ : c ≤ 1 := le_of_mul_le_mul_right
    (by rw [one_mul]; exact (hstep p 0).trans (hanti p (Nat.zero_le 1))) (hpos p 0)
  let r j := HiTwoDefsSpec.maxLevelRadius f H j p
  by_contra bad
  have fail (n : ℕ) : ∃ j ≥ n, ¬ ∃ L I, WeakWitness f x p (r j) (max 8 (n : ℝ)) L I := by
    by_contra hw
    have h8 : (8 : ℝ) ≤ max 8 (n : ℝ) := le_max_left _ _
    refine bad ⟨max 8 (n : ℝ) / c, r n, (le_div_iff₀ hc).2
      ((mul_le_of_le_one_right (by norm_num) hc₁).trans h8), hpos p n, ?_⟩
    intro s hs hr
    obtain ⟨M, hM⟩ := hdecay s hs
    refine entry_interpolate (r := fun j => r (n+j)) (M := M) hc hc₁ (fun j => hpos p (n+j))
      (fun j => hstep p (n+j)) ?_ (hM (n+M) (Nat.le_add_left M n) p hpJ).le hr.le
    exact fun j _ => Classical.byContradiction fun hf => hw ⟨n+j, Nat.le_add_right n j, hf⟩
  choose b hbn hbBad using fail
  let u : FreeUltrafilter := ⟨Ultrafilter.of atTop, Ultrafilter.of_le atTop⟩
  let : NeBot (freeFilter u) := u.val.neBot
  obtain ⟨B, hB⟩ := (good u b (tendsto_atTop_mono hbn tendsto_id)).2
  have hlarge : ∀ᶠ n : ℕ in freeFilter u, B ≤ (n : ℝ) :=
    u.property ((tendsto_atTop.1 tendsto_natCast_atTop_atTop) B)
  obtain ⟨n, ⟨L, I, hI⟩, hn⟩ := (hB.and hlarge).exists
  exact hbBad n ⟨L, I, weakWitnessMono hI (le_max_of_le_right hn)⟩

-- The regular model gives both the source profile and the singularity at the critical value.
private theorem active_profile {d : ℕ} {hd : 2 ≤ d} {f : Rat d} {μ : SphereCoefficient univ}
    {xStar p : S} {kStar : SphereCoordinate} {vStar : ℂ}
    (hμ : NormalizedJuliaField hd f μ) (hmark : coefficientLebesgueValue kStar μ xStar vStar)
    (hunit : ‖vStar‖ = 1)
    (small : ∃ B ε : ℝ, 8 ≤ B ∧ 0 < ε ∧ ∀ s : ℝ, 0 < s → s < ε →
      ∃ L I, WeakWitness f xStar p s B L I) :
    (localDegree f.val p = 2 ∧
      ∀ (u : FreeUltrafilter) (k : SphereCoordinate) (v : UnitPhase) (s : ℕ → ℝ),
        p ∈ (sphereCoordinate k).source → (∀ᶠ n in freeFilter u, 0 < s n) →
        Tendsto s (freeFilter u) (𝓝 0) → ∃ ω : UnitPhase,
          CoefficientTendstoLocallyL1 (freeFilter u) (fun _ => univ)
            (fun n => planeSphereBeltramiPull (A k v p (s n)) μ) univ (fun _ => (ω : ℂ))) ∧
    ∀ (L : FreeUltrafilter) (k : SphereCoordinate) (u : UnitPhase) (t : ℕ → ℝ),
      f.val p ∈ (sphereCoordinate k).source →
      (∀ᶠ n in freeFilter L, 0 < t n) → Tendsto t (freeFilter L) (𝓝 0) →
      AngularSingularity (freeFilter L) (fun _ => univ)
        (fun n => planeSphereBeltramiPull (A k u (f.val p) (t n)) μ) 0 := by
  obtain ⟨B, ε, hB, hε, hw⟩ := small
  obtain ⟨θ, _, hregular⟩ := weakWitnessRegularLimit B hB
  have regular (u : FreeUltrafilter) (k : SphereCoordinate) (v : UnitPhase)
      (s : ℕ → ℝ) (hk : p ∈ (sphereCoordinate k).source)
      (hspos : ∀ᶠ n in freeFilter u, 0 < s n)
      (hs : Tendsto s (freeFilter u) (𝓝 0)) :
      localDegree f.val p = 2 ∧ NormalizedRegularLimit (freeFilter u) k v p s μ θ := by
    apply hregular f μ hμ u xStar p s kStar k v vStar hmark hunit hk hs
    filter_upwards [hspos, hs.eventually_lt_const hε] with n hnpos hnε
    exact hw (s n) hnpos hnε
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · let u : FreeUltrafilter := ⟨Ultrafilter.of atTop, Ultrafilter.of_le atTop⟩
    let k : SphereCoordinate := GermSpec.chosenChart .sphere p
    let v : UnitPhase := ⟨1, norm_one⟩
    have hk : p ∈ (sphereCoordinate k).source := Germs.chart_valid .sphere p
    exact (regular u k v (fun n => 1 / ((n:ℝ)+1)) hk (Eventually.of_forall fun n => by positivity)
      (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left u.property)).1
  · intro u k v s hk hspos hs
    let upper (n : ℕ) := Real.sqrt (s n)
    let l := freeFilter u
    have : l.NeBot := u.val.neBot
    have hupper : Tendsto upper l (𝓝 0) := by
      simpa only [Real.sqrt_zero] using hs.sqrt
    have hinterval : ∀ᶠ n in l, 0 < s n ∧ s n ≤ upper n := by
      filter_upwards [hspos, hs.eventually_lt_const zero_lt_one] with n hn h₁
      exact ⟨hn, Real.le_sqrt_self_iff.2 h₁.le⟩
    have hratio : Tendsto (fun n => s n / upper n) l (𝓝 0) := by
      apply hupper.congr'
      filter_upwards [hspos] with n hn
      have hsqrt := Real.sqrt_pos_of_pos hn
      have hsq : upper n ^ 2 = s n := Real.sq_sqrt hn.le
      exact (div_eq_iff (show upper n ≠ 0 from hsqrt.ne')).2 (by rw [← sq, hsq]) |>.symm
    have hsinterval : ∀ᶠ n in l, s n ≤ s n ∧ s n ≤ upper n :=
      hinterval.mono fun _ hn => ⟨le_rfl, hn.2⟩
    refine trGlue l k v p μ θ s upper hinterval hupper (fun t ht => ?_) s hsinterval hratio
    have htpos : ∀ᶠ n in l, 0 < t n := by
      filter_upwards [hinterval, ht] with n hn htn
      exact hn.1.trans_le htn.1
    have htzero : Tendsto t l (𝓝 0) :=
      hs.squeeze' hupper (ht.mono fun _ hn => hn.1) (ht.mono fun _ hn => hn.2)
    exact (regular u k v t hk htpos htzero).2
  · intro L k u t hchart ht htt
    let s : ℕ → ℝ := fun n => √(t n)
    have hs : ∀ᶠ n in freeFilter L, 0 < s n := ht.mono fun _ hn => Real.sqrt_pos.2 hn
    have hst : Tendsto s (freeFilter L) (𝓝 0) := by
      simpa only [Real.sqrt_zero] using htt.sqrt
    obtain ⟨he, hreg⟩ := regular L (GermSpec.chosenChart .sphere p) u s
      (Germs.chart_valid .sphere p) hs hst
    have hcritical : 1 < localDegree f.val p := by rw [he]; exact Nat.one_lt_two
    apply trAngular_critical_value L.val hμ hcritical hst hreg hchart
    refine ⟨1, 1, zero_lt_one, ht.mono fun n hn => ?_⟩
    simp [s, Real.sq_sqrt hn.le]

theorem hi_active_scales_conditional (hall : IndAllSpec.ind_all_type) :
    HiActiveScalesSpec.hi_active_scales_type := by
  intro d hd f μ xStar kStar vStar H hμ hμne hno hxStar hmark hunit horbit hH
  obtain ⟨B₀, hB₀, hlevels⟩ :=
    hall hd f μ xStar kStar vStar H hμ hμne hno hxStar hmark hunit horbit hH
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hlevels
  obtain ⟨hpos, hanti, _, hdecay⟩ := maxLevelRadius_properties f xStar H hH
  obtain ⟨σ, hσ⟩ := exists_twoLevelSeparation f xStar H hH
  obtain ⟨_, ⟨c, hc, hstep⟩, _⟩ := ind_two f xStar H σ hH hσ
  have hfinite := active_finite hd f xStar
  have hAJ := active_subset_julia hd f xStar hxStar (fun j => (horbit j).1)
  have hc₁ : c ≤ 1 := le_of_mul_le_mul_right
    (by rw [one_mul]; exact (hstep xStar 0).trans (hanti xStar (Nat.zero_le 1))) (hpos xStar 0)
  obtain ⟨ε, hε, hεbound⟩ := exists_uniform_positive_lower_bound hfinite
    (HiTwoDefsSpec.maxLevelRadius f H N) (fun p => hpos p N)
  let B := B₀ / c
  have hB : 8 ≤ B := (le_div_iff₀ hc).2 ((mul_le_of_le_one_right (by norm_num) hc₁).trans hB₀)
  have hw (p : S) (hp : p ∈ activeCriticalSet f xStar) (s : ℝ) (hs : 0 < s)
      (hsε : s < ε) : ∃ (L : ℕ) (I : S → S), WeakWitness f xStar p s B L I := by
    obtain ⟨M, hM⟩ := hdecay s hs
    exact entry_interpolate (r := fun j => HiTwoDefsSpec.maxLevelRadius f H (N+j) p)
      (M := M) hc hc₁ (fun j => hpos p (N+j)) (fun j => hstep p (N+j))
      (fun j _ => hN (N+j) (Nat.le_add_right N j) p hp)
      (hM (N+M) (Nat.le_add_left M N) p (hAJ hp)).le (hsε.le.trans (hεbound p hp))
  exact ⟨⟨B, ε, hB, hε, hw⟩, fun p hp =>
    (active_profile (p := p) hμ hmark hunit ⟨B, ε, hB, hε, hw p hp⟩).1⟩

end YeChenII

theorem _root_.«YeChenII».«hi_active_scales» : _root_.«YeChenII».«HiActiveScalesSpec».«hi_active_scales_type» :=
  @_root_.«YeChenII».«hi_active_scales_conditional» (@_root_.«YeChenII».«ind_all»)

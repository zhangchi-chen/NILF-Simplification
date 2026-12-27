import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LSeparateTimes
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.M153
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MTimeSum
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LReturns
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Ultra
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LIntermediate
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.M153
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MTimeSum
noncomputable section

open Filter Set Metric
open scoped Topology BigOperators
open Specs.YeChenExp.LComponentData
open Specs.YeChenExp.LSeparateTimes
open Specs.YeChenExp.LAut (Aut toPlaneMap)

namespace YeChenExp

private theorem signedTime_le_total {U : FreeUltrafilter} (s t : SignedTime U) :
    s ≤ t ∨ t ≤ s := by
  induction s, t using Filter.Germ.inductionOn₂ with
  | _ f g =>
    exact (eventually_le_total U.1 f g).imp Germ.coe_le.mpr Germ.coe_le.mpr

private theorem signedTime_sub_bounds {U : FreeUltrafilter} (u : ℕ → ℕ)
    (s t : SignedTime U) (hst : s ≤ t) (hne : s ≠ t)
    (hs : -signedOfNat U u ≤ s) (ht : t ≤ signedOfNat U u) :
    0 < t - s ∧ t - s ≤ signedOfNat U (fun n => u n + u n) := by
  induction s, t using Filter.Germ.inductionOn₂ with
  | _ f g =>
    have hle := Germ.coe_le.mp hst
    have hne' : ∀ᶠ n in freeFilter U, f n ≠ g n := by
      apply (Ultrafilter.eventually_not.mpr ?_)
      exact fun h => hne (Germ.coe_eq.mpr h)
    have hpos : ∀ᶠ n in freeFilter U, 0 < g n - f n :=
      (hle.and hne').mono fun n ⟨h, h'⟩ => sub_pos.mpr (lt_of_le_of_ne h h')
    refine ⟨?_, ?_⟩
    · change (0 : SignedTime U) < Germ.ofFun (fun n => g n - f n)
      rw [Germ.coe_pos]
      exact hpos
    · change (Germ.ofFun (fun n => g n - f n) : SignedTime U) ≤
        Germ.ofFun (fun n => ((u n + u n : ℕ) : ℤ))
      apply Germ.coe_le.mpr
      have hs' : ∀ᶠ n in freeFilter U, -(u n : ℤ) ≤ f n := Germ.coe_le.mp hs
      have ht' : ∀ᶠ n in freeFilter U, g n ≤ (u n : ℤ) := Germ.coe_le.mp ht
      filter_upwards [hs', ht'] with n h₁ h₂
      push_cast
      omega

private theorem forwardReturn_of_pos {c : ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ}
    {A : Set ℂ} {t : SignedTime U} (ht : t ∈ signedReturnTimes c U r A) (hpos : 0 < t) :
    PositiveReturnLimit c U r A t (returnAutomorphism c U r A t) := by
  have h := returnAutomorphism_spec.mpr ⟨ht, rfl⟩
  rcases h with h | ⟨hz, _⟩ | h
  · exact h
  · exact (ne_of_gt hpos hz).elim
  · exact (not_lt_of_ge (neg_pos.mp (PositiveReturnLimit.time_pos h)).le hpos).elim

private theorem separation_at_mark
    (intermediate : Specs.YeChenExp.LIntermediate.intermediateIterate_returnLimit_type)
    (hdown : Specs.YeChenExp.MTimeSum.mem_effectiveTimes_of_le_type)
    (hsum : Specs.YeChenExp.MTimeSum.sum_mem_effectiveTimes_type) :
    return_displacements_separated_type := by
  classical
  intro c μ U r d a hdata
  dsimp only
  intro T hT S P Q β _hS hp hchart u hu hueff
  let A := returnComponent c U r d a
  let : (freeFilter U).NeBot := U.1.neBot
  have ha : a ∈ A := mem_connectedComponentIn hdata.2.2.2.2.1
  have hshift (t : T) {z : ℂ} (hz : z ∈ A) :
      Q (toPlaneMap (returnAutomorphism c U r A t) z) =
        Q z + (β t : ℂ) * Complex.I := by
    have h := hchart t (hp.2.2.2.1 hz)
    simpa only [Function.comp_apply, hp.2.2.2.2.2 hz] using h
  let cap (n : ℕ) := u n + u n
  have hcap : cap ∈ Specs.YeChenExp.Scales.effectiveTimes c U r := by
    have h := hsum c μ U r hdata.1 hdata.2.1 2 (fun _ => u) (fun _ => hueff)
    simpa [cap, Fin.sum_univ_two, two_mul] using h
  by_contra! hsep
  have hsmall (δ : ℝ) (hδ : 0 < δ) :
      ∃ h : T, 0 < (h : SignedTime U) ∧ (h : SignedTime U) ≤ signedOfNat U cap ∧
        |β h| < δ := by
    obtain ⟨s, t, hne, hs₁, hs₂, ht₁, ht₂, hgap⟩ := hsep δ hδ
    have hne' : (s : SignedTime U) ≠ (t : SignedTime U) := fun h => hne (Subtype.ext h)
    rcases signedTime_le_total (s : SignedTime U) (t : SignedTime U) with hst | hts
    · obtain ⟨hpos, hle⟩ := signedTime_sub_bounds (U := U) u s t hst hne' hs₁ ht₂
      exact ⟨t - s, hpos, hle, by simpa [map_sub, abs_sub_comm (β t) (β s)] using hgap⟩
    · obtain ⟨hpos, hle⟩ := signedTime_sub_bounds (U := U) u t s hts hne'.symm ht₁ hs₂
      exact ⟨s - t, hpos, hle, by simpa [map_sub] using hgap⟩
  let D (n k : ℕ) := dist (rescaledIterate c r (fun _ => k) n a) a
  choose j hj hmin using fun n : ℕ =>
    Set.exists_min_image (Icc 1 (max 1 (cap n))) (D n)
      (Set.finite_Icc _ _) ⟨1, le_rfl, le_max_left _ _⟩
  have hjpos : PositiveTime U j := Eventually.of_forall fun n => (hj n).1
  have hjcap : ∀ᶠ n in freeFilter U, j n ≤ cap n := by
    filter_upwards [hu] with n hn
    exact (hj n).2.trans (max_le ((show 1 ≤ u n from hn).trans (Nat.le_add_right _ _)) le_rfl)
  have heff := hdown c U r j cap hjcap hcap
  have hja : Tendsto (fun n => rescaledIterate c r j n a) (freeFilter U) (𝓝 a) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨δ, hδ, hnear⟩ := Metric.continuousAt_iff.mp
      (hp.1.2 (Q a) (hp.2.2.2.1 ha)).continuousAt _ (half_pos hε)
    obtain ⟨t, htpos, htcap, htβ⟩ := hsmall δ hδ
    have htmem : (t : SignedTime U) ∈ signedReturnTimes c U r A := by
      change (t : SignedTime U) ∈ Specs.YeChenExp.LReturns.signedReturnTimes c U r
        (Specs.YeChenExp.LReturns.returnComponent c U r d a)
      rw [← hT]
      exact t.property
    let H := returnAutomorphism c U r A t
    obtain ⟨l, hl, hlpos, _, hlim⟩ := forwardReturn_of_pos htmem htpos
    have hlcap : ∀ᶠ n in freeFilter U, l n ≤ cap n := by
      rw [← hl] at htcap
      have h := Germ.coe_le.mp htcap
      exact h.mono fun n hn => Int.ofNat_le.mp hn
    have hqa : dist (Q (toPlaneMap H a)) (Q a) < δ := by
      dsimp only [H]
      rw [hshift t ha, dist_eq_norm, add_sub_cancel_left, norm_mul]
      simpa [Real.norm_eq_abs] using htβ
    have hHa := hnear hqa
    rw [hp.2.2.2.2.2 (YeChenExp.Aut.mapsTo H ha), hp.2.2.2.2.2 ha] at hHa
    filter_upwards [hlpos, hlcap, Metric.tendsto_nhds.mp (hlim.tendsto_at ha) _ (half_pos hε)]
      with n hn hn' hclose
    calc
      dist (rescaledIterate c r j n a) a ≤ D n (l n) :=
        hmin n (l n) ⟨hn, hn'.trans (le_max_right _ _)⟩
      _ ≤ dist (rescaledIterate c r l n a) (toPlaneMap H a) + dist (toPlaneMap H a) a :=
        dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add hclose hHa
      _ = ε := add_halves ε
  obtain ⟨H, hconv⟩ := intermediate hdata heff ha ha (tendsto_const_nhds (x := a)) hja
  have hfix : toPlaneMap (H : Aut A) a = a :=
    tendsto_nhds_unique (hconv.tendsto_at ha) hja
  have hret : PositiveReturnLimit c U r A (signedOfNat U j) (H : Aut A) :=
    positiveReturnLimit_iff.mpr ⟨hjpos, heff, hconv⟩
  obtain ⟨hm, heq⟩ := returnAutomorphism_spec.mp (Or.inl hret)
  have hm' : signedOfNat U j ∈ (T : Set (SignedTime U)) := by rw [hT]; exact hm
  let t : T := ⟨signedOfNat U j, hm'⟩
  have ht : returnAutomorphism c U r A t = (H : Aut A) := heq
  have hzero := hshift t ha
  rw [ht, hfix] at hzero
  have hid : (H : Aut A) = 1 := by
    apply (YeChenExp.Aut.ext_iff _ _).mpr
    intro z hz
    rw [YeChenExp.Aut.one_apply hz, ← ht]
    apply hp.2.2.2.2.2.injOn (YeChenExp.Aut.mapsTo _ hz) hz
    rw [hshift t hz]
    linear_combination -hzero
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hnoid⟩ := hdata
  rw [hid] at hret
  exact hnoid _ hret

theorem return_displacements_separated_conditional :
    Specs.YeChenExp.M153.countability_and_exclusion_of_identity_limits_type →
    Specs.YeChenExp.MTimeSum.mem_effectiveTimes_of_le_type →
    Specs.YeChenExp.MTimeSum.sum_mem_effectiveTimes_type →
    return_displacements_separated_type := by
  intro _ hdown hsum
  exact separation_at_mark intermediateIterate_returnLimit hdown hsum

end YeChenExp

theorem _root_.«YeChenExp».«return_displacements_separated» : _root_.«Specs».«YeChenExp».«LSeparateTimes».«return_displacements_separated_type» :=
  YeChenExp.separation_at_mark YeChenExp.intermediateIterate_returnLimit
    YeChenExp.mem_effectiveTimes_of_le YeChenExp.sum_mem_effectiveTimes

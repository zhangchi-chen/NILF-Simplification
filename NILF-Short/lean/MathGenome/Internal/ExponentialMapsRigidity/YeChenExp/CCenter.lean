import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CCenter
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CNesting
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CSlope
noncomputable section

open Filter Function Set Topology
open scoped unitInterval

namespace YeChenExp

open Specs.YeChenExp.CReturnDef Specs.YeChenExp.CAnnulusDef
  Specs.YeChenExp.CAnnulus Specs.YeChenExp.CNesting
  Specs.YeChenExp.CCenter Specs.YeChenExp.Jordan Specs.YeChenExp.JordanSides
  Specs.YeChenExp.Winding

open private enlarge_annulus_interval eventual_simple_fixedPoint
  from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CSlope
open private AnnulusCoordinateControl from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CAnnulus

private theorem exists_inward_section {α γ sign x : ℝ} (hx : x ∈ Ioo α γ)
    (hsign : sign = 1 ∨ sign = -1) :
    ∃ x' ∈ Ioo α γ, 0 < sign * (x' - x) := by
  obtain ⟨hl, hr⟩ := hx
  rcases hsign with rfl | rfl
  · refine ⟨(x + γ) / 2, ⟨by linarith, by linarith⟩, ?_⟩
    simpa using (show 0 < (x + γ) / 2 - x by linarith)
  · refine ⟨(α + x) / 2, ⟨by linarith, by linarith⟩, ?_⟩
    simpa using (show 0 < x - (α + x) / 2 by linarith)

theorem commonPeriodicCenter_conditional
    (annulus : annulus_type) : commonPeriodicCenter_type := by
  intro ι l f J chart p q a b α γ hData hInt
  obtain ⟨α₀, γ₀, hwide, hsub⟩ := enlarge_annulus_interval hData.2.2.1 hData.2.2.2.2.1 hInt

  obtain ⟨U, V, sign, hsign, hNest, hCover, _, hImage⟩ := annulus hData hwide
  let Φ i := annulusPhi f (chart i) (U i) (V i) (p i) (q i) a b
  let D i := annulusInnerDisk (Φ i)
  have hN0 : ∀ᶠ i in l.toFilter, AnnulusNestingOn (Φ i) id α₀ γ₀ sign :=
    (hNest 1 zero_lt_one).mono fun i hi =>
      hi 0 (by simp)
  have hOrder : ∀ᶠ i in l.toFilter, IsAnnulusInwardSign α₀ γ₀ (D i) sign :=
    hN0.mono fun i hi =>
      (hi.2.2.2 α₀ (left_mem_Icc.mpr hwide.1) γ₀ (right_mem_Icc.mpr hwide.1) hwide.1).1
  have hone (x : ℝ) (hx : x ∈ Ioo α₀ γ₀) :
      ∀ᶠ i in l.toFilter, ∃ c ∈ D i x, (f^[p i]) c = c ∧
        analyticOrderNatAt (fun z => (f^[p i]) z - z) c = 1 ∧
        ∀ z ∈ D i x, (f^[p i]) z = z → z = c := by
    have hCoords : AnnulusCoordinateControl l f chart p q a b α₀ γ₀ Φ := by
      intro s t hs hst ht R hR e he
      filter_upwards [hN0, hCover α₀ γ₀ Subset.rfl x hx 1 zero_lt_one s t hs hst ht R hR e he]
        with i hi hc
      exact ⟨hi.1, fun j => (hc 0 (by simp) j).1⟩
    exact eventual_simple_fixedPoint hData hwide hx hsign Φ hN0 hCoords

  refine ⟨U, V, ?_⟩
  intro x hx S hS
  have hx₀ := hsub hx
  obtain ⟨x', hx'₀, hxx'⟩ := exists_inward_section hx₀ hsign
  have hxc := Ioo_subset_Icc_self hx₀
  have hx'c := Ioo_subset_Icc_self hx'₀
  have hfam : ∀ᶠ i in l.toFilter, ∀ t ∈ S, ∃ c ∈ D i t, (f^[p i]) c = c ∧
      analyticOrderNatAt (fun z => (f^[p i]) z - z) c = 1 ∧
      ∀ z ∈ D i t, (f^[p i]) z = z → z = c := by
    apply S.eventually_all.2
    exact fun t ht => hone t (hsub (hS ht))
  have hgImage := hImage x hxc x' hx'c hxx' 1 zero_lt_one
  filter_upwards [hone x hx₀, hone x' hx'₀, hfam, hgImage, hOrder, hData.2.2.2.2.2.2.2.1]
    with i ⟨c, hc, hfix, hord, huniq⟩ ⟨c', hc', hfix', _, _⟩ hfin himage ho hpq
  have hcc' : c' = c := huniq _ (ho.2 x hxc x' hx'c hxx' (subset_closure hc')) hfix'
  have hcIn : c ∈ D i x' := hcc' ▸ hc'
  have hgBound : returnGCD (p i) (q i) ≤ returnTime (p i) (q i) :=
    Nat.gcd_le_right _ (show 0 < returnTime (p i) (q i) from by
      unfold returnTime Specs.YeChenExp.CReturnDef.returnTime
      omega)
  have hgIn : (f^[returnGCD (p i) (q i)]) c ∈ D i x :=
    himage _ (by simpa using (Nat.cast_le.mpr hgBound : (_ : ℝ) ≤ _)) (dvd_refl _)
      ⟨c, subset_closure hcIn, rfl⟩
  refine ⟨c, hfix, huniq _ hgIn ?_, hord, ?_⟩
  · rw [(Function.Commute.iterate_iterate_self (f := f) (p i) (returnGCD (p i) (q i))) c, hfix]
  · intro t ht
    rcases mem_insert_iff.mp ht with rfl | ht
    · exact ⟨hc, huniq⟩
    obtain ⟨d, hd, hdfix, _, hduniq⟩ := hfin t ht
    have ht₀ := Ioo_subset_Icc_self (hsub (hS ht))
    have hdc : d = c := by
      rcases lt_trichotomy (sign * (t - x)) 0 with h | h | h
      · have h' : 0 < sign * (x - t) := by
          rw [show x - t = -(t - x) by ring, mul_neg]
          exact neg_pos.mpr h
        exact (hduniq _ (ho.2 t ht₀ x hxc h' (subset_closure hc)) hfix).symm
      · have hsign0 : sign ≠ 0 := by rcases hsign with rfl | rfl <;> norm_num
        have htx := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hsign0)
        exact huniq _ (htx ▸ hd) hdfix
      · exact huniq _ (ho.2 x hxc t ht₀ h (subset_closure hd)) hdfix
    simpa only [hdc] using And.intro hd hduniq

end YeChenExp

theorem _root_.«YeChenExp».«commonPeriodicCenter» : _root_.«Specs».«YeChenExp».«CCenter».«commonPeriodicCenter_type» :=
  @_root_.«YeChenExp».«commonPeriodicCenter_conditional» (@_root_.«YeChenExp».«annulus»)

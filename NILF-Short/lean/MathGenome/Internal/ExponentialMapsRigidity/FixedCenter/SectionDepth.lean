import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LBandAvoid
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CDepth
import Batteries.Tactic.OpenPrivate

noncomputable section
open Filter Set Function
open scoped ENNReal Topology Function
namespace YeChenExp.ShortProof

open Specs.YeChenExp.CDepthDef (depth)
open Specs.YeChenExp.CDepth (SectionDepthBounds)
open Specs.YeChenExp.CAnnulusDef (annulusInnerDisk)
open Specs.YeChenExp.CNesting (AnnulusNestingOn)
open private mem_cylinder_of_closed_band
  from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LBandAvoid

private theorem radial_bound {A s e M d : ℝ} {Y : ℂ}
    (hA : 0 < A) (hs : 0 < s) (he : s * e ≤ A) (hY : ‖Y‖ ≤ M)
    (hsmall : 2 * A * e + s * M ^ 2 ≤ 2 * A * d)
    (hlow : A - s * e ≤ ‖(A : ℂ) + (s : ℂ) * Y‖) : -d ≤ Y.re := by
  have hsq := pow_le_pow_left₀ (sub_nonneg.mpr he) hlow 2
  rw [Complex.sq_norm, Complex.normSq_apply] at hsq
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, sub_zero] at hsq
  have hsum : Y.re * Y.re + Y.im * Y.im ≤ M ^ 2 := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm]
    exact pow_le_pow_left₀ (norm_nonneg _) hY 2
  have h0 := mul_le_mul_of_nonneg_left hsum (sq_nonneg s)
  have h1 := mul_le_mul_of_nonneg_left hsmall hs.le
  by_contra! hn
  have hn' := mul_lt_mul_of_pos_left hn (show 0 < 2 * A * s by positivity)
  nlinarith only [hsq, h0, h1, sq_nonneg (s * e), hn']

def SectionEstimate {H : ℝ} (Φ : ℝ → AddCircle H → ℂ) (f : ℂ → ℂ)
    (T : ℕ) (r A s δ : ℝ) : Prop :=
  ∀ X ∈ Icc (-1 : ℝ) 0, ∀ v, ∃ m : ℕ, 0 < m ∧ m ≤ T ∧
    ∃ Y : ℂ, ‖Y‖ ≤ 6 ∧ Y.re ≤ X + δ ∧
      ‖(f^[m]) (Φ X v)‖ / r = ‖(A : ℂ) + (s : ℂ) * Y‖

theorem depth_from_sections {ι : Type} {l : Filter ι}
    {H r s : ι → ℝ} {Φ : ∀ i, ℝ → AddCircle (H i) → ℂ} {D : ι → Set ℂ}
    {φ : ι → ℂ → ℂ} {f : ℂ → ℂ} {T : ι → ℕ} {A : ℝ} (hA : 1 ≤ A)
    (hs : Tendsto s l (𝓝 0))
    (hbase : ∀ᶠ i in l, 0 < H i ∧ 0 < s i ∧
      AnnulusNestingOn (Φ i) id (-3) 3 1 ∧ D i = annulusInnerDisk (Φ i) (-1))
    (hsec : ∀ δ > (0 : ℝ), ∀ᶠ i in l, SectionEstimate (Φ i) f (T i) (r i) A (s i) δ)
    (hdep : ∀ X > (-1 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ i in l,
      SectionDepthBounds (Φ i) (φ i) (-1) X 1 ε)
    (P : ι → ℂ → ℕ → Prop)
    (hP : ∀ᶠ i in l, ∀ x k, P i x k → (f^[k]) x ∈ D i ∧
      ∀ m ≤ k + T i, A - s i ^ 2 ≤ ‖(f^[m]) x‖ / r i) :
    ∀ η > (0 : ℝ), ∀ᶠ i in l, ∀ x k, P i x k →
      ENNReal.ofReal (1 - η) ≤ depth (D i) (φ i) (H i) ((f^[k]) x) := by
  intro η hη
  by_cases hη1 : η ≤ 1
  · have hcut : -1 < -η / 2 := by linarith
    filter_upwards [hbase, hP, hsec (η / 8) (by positivity),
      hdep (-η / 2) hcut (η / 2) (by positivity),
      hs.eventually (Iio_mem_nhds (show 0 < η / 80 by positivity))]
      with i hi hp ht hd hsi x k hx
    obtain ⟨hH, hs0, hn, heq⟩ := hi
    obtain ⟨hz, hb⟩ := hp x k hx
    change s i < η / 80 at hsi
    rw [heq] at hz ⊢
    have hmem : (f^[k]) x ∈ annulusInnerDisk (Φ i) (-η / 2) := by
      by_contra hout
      obtain ⟨X, hX, v, hv⟩ := mem_cylinder_of_closed_band hH hn
        (l := -1) (h := -η / 2) (by constructor <;> norm_num)
        (by constructor <;> linarith) hcut.le ⟨subset_closure hz, hout⟩
      obtain ⟨m, _, hm, Y, hy, hre, he⟩ :=
        ht X ⟨hX.1, hX.2.trans (by linarith)⟩ v
      have hlow := hb (k + m) (Nat.add_le_add_left hm _)
      rw [Nat.add_comm k m, Function.iterate_add_apply, hv, he, sq] at hlow
      have hA0 : 0 < A := zero_lt_one.trans_le hA
      have hss : s i * s i ≤ A := by
        have h1 : s i ≤ 1 := by linarith
        exact (mul_le_of_le_one_right hs0.le h1).trans (h1.trans hA)
      have hsmall : 2 * A * s i + s i * (6 : ℝ)^2 ≤ 2 * A * (η / 4) := by
        nlinarith only [mul_le_mul_of_nonneg_right hA hs0.le,
          mul_lt_mul_of_pos_left hsi hA0, mul_pos hA0 hs0]
      have hr := radial_bound hA0 hs0 hss hy hsmall hlow
      linarith only [hr, hre, hX.2, hη]
    have h := hd.2.1 _ hmem
    change ENNReal.ofReal ((1 : ℝ) * (-η / 2 - -1) - η / 2) ≤
      depth (annulusInnerDisk (Φ i) (-1)) (φ i) (H i) ((f^[k]) x) at h
    rwa [show (1 : ℝ) * (-η / 2 - -1) - η / 2 = 1 - η by ring] at h
  · exact Eventually.of_forall fun i x k _ => by
      rw [ENNReal.ofReal_of_nonpos (show 1 - η ≤ 0 by linarith)]
      exact bot_le

end YeChenExp.ShortProof
end

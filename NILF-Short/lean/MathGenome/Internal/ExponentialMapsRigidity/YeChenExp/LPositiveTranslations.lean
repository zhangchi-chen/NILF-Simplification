import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LPositiveTranslations
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LTimeGroup
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LReturns
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LRotationDensity
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LSeparateTimes
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LTimeGroup
noncomputable section

open Filter Set

namespace YeChenExp

private theorem signedOfNat_weighted_sum (U : FreeUltrafilter) (p q : ℕ → ℕ) (m n : ℕ) :
    signedOfNat U (fun k => m * p k + n * q k) =
      m • signedOfNat U p + n • signedOfNat U q := by
  change Germ.ofFun (fun k => ((m * p k + n * q k : ℕ) : ℤ)) = _
  rw [show m • signedOfNat U p = Germ.ofFun (fun k => m • (p k : ℤ)) from
    (Germ.coe_smul m _).symm,
    show n • signedOfNat U q = Germ.ofFun (fun k => n • (q k : ℤ)) from
    (Germ.coe_smul n _).symm, ← Germ.coe_add]
  exact congrArg Germ.ofFun (funext fun k => by
    simp [Pi.add_apply])

open private forwardReturn_of_pos from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LSeparateTimes

private theorem positive_translations_of_group :
    Specs.YeChenExp.LPositiveTranslations.positive_translations_type := by
  intro c μ U r d a _hdata A T hT S P Q β _hS _hchart _hβ _hnondiscrete
    htranslation basis p q hp _hq hpRep hqRep hpos hneg hirr δ
  obtain ⟨H₀, hH₀⟩ := hp
  have hp₀ := (positiveReturnLimit_iff.mp (hpRep.symm ▸ hH₀)).1
  have hdense : Dense {x : ℝ | ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ x = δ m n} :=
    positiveDifferencesDense _ _ hpos (neg_pos.mpr hneg) hirr
  refine ⟨?_, hdense, ?_⟩
  · intro m n hm _hn s
    let t : T := m • basis 0 + n • basis 1
    have hRep : signedOfNat U s = (t : SignedTime U) := by
      calc
        _ = m • signedOfNat U p + n • signedOfNat U q :=
          signedOfNat_weighted_sum U p q m n
        _ = (t : SignedTime U) :=
          congrArg₂ (fun x y : SignedTime U => m • x + n • y) hpRep hqRep
    have hs : PositiveTime U s :=
      hp₀.mono fun k hk => Nat.add_pos_left (Nat.mul_pos hm hk) _
    have hmT : (t : SignedTime U) ∈ (T : Set (SignedTime U)) := t.property
    rw [hT, ← hRep] at hmT
    have hlimit := positiveReturnLimit_iff.mp (forwardReturn_of_pos hmT (signedOfNat_pos_iff.mpr hs))
    have hδ : β t = δ m n := by
      simp [t, δ, nsmul_eq_mul]
    refine ⟨returnAutomorphism c U r A (signedOfNat U s), hlimit.1, hlimit.2.1, hlimit.2.2, ?_⟩
    rw [hRep]
    simpa only [hδ] using htranslation t
  · intro ε hε
    obtain ⟨x, ⟨m, n, hm, hn, rfl⟩, hx⟩ :=
      hdense.exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr hε)
    exact ⟨m, n, hm, hn, hx.1, hx.2⟩

theorem positive_translations_conditional :
    Specs.YeChenExp.LTimeGroup.positiveReturnLimit_add_type →
    Specs.YeChenExp.LPositiveTranslations.positive_translations_type :=
  fun _ => positive_translations_of_group

end YeChenExp

theorem _root_.«YeChenExp».«positive_translations» : _root_.«Specs».«YeChenExp».«LPositiveTranslations».«positive_translations_type» :=
  YeChenExp.positive_translations_of_group

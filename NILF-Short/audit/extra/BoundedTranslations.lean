import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.LatNearest

open Filter Set
open scoped Topology

namespace YeChenII

open DiskSpec RtIsometriesProof RtTwoSpec RtIsometriesSpec
open LimitSpec (FreeUltrafilter freeFilter)
open private step_eq pointwise movingPoint prefixComp restrictNearest
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtIsometries

/-- A bounded proper return and its complement converge to opposite
    translations. In shortest-displacement units their common length
    is at least one. -/
theorem bounded_prefix_translations
    (A : NearestReturnData) (u : Option FreeUltrafilter) (s : ℝ)
    (H : NearestReturnHypotheses A (fixedReturnFilter u) s)
    (v : FreeUltrafilter) (hv : freeFilter v ≤ fixedReturnFilter u)
    (a : ℕ → ℕ) (z : ℕ → ℂ)
    (ha : ∀ᶠ n in freeFilter v, 0 < a n ∧ a n < A.h n)
    (hb : ∃ C : ℝ, ∀ᶠ n in freeFilter v,
      z n ∈ A.prefixDomain n (a n) ∧ ‖z n‖ ≤ C ∧ ‖A.prefix n (a n) (z n)‖ ≤ C) :
    ∃ β : ℂ, 1 ≤ ‖β‖ ∧
      LimitSpec.TendstoLocallyUniformlyOn (freeFilter v) dist
        (fun n => A.prefixDomain n (a n)) (fun n => A.prefix n (a n)) univ (fun w => w + β) ∧
      LimitSpec.TendstoLocallyUniformlyOn (freeFilter v) dist
        (fun n => A.prefixDomain n (A.h n - a n)) (fun n => A.prefix n (A.h n - a n))
        univ (fun w => w - β) := by
  let : NeBot (freeFilter v) := v.val.neBot
  obtain ⟨α, β, _, hP, hQ⟩ := rtPrefixIsometries A u s H v hv a z ha hb
  have hK : LimitSpec.TendstoLocallyUniformlyOn (freeFilter v) dist
      (fun n => A.prefixDomain n (A.k n)) (fun n => A.prefix n (A.k n))
      univ (fun w => w + 1) := (latNearest A (some v) s (restrictNearest A H hv)).2.2.2
  have hα : α = 1 := by
    have h₁ := movingPoint hP (pointwise hK 0) (by fun_prop)
    have h₂ := movingPoint hK (pointwise hP 0) (by fun_prop)
    have he : (fun n => A.prefix n (a n) (A.prefix n (A.k n) 0)) =ᶠ[freeFilter v]
        (fun n => A.prefix n (A.k n) (A.prefix n (a n) 0)) := by
      filter_upwards [hP.1 {0} isCompact_singleton (subset_univ _),
        hK.1 {0} isCompact_singleton (subset_univ _)] with n hp hk
      rw [prefixComp A n _ _ _ (hk (mem_singleton 0)), prefixComp A n _ _ _ (hp (mem_singleton 0)),
        Nat.add_comm]
    have := tendsto_nhds_unique (h₁.congr' he) h₂
    simpa [add_comm β] using this
  subst α
  refine ⟨β, ?_, by simpa using hP, by simpa using hQ⟩
  have hβ : Tendsto (fun n => A.prefix n (a n) 0) (freeFilter v) (𝓝 β) := by
    simpa using pointwise hP 0
  apply ge_of_tendsto hβ.norm
  filter_upwards [ha, hv H.minimizing_time, hP.1 {0} isCompact_singleton (subset_univ _)]
    with n hna hk hp
  have hf := (hp (mem_singleton 0)).2
  rw [returnChart, mul_zero, add_zero] at hf
  unfold NearestReturnData.prefix normalizedReturn
  rw [returnChart, mul_zero, add_zero, ← step_eq hf, norm_div, le_div_iff₀ hk.2.2.1, one_mul]
  exact hk.2.2.2 _ hna.1 hna.2

end YeChenII

#print axioms YeChenII.bounded_prefix_translations

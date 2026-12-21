module

public import DegreeInvariants.PowerTrace

/-!
# Independence of radicals of distinct rational classes

This is the positive common-denominator case of the classical
independence theorem. The field trace divided by the extension
degree extracts one coefficient after division by its radical.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.FiberPowers
open Module Finset

variable {I : Type} [Fintype I]

theorem power_independent {v : ℕ} (hv : 0 < v) (x : I → ℝ)
    (hx : ∀ i, 0 < x i) (hp : ∀ i, RationalValue (x i ^ v))
    (sep : ∀ i j, i ≠ j → ¬ RationalValue (x i / x j)) :
    LinearIndependent ℚ x := by
  let L := IntermediateField.adjoin ℚ (Set.range x)
  let _ : FiniteDimensional ℚ L := IntermediateField.finiteDimensional_adjoin (by
    rintro _ ⟨i,rfl⟩
    exact integral_of_power hv (hp i))
  let z (i : I) : L := ⟨x i,IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self i)⟩
  rw [Fintype.linearIndependent_iff]
  intro a h i
  have hs : ∑ j, a j • z j = 0 := by
    apply L.val.injective
    rw [map_sum,map_zero]
    refine Eq.trans ?_ h
    exact Finset.sum_congr rfl fun _ _ ↦ rfl
  have ht : ∑ j, a j • (Algebra.trace ℚ L (z j / z i)) = 0 := by
    have e := congrArg (Algebra.trace ℚ L) (show (∑ j, a j • z j) / z i = 0 by rw [hs,zero_div])
    rw [div_eq_mul_inv,Finset.sum_mul,map_sum,map_zero] at e
    simpa only [smul_mul_assoc,map_smul,div_eq_mul_inv] using e
  rw [sum_eq_single_of_mem i (mem_univ i)] at ht
  · have hi : z i ≠ 0 := fun e ↦ (hx i).ne' (congrArg L.val e)
    rw [div_self hi,← (map_one (algebraMap ℚ L)),Algebra.trace_algebraMap,nsmul_eq_mul,
      mul_one,smul_eq_mul] at ht
    exact (mul_eq_zero.mp ht).resolve_right (by exact_mod_cast
      (Module.finrank_pos (R := ℚ) (M := ↥L)).ne')
  intro j _ hji
  have hr : RationalValue ((x j / x i)^v) := by
    obtain ⟨b,hb⟩ := hp j
    obtain ⟨c,hc⟩ := hp i
    exact ⟨b/c,by rw [div_pow,hb,hc,Rat.cast_div]⟩
  have hz := trace_zero L (z j / z i) hv (div_pos (hx j) (hx i)) hr (sep j i hji)
  rw [hz,smul_zero]

end DegreeInvariants.FiberPowers

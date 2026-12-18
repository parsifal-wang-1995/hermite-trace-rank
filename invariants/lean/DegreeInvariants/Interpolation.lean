module

public import DegreeInvariants.Multiplication
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.LinearAlgebra.Lagrange

@[expose] public section

/-!
# Exact multiplication rank of a finite product of separable fields

The primitive element theorem supplies a power basis. Interpolation at
2d-1 distinct points multiplies two polynomials of degree below d. We
assemble the algorithms for the upper bound and use the independent
lower-bound proof in Multiplication for equality.
-/

noncomputable section
open Module Polynomial

namespace DegreeInvariants
section
variable {K E : Type*} [Field K] [Field E] [Algebra K E]

private def representative (b : PowerBasis K E) : E →ₗ[K] K[X] :=
  b.basis.constr K fun j => X ^ j.val

private theorem repr_sum (b : PowerBasis K E) (x : E) :
    representative b x = ∑ i, b.basis.repr x i • (X : K[X]) ^ i.val := by
  calc
    _ = representative b (∑ i, b.basis.repr x i • b.basis i) := by rw [b.basis.sum_repr]
    _ = _ := by simp only [map_sum, map_smul, representative, Basis.constr_basis]

private theorem repr_eval (b : PowerBasis K E) (x : E) :
    aeval b.gen (representative b x) = x := by
  rw [repr_sum, map_sum]
  simpa only [map_smul, map_pow, aeval_X, PowerBasis.coe_basis] using b.basis.sum_repr x

private theorem repr_deg (b : PowerBasis K E) (x : E) :
    (representative b x).natDegree < b.dim := by
  by_cases h : representative b x = 0
  · rw [h,natDegree_zero]; exact b.dim_pos
  rw [natDegree_lt_iff_degree_lt h, degree_lt_iff_coeff_zero, repr_sum]
  intro n hn
  rw [finsetSum_coeff]
  refine Finset.sum_eq_zero (fun i _ => ?_)
  have ne : n ≠ i.val := ne_of_gt (i.isLt.trans_le hn)
  simp [coeff_X_pow, ne]

/-- One primitive element and 2d-1 evaluations suffice for a field factor. -/
theorem field_algorithm (K E : Type*) [Field K] [Field E] [Algebra K E] [Infinite K]
    [FiniteDimensional K E] [Algebra.IsSeparable K E] :
    ∃ (l : Fin (2 * finrank K E - 1) → Dual K E) (v : Fin (2 * finrank K E - 1) → E),
    ∀ x y : E, x * y = ∑ j, (l j x * l j y) • v j := by
  let b := Field.powerBasisOfFiniteOfSeparable K E
  rw [b.finrank]
  let J := Fin (2 * b.dim - 1)
  let nodes : J → K := fun j => Infinite.natEmbedding K j.val
  have hn : Function.Injective nodes := (Infinite.natEmbedding K).injective.comp Fin.val_injective
  let l (j : J) := (leval (nodes j)).comp (representative b)
  let v (j : J) := aeval b.gen (Lagrange.basis Finset.univ nodes j)
  refine ⟨l,v,?_⟩
  intro x y
  let p := representative b x * representative b y
  have hdeg : p.degree < (Finset.univ : Finset J).card := by
    refine lt_of_le_of_lt degree_le_natDegree ?_
    have hle : p.natDegree ≤ _ := natDegree_mul_le (p := representative b x)
      (q := representative b y)
    have hx := repr_deg b x
    have hy := repr_deg b y
    rw [Finset.card_univ, Fintype.card_fin]
    have hn' : p.natDegree < 2 * b.dim - 1 := by omega
    exact_mod_cast hn'
  calc
    x * y = aeval b.gen p := by simp only [p, map_mul, repr_eval]
    _ = aeval b.gen (Lagrange.interpolate Finset.univ nodes fun j => p.eval (nodes j)) :=
        congrArg (aeval b.gen) (Lagrange.eq_interpolate hn.injOn hdeg)
    _ = _ := by
      rw [Lagrange.interpolate_apply, map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_mul, aeval_C, Algebra.smul_def]
      simp only [p, eval_mul, v, l, LinearMap.comp_apply, leval_apply]
end

/-- The classical equality R + number of factors = 2N, proved for exact
bilinear rank by giving the algorithm and bounding all competitors. -/
theorem multiplication_exact (K : Type*) [Field K] [Infinite K]
    {I : Type} [Fintype I] (F : I → Type*) [∀ i, Field (F i)] [∀ i, Algebra K (F i)]
    [∀ i, FiniteDimensional K (F i)] [∀ i, Algebra.IsSeparable K (F i)] :
    ExactRank K (∀ i, F i) (2 * finrank K (∀ i, F i) - Fintype.card I) := by
  classical
  constructor
  · choose l v h using fun i => field_algorithm K (F i)
    let J i := Fin (2 * finrank K (F i) - 1)
    let f (ji : Sigma J) := (l ji.1 ji.2).comp (LinearMap.proj (φ := F) ji.1)
    let z (ji : Sigma J) : ∀ i, F i := Pi.single ji.1 (v ji.1 ji.2)
    refine ⟨Sigma J, inferInstance, f, f, z, ?_, ?_⟩
    · have ht : Fintype.card (Sigma J) + Fintype.card I = 2 * finrank K (∀ i, F i) := by
        rw [Fintype.card_sigma, Module.finrank_pi_fintype, Finset.mul_sum]
        calc
          _ = ∑ i, (Fintype.card (J i) + 1) := by simp [Finset.sum_add_distrib]
          _ = _ := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have hp : 0 < finrank K (F i) := Module.finrank_pos
            dsimp only [J]
            rw [Fintype.card_fin]
            omega
      omega
    · intro x y
      funext i
      rw [Fintype.sum_sigma, Finset.sum_apply, Fintype.sum_eq_single i]
      · rw [Finset.sum_apply]
        simp only [Pi.mul_apply, Pi.smul_apply, f, LinearMap.comp_apply, LinearMap.proj_apply,
          z, Pi.single_eq_same]
        exact h i (x i) (y i)
      · intro j hne
        rw [Finset.sum_apply]
        exact Finset.sum_eq_zero fun k _ => by
          rw [Pi.smul_apply]
          simp only [z, Pi.single_eq_of_ne hne.symm, smul_zero]
  · intro r ha
    have := multiplication_lower ha
    omega

end DegreeInvariants

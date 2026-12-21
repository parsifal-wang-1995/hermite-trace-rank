module

public import DegreeInvariants.WeightedInertia
public import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Hermite's signature from the two exact ranks of a cubic tensor

The algebra is allowed to be nonreduced or zero. Rank means the minimum
number of arbitrary products of three linear forms. The complex tensor
is the scalar extension of the real tensor.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Cubic
open Module RealBlocks
open scoped TensorProduct

variable (K A : Type) [Field K] [CommRing A]

theorem unique [Algebra K A] {r s : ℕ} (hr : Exact K A r) (hs : Exact K A s) : r = s :=
  le_antisymm (hr.2 _ hs.1) (hs.2 _ hr.1)

attribute [local instance] IsArtinianRing.fieldOfSubtypeIsMaximal in
theorem alg_closed [Algebra K A] [FiniteDimensional K A] [IsAlgClosed K] [CharZero K] :
    Exact K A (Nat.card (A →ₐ[K] K)) := by
  have : IsReduced (Red A) := red_reduced _
  have : FiniteDimensional K (Red A) :=
    Module.Finite.of_surjective (quotient K A).toLinearMap (reduction K A).onto
  have : IsArtinianRing (Red A) := .of_finite K _
  let J := MaximalSpectrum (Red A)
  let E := fun i : J ↦ Red A ⧸ i.asIdeal
  let : Fintype J := Fintype.ofFinite _
  have split (i : J) : E i ≃ₐ[K] K :=
    (AlgEquiv.ofBijective (Algebra.ofId K (E i))
      (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K) (K := E i))).symm
  let e : Red A ≃ₐ[K] (J → K) := ((IsArtinianRing.equivPi _).restrictScalars K).trans
    (AlgEquiv.piCongrRight split)
  rw [reduction_iff,← Nat.card_congr (characters K A K),
    Nat.card_congr (e.arrowCongr (AlgEquiv.refl : K ≃ₐ[K] K)),
    Characters.count (F := fun _ : J ↦ K)]
  exact (split_exact_rank (F := fun _ : J ↦ K) (finrank_pi K)).transport e.symm

variable [Algebra ℝ A] [FiniteDimensional ℝ A]

theorem extension (x y z : A) :
    tensor ℂ (ℂ ⊗[ℝ] A) (1 ⊗ₜ[ℝ] x) (1 ⊗ₜ[ℝ] y) (1 ⊗ₜ[ℝ] z) =
      (tensor ℝ A x y z : ℂ) := by
  have e : Algebra.lmul ℂ (ℂ ⊗[ℝ] A) (1 ⊗ₜ[ℝ] (x*y*z)) =
      (Algebra.lmul ℝ A (x*y*z)).baseChange ℂ := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro c a
    rw [LinearMap.baseChange_tmul]
    change (1 ⊗ₜ[ℝ] (x*y*z)) * (c ⊗ₜ[ℝ] a) = c ⊗ₜ[ℝ] ((x*y*z)*a)
    rw [Algebra.TensorProduct.tmul_mul_tmul,one_mul]
  rw [tensor,Algebra.TensorProduct.tmul_mul_tmul,Algebra.TensorProduct.tmul_mul_tmul,
    one_mul,one_mul,Algebra.trace_apply,e,LinearMap.trace_baseChange]
  rfl

theorem complex_identity : Exact ℂ (ℂ ⊗[ℝ] A) (Nat.card (A →ₐ[ℝ] ℂ)) := by
  rw [Nat.card_congr (AlgHom.liftEquiv ℝ ℂ A ℂ)]
  exact alg_closed _ _

theorem ranks :
    Exact ℝ A (sigPos (hermite A) + 2 * sigNeg (hermite A)) ∧
    Exact ℂ (ℂ ⊗[ℝ] A) (sigPos (hermite A) + sigNeg (hermite A)) := by
  obtain ⟨_,hr,hc⟩ := real_identity A
  exact ⟨hr,hc ▸ complex_identity A⟩

theorem recover {r d : ℕ} (hr : Exact ℝ A r) (hd : Exact ℂ (ℂ ⊗[ℝ] A) d) :
    signature A = 3 * (d:ℤ) - 2*r ∧
    Nat.card (A →ₐ[ℝ] ℝ) + 2*r = 3*d ∧
    Nat.card (A →ₐ[ℝ] ℂ) = d ∧
    sigPos (hermite A) + r = 2*d ∧
    sigNeg (hermite A) + d = r := by
  obtain ⟨hs,h₁,h₂⟩ := real_identity A
  have e₁ := unique _ _ hr h₁
  have e₂ := unique _ _ hd (complex_identity A)
  unfold signature at *
  omega

end DegreeInvariants.Cubic

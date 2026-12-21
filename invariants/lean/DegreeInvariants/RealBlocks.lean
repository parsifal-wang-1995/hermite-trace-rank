module

public import DegreeInvariants.Interpolation
public import DegreeInvariants.Factors
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Ordinary bilinear multiplication rank on real and complex factors

For a copies of ℝ and b copies of ℂ over ℝ, the dimension is a + 2b
and the exact rank is a + 3b. This is an application of the previously
proved product theorem, including its lower bound against all algorithms.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.RealBlocks
open Module

abbrev Blocks (J L : Type) := (J → ℝ) × (L → ℂ)

variable (J L : Type)

def Factor : J ⊕ L → Type
  | .inl _ => ℝ
  | .inr _ => ℂ

instance (i : J ⊕ L) : Field (Factor J L i) := by
  cases i
  · exact inferInstanceAs (Field ℝ)
  · exact inferInstanceAs (Field ℂ)

instance (i : J ⊕ L) : Algebra ℝ (Factor J L i) := by
  cases i
  · exact inferInstanceAs (Algebra ℝ ℝ)
  · exact inferInstanceAs (Algebra ℝ ℂ)

instance (i : J ⊕ L) : FiniteDimensional ℝ (Factor J L i) := by
  cases i
  · exact inferInstanceAs (FiniteDimensional ℝ ℝ)
  · exact inferInstanceAs (FiniteDimensional ℝ ℂ)

instance (i : J ⊕ L) : Algebra.IsSeparable ℝ (Factor J L i) := by
  cases i
  · exact inferInstanceAs (Algebra.IsSeparable ℝ ℝ)
  · exact inferInstanceAs (Algebra.IsSeparable ℝ ℂ)

def group : (∀ i : J ⊕ L, Factor J L i) ≃ₐ[ℝ] Blocks J L where
  toFun v := (fun j ↦ v (.inl j),fun l ↦ v (.inr l))
  invFun u := fun i ↦ match i with
    | .inl j => u.1 j
    | .inr l => u.2 l
  left_inv v := by funext i; cases i <;> rfl
  right_inv u := rfl
  map_add' x y := rfl
  map_mul' x y := rfl
  map_smul' x y := rfl

variable [Fintype J] [Fintype L]

theorem dimension :
    finrank ℝ (Blocks J L) = Fintype.card J + 2 * Fintype.card L := by
  rw [finrank_prod,finrank_pi,finrank_pi_fintype]
  simp [Complex.finrank_real_complex,mul_comm]

theorem rank : ExactRank ℝ (Blocks J L) (Fintype.card J + 3 * Fintype.card L) := by
  have h := (multiplication_exact ℝ (Factor J L)).transport (group J L)
  rw [(group J L).toLinearEquiv.finrank_eq,dimension,Fintype.card_sum] at h
  convert h using 1
  omega

end DegreeInvariants.RealBlocks

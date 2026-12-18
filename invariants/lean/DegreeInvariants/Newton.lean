module

public import DegreeInvariants.Residues
public import DegreeInvariants.Wire
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Eval.Degree

/-!
# The normalized Newton evaluation matrix

We exhibit integral matrices T,P,U,Q with
  T V = diag(π^h) U,   P T = 1,   U Q = 1.
Only T is used on the function input of the tensor. U records the actual
column vectors, not an allowed operation on the copied sheet labels.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Three
open Polynomial
variable {O : Type} [CommRing O] [IsDomain O] {n : ℕ}

/-- Power basis down the rows, individual sheets along the columns. -/
def vandermonde (θ : Fin n → O) : Matrix (Fin n) (Fin n) O :=
  Matrix.of fun i j => θ j ^ i.val

private def nodes (θ : Fin n → O) (i : ℕ) : O := if h : i < n then θ ⟨i,h⟩ else 0

private def basisPoly (θ : Fin n → O) (j : Fin n) : O[X] :=
  ∏ i ∈ Finset.range j.val, (X - C (nodes θ i))

private theorem degree_basis (θ : Fin n → O) (j : Fin n) :
    (basisPoly θ j).natDegree = j.val := by
  rw [basisPoly,natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
  simp

private def changeRows (θ : Fin n → O) : Matrix (Fin n) (Fin n) O :=
  Matrix.of fun j i => (basisPoly θ j).coeff i.val

private theorem invertible_rows (θ : Fin n → O) : IsUnit (changeRows θ).det := by
  have low : (changeRows θ).IsLowerTriangular := by
    intro i j h
    have lt : i.val < j.val := h
    exact coeff_eq_zero_of_natDegree_lt ((degree_basis θ i).trans_lt lt)
  rw [Matrix.det_of_isLowerTriangular _ low,IsUnit.prod_univ_iff]
  intro i
  have monic : (basisPoly θ i).Monic := monic_prod_X_sub_C _ _
  change IsUnit ((basisPoly θ i).coeff i.val)
  rw [← degree_basis θ i,monic.coeff_natDegree]
  exact isUnit_one

private theorem newton_entry (θ : Fin n → O) (j k : Fin n) :
    (changeRows θ * vandermonde θ) j k =
      ∏ i ∈ Finset.range j.val, (θ k - nodes θ i) := by
  rw [Matrix.mul_apply]
  calc
    _ = eval (θ k) (basisPoly θ j) := by
      rw [eval_eq_sum_range' ((degree_basis θ j).trans_lt j.isLt),
        ← Fin.sum_univ_eq_sum_range]
      rfl
    _ = _ := by simp [basisPoly,eval_prod]

/-- Contact data in a residue labeling. -/
def ResidueLabels (π : O) (θ : Fin n → O) (δ : ℕ → ℕ) : Prop :=
  ∀ i k : Fin n, i < k → ∃ u : O, IsUnit u ∧
    θ k - θ i = π ^ depth n δ i.val k.val * u

variable {θ : Fin n → O} {π : O} {δ : ℕ → ℕ}

private theorem entry_factor (labels : ResidueLabels π θ δ) (j k : Fin n) :
    ∃ u : O, (changeRows θ * vandermonde θ) j k = π ^ newtonOrder n δ j.val * u ∧
      (k < j → u = 0) ∧ (j = k → IsUnit u) := by
  classical
  rw [newton_entry]
  by_cases lt : k < j
  · refine ⟨0,?_,fun _ => rfl,fun he => (lt.ne he.symm).elim⟩
    rw [mul_zero]
    exact Finset.prod_eq_zero (Finset.mem_range.mpr (show k.val < j.val from lt))
      (by simp [nodes,k.isLt])
  have h (i : ℕ) (hi : i ∈ Finset.range j.val) :
      ∃ u : O, IsUnit u ∧ θ k - nodes θ i = π ^ depth n δ i k.val * u := by
    have hj := Finset.mem_range.mp hi
    have hn : i < n := hj.trans j.isLt
    simp [nodes,hn]
    exact labels ⟨i,hn⟩ k (lt_of_lt_of_le (show (⟨i,hn⟩ : Fin n) < j from hj) (le_of_not_gt lt))
  choose! a unit eq using h
  let extra := ∑ m ∈ Finset.range n,
    if k.val % (m+1) < j.val % (m+1) then δ m else 0
  refine ⟨π ^ extra * ∏ i ∈ Finset.range j.val, a i,?_,fun h => (lt h).elim,?_⟩
  · rw [← mul_assoc,← pow_add,show newtonOrder n δ j.val + extra =
        ∑ i ∈ Finset.range j.val, depth n δ i k.val from (earlier ..).symm,
        ← Finset.prod_pow_eq_pow_sum,← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl eq
  · intro he
    have hz : extra = 0 := by simp [extra,he]
    rw [hz,pow_zero,one_mul]
    exact IsUnit.prod_iff.mpr unit

/-- The integral row presentation, with both required inverses. -/
theorem newton_rows (labels : ResidueLabels π θ δ) :
    ∃ U Q T P : Matrix (Fin n) (Fin n) O, U * Q = 1 ∧
      scale (fun i => π ^ newtonOrder n δ i.val) U = T * vandermonde θ ∧
      vandermonde θ = P * scale (fun i => π ^ newtonOrder n δ i.val) U := by
  classical
  choose u eq lt diag using entry_factor labels
  let U := Matrix.of u
  have upper : U.IsUpperTriangular := fun i j h => lt i j h
  have det : IsUnit U.det := by
    rw [Matrix.det_of_isUpperTriangular upper]
    exact IsUnit.prod_univ_iff.mpr (fun i => diag i i rfl)
  have row : scale (fun i => π ^ newtonOrder n δ i.val) U = changeRows θ * vandermonde θ :=
    Matrix.ext fun i j => (eq i j).symm
  refine ⟨U,U⁻¹,changeRows θ,(changeRows θ)⁻¹,Matrix.mul_nonsing_inv _ det,row,?_⟩
  rw [row,← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (invertible_rows θ), Matrix.one_mul]

end DegreeInvariants.Three

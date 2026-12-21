module

public import DegreeInvariants.CubeCharts
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Hilbert functions on projective signs

Rows are all homogeneous monomials of a given degree, allowing repeated
indices. Matching the signs suffices even with arbitrary reversals of
individual representatives. The result applies to every column restriction.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Collision
open Finset Matrix
open scoped symmDiff

variable {I E J : Type} [DecidableEq I] (K : Type) [Field K]

def sgn (A : Finset I) (i : I) : K := if i ∈ A then -1 else 1

theorem sgn_ne (A : Finset I) (i : I) : sgn K A i ≠ 0 := by
  unfold sgn
  split <;> simp

theorem sgn_diff (A B : Finset I) (i : I) :
    sgn K (A ∆ B) i = sgn K A i * sgn K B i := by
  by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;> simp [sgn,mem_symmDiff,ha,hb]

theorem sgn_reverse [Fintype I] (A : Finset I) (i : I) :
    sgn K Aᶜ i = sgn K A i * (-1) := by
  by_cases ha : i ∈ A <;> simp [sgn,ha]

def forms (f : E → Finset I) (c : J → E) (j : ℕ) : Matrix (Fin j → I) J K :=
  Matrix.of fun w b ↦ ∏ i, sgn K (f (c b)) (w i)

def hilbert (f : E → Finset I) (c : J → E) (j : ℕ) : ℕ := (forms K f c j).rank

variable [Fintype I] [Fintype J]

theorem hilbert_diff (f : E → Finset I) (c : J → E) (A : Finset I) (j : ℕ) :
    hilbert K (fun x ↦ A ∆ f x) c j = hilbert K f c j := by
  let d (w : Fin j → I) := ∏ i, sgn K A (w i)
  have H : (diagonal d).det ≠ 0 := by
    rw [det_diagonal]
    exact prod_ne_zero_iff.mpr fun w _ ↦ prod_ne_zero_iff.mpr fun i _ ↦ sgn_ne _ _ _
  have he : forms K (fun x ↦ A ∆ f x) c j = diagonal d * forms K f c j := by
    ext w b
    rw [diagonal_mul]
    simp only [forms,of_apply,sgn_diff,prod_mul_distrib,d]
  rw [hilbert,he,rank_mul_eq_right_of_det_ne_zero _ _ H,hilbert]

theorem hilbert_aligned {f g : E → Finset I} {π : Equiv.Perm I} (h : Aligned f g π)
    (c : J → E) (j : ℕ) : hilbert K f c j = hilbert K g c j := by
  classical
  have scales (x) : ∃ v : K, v ≠ 0 ∧ ∀ i : I, sgn K (f x) i = sgn K (g x) (π i)*v := by
    have map (i : I) : sgn K (f x) i = sgn K ((f x).map π.toEmbedding) (π i) := by
      simp [sgn]
    rcases h x with e|e
    · exact ⟨1,one_ne_zero,fun i ↦ by rw [map,e,mul_one]⟩
    exact ⟨-1,neg_ne_zero.mpr one_ne_zero,fun i ↦ by rw [map,e,sgn_reverse]⟩
  choose v hv hs using scales
  let d (b : J) := (v (c b))^j
  let ρ := Equiv.arrowCongr (Equiv.refl (Fin j)) π
  let B := (forms K g c j).submatrix ρ (Equiv.refl J)
  have H : (diagonal d).det ≠ 0 := by
    rw [det_diagonal]
    exact prod_ne_zero_iff.mpr fun b _ ↦ pow_ne_zero _ (hv _)
  have he : forms K f c j = B * diagonal d := by
    ext w b
    rw [mul_diagonal]
    simp only [forms,of_apply,hs,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,
      B,submatrix_apply,ρ,Equiv.arrowCongr_apply,Equiv.refl_apply,Function.comp_apply,
      Equiv.refl_symm,d]
  rw [hilbert,he,rank_mul_eq_left_of_det_ne_zero _ _ H]
  exact rank_submatrix _ _ _

theorem hilbert_center (f : E → Finset I) (o : E) (c : J → E) (j : ℕ) :
    hilbert K (center f o) c j = hilbert K f c j := by
  refine Eq.trans ?_ (hilbert_diff K f c (f o) j)
  apply hilbert_aligned K (π := Equiv.refl I)
  intro x
  unfold center
  unfold side
  split <;> simp

end DegreeInvariants.Collision

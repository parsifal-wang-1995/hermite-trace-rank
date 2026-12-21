module

public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# Obstructions to totally real fibers of the cyclic quadratic system

The first part proves that the necessary integer balance equations for
a contribution to the trace have no solution in the indicated cases.
The second part uses the moment equations of one block.
-/

@[expose] public section
namespace DegreeInvariants.QuadraticCycle
open Finset

/-- x, z, y are the extra exponents from the product of two
squarefree basis words. The other six entries count reductions
and their outputs, one row of the cycle at a time. -/
structure Balance (I : Type*) (prev : I → I) (x z y : I → ℕ) where
  w : I → ℕ
  p : I → ℕ
  q : I → ℕ
  a : I → ℕ
  b : I → ℕ
  h : I → ℕ
  bounds : ∀ i, x i ≤ 2 ∧ z i ≤ 2 ∧ y i ≤ 2
  emitted : ∀ i, p i ≤ w i ∧ q i ≤ w i ∧ w i ≤ p i + q i
  consumed : ∀ i, x i + p i = 2*a i ∧ z i + q i = 2*b i ∧ h i ≤ a i + b i
  feedback : ∀ i, 2*w i = y i + h (prev i)

variable {I : Type*} {prev : I → I} {x z y : I → ℕ}

theorem Balance.max_feedback [Fintype I] (B : Balance I prev x z y) (i : I) :
    B.h i ≤ 6 := by
  obtain ⟨j,_,hm⟩ := univ.exists_max_image B.h ⟨i,mem_univ _⟩
  have hj := hm i (mem_univ _)
  have hj' := hm (prev j) (mem_univ _)
  have := B.bounds j
  obtain ⟨_,_,_⟩ := B.emitted j
  obtain ⟨_,_,_⟩ := B.consumed j
  have := B.feedback j
  omega

theorem Balance.first (B : Balance I prev x z y)
    (i : I) (h : B.h (prev i) ≤ 6) (hx : x i = 0) (hy : y i = 0) :
    B.h i ≤ 3 := by
  have := B.bounds i
  obtain ⟨_,_,_⟩ := B.emitted i
  obtain ⟨_,_,_⟩ := B.consumed i
  have := B.feedback i
  omega

theorem Balance.second (B : Balance I prev x z y)
    (i : I) (h : B.h (prev i) ≤ 3) (hx : x i = 0) (hy : y i = 0) :
    B.h i ≤ 1 := by
  have := B.bounds i
  obtain ⟨_,_,_⟩ := B.emitted i
  obtain ⟨_,_,_⟩ := B.consumed i
  have := B.feedback i
  omega

theorem Balance.last (B : Balance I prev x z y) (i : I)
    (h : B.h (prev i) ≤ 1) (hx : x i = 0) (hz : z i = 0) (hy : y i = 2) :
    False := by
  obtain ⟨_,_,_⟩ := B.emitted i
  obtain ⟨_,_,_⟩ := B.consumed i
  have := B.feedback i
  omega

theorem three_blocks [Fintype I] (i : I)
    (left : x (prev (prev i)) = 0 ∧ y (prev (prev i)) = 0)
    (middle : x (prev i) = 0 ∧ y (prev i) = 0)
    (right : x i = 0 ∧ z i = 0 ∧ y i = 2) :
    IsEmpty (Balance I prev x z y) := by
  constructor
  intro B
  have h := B.first _ (B.max_feedback _) left.1 left.2
  have h' := B.second _ h middle.1 middle.2
  exact B.last i h' right.1 right.2.1 right.2.2

theorem Balance.pure [Fintype I] (B : Balance I prev (fun _ ↦ 0) (fun _ ↦ 0) y)
    (i : I) (h : 0 < B.w i) : y i = 2 ∧ 0 < B.w (prev i) := by
  obtain ⟨j,_,hm⟩ := univ.exists_max_image B.w ⟨i,mem_univ _⟩
  have le (k : I) : B.h k ≤ B.w k := by
    have := B.emitted k
    have := B.consumed k
    omega
  have he : B.w j ≤ 2 := by
    have := B.bounds j
    have := B.feedback j
    have := le (prev j)
    have := hm (prev j) (mem_univ _)
    omega
  have := B.emitted i
  have := B.consumed i
  have := B.feedback i
  have := B.bounds i
  have := le (prev i)
  have := hm (prev i) (mem_univ _)
  omega

end DegreeInvariants.QuadraticCycle

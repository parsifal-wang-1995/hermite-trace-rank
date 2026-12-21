module

public import DegreeInvariants.Overlap
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Two choices at each incidence

A two by two matrix acts independently at all membership bits.
Its product rule proves the Boolean inversions over any commutative
ring. Three special cases count exact patterns, intersections and
complements. The last two differ by an involution.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Overlap
open Finset

variable {E R : Type} [Fintype E] [DecidableEq E] [CommRing R]

abbrev Two (R : Type) := Bool → Bool → R

def transpose (m : Two R) : Two R := fun i j ↦ m j i

def multiply (m n : Two R) : Two R := fun i j ↦ ∑ k, m i k * n k j

def delta : Two R := fun i j ↦ if i = j then 1 else 0
def zeta : Two R := fun i j ↦ if i && !j then 0 else 1
def undo : Two R := fun i j ↦ if i = j then 1 else if i then 0 else -1
def avoid : Two R := fun i j ↦ if i && j then 0 else 1
def alternating : Two R := fun i j ↦ if j then (if i then -1 else 0) else 1

theorem alternating_square : multiply (alternating (R := R)) alternating = delta := by
  funext i j
  cases i <;> cases j <;> simp [multiply,alternating,delta]

theorem undo_zeta : multiply (undo (R := R)) zeta = delta := by
  funext i j
  cases i <;> cases j <;> simp [multiply,undo,zeta,delta]

theorem zeta_undo : multiply (zeta (R := R)) undo = delta := by
  funext i j
  cases i <;> cases j <;> simp [multiply,undo,zeta,delta]

theorem avoid_eq : multiply (alternating (R := R)) zeta = avoid := by
  funext i j
  cases i <;> cases j <;> simp [multiply,alternating,zeta,avoid]

theorem transpose_multiply (m n : Two R) :
    multiply (transpose m) (transpose n) = transpose (multiply n m) := by
  funext i j
  simp only [multiply,transpose,mul_comm]

@[simp] theorem transpose_delta : transpose (delta (R := R)) = delta := by
  funext i j
  simp [transpose,delta,eq_comm]

def bit (A : Finset E) (i : E) := decide (i ∈ A)

def bits (E : Type) [Fintype E] [DecidableEq E] : Finset E ≃ (E → Bool) where
  toFun := bit
  invFun b := univ.filter fun i ↦ b i = true
  left_inv A := by ext; simp [bit]
  right_inv b := by funext i; simp [bit]

def entry (m : Two R) (A B : Finset E) := ∏ i, m (bit A i) (bit B i)

def change (m : Two R) (f : Finset E → R) (A : Finset E) :=
  ∑ B, entry m A B * f B

theorem entry_multiply (m n : Two R) (A C : Finset E) :
    entry (multiply m n) A C = ∑ B : Finset E, entry m A B * entry n B C := by
  unfold entry multiply
  rw [Fintype.prod_sum]
  symm
  refine Fintype.sum_equiv (bits E) _ _ fun B ↦ ?_
  rw [← prod_mul_distrib]
  rfl

theorem compose (m n : Two R) (f : Finset E → R) :
    change m (change n f) = change (multiply m n) f := by
  funext A
  simp only [change,entry_multiply,mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]

@[simp]
theorem unchanged (f : Finset E → R) : change delta f = f := by
  funext A
  rw [change,sum_eq_single_of_mem A (mem_univ _)]
  · simp [entry,delta]
  intro B _ hn
  have hm : ∃ i, bit A i ≠ bit B i := by
    by_contra! h
    exact hn ((bits E).injective (funext h)).symm
  obtain ⟨i,hi⟩ := hm
  rw [entry,prod_eq_zero (mem_univ i) (by simp [delta,hi]),zero_mul]

theorem change_involutive (f : Finset E → R) :
    change alternating (change alternating f) = f := by
  rw [compose,alternating_square,unchanged]

theorem intersection_form (f : Finset E → R) (A : Finset E) :
    change zeta f A = ∑ B : Finset E with A ⊆ B, f B := by
  rw [change,sum_filter]
  refine sum_congr rfl fun B _ ↦ ?_
  split
  · rename_i h
    have he (i : E) : zeta (R := R) (bit A i) (bit B i) = 1 := by
      by_cases ha : i ∈ A
      · simp [bit,zeta,ha,h ha]
      simp [bit,zeta,ha]
    simp [entry,he]
  rename_i h
  obtain ⟨i,ha,hb⟩ := not_subset.mp h
  rw [entry,prod_eq_zero (mem_univ i) (by simp [bit,zeta,ha,hb]),zero_mul]

theorem complement_form (f : Finset E → R) (A : Finset E) :
    change avoid f A = ∑ B : Finset E with Disjoint A B, f B := by
  rw [change,sum_filter]
  refine sum_congr rfl fun B _ ↦ ?_
  split
  · rename_i h
    have he (i : E) : avoid (R := R) (bit A i) (bit B i) = 1 := by
      by_cases ha : i ∈ A
      · simp [bit,avoid,ha,disjoint_left.mp h ha]
      simp [bit,avoid,ha]
    simp [entry,he]
  rename_i h
  obtain ⟨i,ha,hb⟩ := not_disjoint_iff.mp h
  rw [entry,prod_eq_zero (mem_univ i) (by simp [bit,avoid,ha,hb]),zero_mul]

theorem subset_form (f : Finset E → R) (A : Finset E) :
    change alternating f A = ∑ B ∈ A.powerset, (-1:R)^B.card * f B := by
  rw [change,show A.powerset = univ.filter (fun B ↦ B ⊆ A)
    by ext; simp,sum_filter]
  refine sum_congr rfl fun B _ ↦ ?_
  split
  · rename_i h
    have he (i : E) : alternating (R := R) (bit A i) (bit B i) =
        if i ∈ B then -1 else 1 := by
      by_cases hb : i ∈ B
      · simp [bit,alternating,hb,h hb]
      simp [bit,alternating,hb]
    simp only [entry,he,← prod_filter,filter_mem_eq_inter,univ_inter,prod_const]
  rename_i h
  obtain ⟨i,hb,ha⟩ := not_subset.mp h
  rw [entry,prod_eq_zero (mem_univ i) (by simp [bit,alternating,ha,hb]),zero_mul]

theorem recover_intersections (f : Finset E → R) (A : Finset E) :
    (∑ B ∈ A.powerset, (-1:R)^B.card * ∑ C : Finset E with Disjoint B C, f C) =
      ∑ C : Finset E with A ⊆ C, f C := by
  simp_rw [← complement_form,← subset_form,← intersection_form,
    ← avoid_eq,← compose,change_involutive]

end DegreeInvariants.Overlap

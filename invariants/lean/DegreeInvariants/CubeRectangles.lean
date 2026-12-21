module

public import DegreeInvariants.MorseShift
public import Mathlib.Tactic.LinearCombination

/-!
# The third corners of a rectangle in a real cube

Use zero-one vertices and translate the base vertex to zero by
coordinate flips. A fourth corner exists exactly for a disjoint
or a nested pair of difference sets. For the linear calculation,
the coefficients may be taken in any field of characteristic zero.
-/

@[expose] public section
namespace DegreeInvariants.Collision
open Finset
open scoped symmDiff

variable {I : Type} [DecidableEq I] {A B C D : Finset I}

def bit (K : Type) [Field K] (A : Finset I) (i : I) : K :=
  if i ∈ A then 1 else 0

/-- The fourth difference vector is an affine combination with nonzero
coefficients at each of the other three vertices. -/
def Fourth (K : Type) [Field K] (A B C : Finset I) :=
  ∃ a b : K, a ≠ 0 ∧ b ≠ 0 ∧ a+b ≠ 1 ∧
    ∀ i, bit K C i = a*bit K A i + b*bit K B i

def Extends (K : Type) [Field K] (A B : Finset I) :=
  A.Nonempty ∧ B.Nonempty ∧ A ≠ B ∧ ∃ C, Fourth K A B C

def Fits (A B : Finset I) :=
  A.Nonempty ∧ B.Nonempty ∧ A ≠ B ∧ (Disjoint A B ∨ A ⊆ B ∨ B ⊆ A)

theorem pair_independent (K : Type) [Field K] (ha : A.Nonempty) (hb : B.Nonempty)
    (hne : A ≠ B) {a b : K}
    (h : ∀ i, a*bit K A i + b*bit K B i = 0) : a = 0 ∧ b = 0 := by
  by_cases hs : A ⊆ B
  · obtain ⟨i,hi,hn⟩ := not_subset.mp (fun he ↦ hne (Subset.antisymm hs he))
    have hz : b = 0 := by simpa [bit,hi,hn] using h i
    obtain ⟨j,hj⟩ := ha
    exact ⟨by simpa [bit,hj,hz] using h j,hz⟩
  obtain ⟨i,hi,hn⟩ := not_subset.mp hs
  have hz : a = 0 := by simpa [bit,hi,hn] using h i
  obtain ⟨j,hj⟩ := hb
  exact ⟨hz,by simpa [bit,hj,hz] using h j⟩

theorem fourth_iff (K : Type) [Field K] [CharZero K] (A B : Finset I) :
    Extends K A B ↔ Fits A B := by
  constructor
  · rintro ⟨hA,hB,he,C,a,b,ha,hb,_,h⟩
    refine ⟨hA,hB,he,?_⟩
    by_contra! hn
    obtain ⟨i,hi,hi'⟩ := not_subset.mp hn.2.1
    obtain ⟨j,hj,hj'⟩ := not_subset.mp hn.2.2
    obtain ⟨l,hl,hl'⟩ := not_disjoint_iff.mp hn.1
    have a1 : a = 1 := by
      by_cases hc : i ∈ C
      · simpa [bit,hc,hi,hi'] using (h i).symm
      exact (ha (by simpa [bit,hc,hi,hi'] using (h i).symm)).elim
    have b1 : b = 1 := by
      by_cases hc : j ∈ C
      · simpa [bit,hc,hj,hj'] using (h j).symm
      exact (hb (by simpa [bit,hc,hj,hj'] using (h j).symm)).elim
    have e := h l
    by_cases hc : l ∈ C <;> norm_num [bit,a1,b1,hc,hl,hl'] at e
  rintro ⟨ha,hb,he,h⟩
  refine ⟨ha,hb,he,?_⟩
  rcases h with h|h|h
  · refine ⟨A ∪ B,1,1,one_ne_zero,one_ne_zero,by norm_num,?_⟩
    intro i
    by_cases hi : i ∈ A
    · simp [bit,hi,disjoint_left.mp h hi]
    simp [bit,hi]
  · refine ⟨B \ A,-1,1,by norm_num,one_ne_zero,by norm_num,?_⟩
    intro i
    by_cases hi : i ∈ A
    · simp [bit,hi,h hi]
    simp [bit,hi]
  refine ⟨A \ B,1,-1,one_ne_zero,by norm_num,by norm_num,?_⟩
  intro i
  by_cases hi : i ∈ B
  · simp [bit,hi,h hi]
  simp [bit,hi]

theorem fourth_distinct (K : Type) [Field K] (h : Extends K A B)
    (hc : Fourth K A B C) : C ≠ ∅ ∧ C ≠ A ∧ C ≠ B := by
  obtain ⟨ha,hb,he,_⟩ := h
  obtain ⟨a,b,h₁,h₂,_,hv⟩ := hc
  refine ⟨?_,?_,?_⟩
  · rintro rfl
    exact h₁ (pair_independent K ha hb he (a := a) (b := b)
      (fun i ↦ by simpa [bit] using (hv i).symm)).1
  · rintro rfl
    exact h₂ (pair_independent K ha hb he (a := a-1) (b := b)
      (fun i ↦ by linear_combination -hv i)).2
  rintro rfl
  exact h₁ (pair_independent K ha hb he (a := a) (b := b-1)
    (fun i ↦ by linear_combination -hv i)).1

def Rect (K : Type) [Field K] (a b c d : Finset I) :=
  let u := a ∆ b
  let v := a ∆ c
  u.Nonempty ∧ v.Nonempty ∧ u ≠ v ∧ Fourth K u v (a ∆ d)

theorem completion (K : Type) [Field K] [CharZero K] (a b c : Finset I) :
    (∃ d, Rect K a b c d) ↔ Fits (a ∆ b) (a ∆ c) := by
  rw [← fourth_iff K]
  constructor
  · rintro ⟨d,h⟩
    exact ⟨h.1,h.2.1,h.2.2.1,_,h.2.2.2⟩
  rintro ⟨h₁,h₂,he,d,hd⟩
  exact ⟨a ∆ d,h₁,h₂,he,by rw [symmDiff_symmDiff_cancel_left]; exact hd⟩

end DegreeInvariants.Collision

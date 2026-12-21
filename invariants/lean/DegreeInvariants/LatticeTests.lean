module

public import DegreeInvariants.RootIndependence

/-!
# Recovering a multiset from translated tests on classes

The sum of indicator weights over distinct residue classes gives
the rank for constant weights and the Hermite signature for signed
weights. The gains determine simultaneous membership tests.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Dictionaries
open Finset
open scoped Classical

variable {T M C : Type} [Fintype T] [DecidableEq C] [DecidableEq M]

/-- T indexes candidate lattices. A class can be recorded in any common
alphabet, for instance a disjoint union of quotient groups. -/
def reading (f : T → M → C) (z : T → C → ℤ) (B : Finset M) : ℤ :=
  ∑ t, ∑ c ∈ B.image (f t), z t c

def restrictions (f : T → M → C) (z : T → C → ℤ) (b : M) (A B : Finset M) : ℤ :=
  ∑ t, if (∀ a ∈ A, f t a = f t b) ∧ (∀ a ∈ B, f t a ≠ f t b)
    then z t (f t b) else 0

variable (f : T → M → C) (z : T → C → ℤ)

theorem gain (b : M) (B : Finset M) :
    reading f z (insert b B) - reading f z B = restrictions f z b ∅ B := by
  rw [reading,reading,← sum_sub_distrib]
  refine sum_congr rfl fun t _ ↦ ?_
  rw [image_insert]
  by_cases h : f t b ∈ B.image (f t)
  · rw [insert_eq_of_mem h,sub_self]
    obtain ⟨a,ha,e⟩ := mem_image.mp h
    exact (ite_eq_right (fun g ↦ g.2 a ha e)).symm
  rw [sum_insert h,add_sub_cancel_right]
  exact (ite_eq_left ⟨by simp,fun a ha e ↦ h (mem_image.mpr ⟨a,ha,e⟩)⟩).symm

theorem next (b a : M) (A B : Finset M) :
    restrictions f z b (insert a A) B =
      restrictions f z b A B - restrictions f z b A (insert a B) := by
  unfold restrictions
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun t _ ↦ ?_
  by_cases h : f t a = f t b <;> simp [h]

theorem simultaneous {u v : T → C → ℤ} {n : ℕ}
    (h : ∀ B : Finset M, B.card ≤ n+1 → reading f u B = reading f v B) (b : M)
    (A B : Finset M) (hk : A.card+B.card ≤ n) :
    restrictions f u b A B = restrictions f v b A B := by
  induction A using Finset.induction_on generalizing B with
  | empty =>
    rw [← gain,← gain,h B (by omega),h (insert b B) (by have := card_insert_le b B; omega)]
  | @insert a A ha ih =>
    rw [card_insert_of_notMem ha] at hk
    rw [next,next,ih B (by omega),ih (insert a B) (by have := card_insert_le a B; omega)]

/-- Standard triangular inversion on any finite family of candidate types. -/
theorem eliminate {D : Type} [LinearOrder D] (order : T → D)
    (R : T → T → Prop) [DecidableRel R] (key : ∀ t, R t t)
    (step : ∀ t j, R t j → j ≠ t → order j < order t) {x y : T → ℤ}
    (h : ∀ t, ∑ j, (if R t j then x j else 0) = ∑ j, (if R t j then y j else 0)) :
    x = y := by
  classical
  funext a
  by_contra ne
  let U := univ.filter fun t ↦ x t ≠ y t
  have hu : U.Nonempty := ⟨a,mem_filter.mpr ⟨mem_univ _,ne⟩⟩
  obtain ⟨t,ht,hm⟩ := U.exists_min_image order hu
  have eq := sub_eq_zero.mpr (h t)
  rw [← sum_sub_distrib,sum_eq_single_of_mem t (mem_univ _)] at eq
  · simp only [key,ite_true,sub_eq_zero] at eq
    exact (mem_filter.mp ht).2 eq
  intro j hJ hj
  by_cases hh : R t j
  · have he : x j = y j := Classical.byContradiction fun hne ↦
      (step t j hh hj).not_ge (hm j (mem_filter.mpr ⟨hJ,hne⟩))
    simp [he]
  simp [hh]

/-- Test at b = 0 with the basis vectors of the lattice t. The
order is increasing index. -/
theorem rank_recovery (b : M) (index : T → ℕ) (test : T → Finset M) {n : ℕ}
    (hs : ∀ t, (test t).card ≤ n)
    (key : ∀ t, ∀ a ∈ test t, f t a = f t b)
    (step : ∀ t j, (∀ a ∈ test t, f j a = f j b) → j ≠ t → index j < index t)
    {x y : T → ℤ}
    (h : ∀ B : Finset M, B.card ≤ n+1 →
       reading f (fun t _ ↦ x t) B = reading f (fun t _ ↦ y t) B) : x = y := by
  apply eliminate index (fun t j ↦ ∀ a ∈ test t, f j a = f j b) key step
  intro t
  have ha := simultaneous f h b (test t) ∅ (by simpa using hs t)
  simpa only [restrictions,notMem_empty,IsEmpty.forall_iff,implies_true,and_true] using ha

end DegreeInvariants.Dictionaries

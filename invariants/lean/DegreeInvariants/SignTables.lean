module

public import Mathlib.Data.Fintype.Sets
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Independent fair predictions and compatibility

J is the disjoint union of the input tables. A point x demands a
bit from each address in ask x. It succeeds when all its demands
are met. The number of unused addresses gives the exact exponent.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Signs
open Finset
open scoped Classical

variable {X J : Type} [Fintype J]
variable (ask : X → Finset J) (bit : X → J → Bool)

def compatible (A : Finset X) :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ j ∈ ask x, j ∈ ask y → bit x j = bit y j

def meets (A : Finset X) (f : J → Bool) :=
  ∀ x ∈ A, ∀ j ∈ ask x, f j = bit x j

def tables (A : Finset X) := univ.filter (meets ask bit A)

variable {ask bit} {A : Finset X}

theorem consistency : (tables ask bit A).Nonempty ↔ compatible ask bit A := by
  constructor
  · rintro ⟨f,hf⟩ x hx y hy j hj hj'
    have h := (mem_filter.mp hf).2
    exact (h x hx j hj).symm.trans (h y hy j hj')
  intro h
  let f : J → Bool := fun j ↦ decide (∃ x ∈ A, j ∈ ask x ∧ bit x j = true)
  refine ⟨f, mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  intro x hx j hj
  apply Bool.eq_iff_iff.mpr
  simp only [f,decide_eq_true_eq]
  constructor
  · rintro ⟨y,hy,hj',he⟩
    exact (h x hx y hy j hj hj').trans he
  exact fun he ↦ ⟨x,hx,hj,he⟩

def unused (ask : X → Finset J) (A : Finset X) := (A.biUnion ask)ᶜ

def readOff (f : J → Bool) (A : Finset X) (ask : X → Finset J) (j : unused ask A) :=
  f j

theorem count_compatible (hc : compatible ask bit A) :
    (tables ask bit A).card = 2 ^ (Fintype.card J - (A.biUnion ask).card) := by
  obtain ⟨g,hg⟩ := consistency.mpr hc
  let f (q : unused ask A → Bool) (j : J) :=
    if h : j ∈ unused ask A then q ⟨j,h⟩ else g j
  have he : (tables ask bit A).card =
      (univ : Finset (unused ask A → Bool)).card := by
    apply card_bij' (fun p _ ↦ readOff p A ask) (fun q _ ↦ f q)
    · exact fun _ _ ↦ mem_univ _
    · intro q _
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      intro x hx j hj
      have h : j ∉ unused ask A := by
        rw [unused,mem_compl,not_not]
        exact mem_biUnion.mpr ⟨x,hx,hj⟩
      simp only [f,dite_eq_right h]
      exact (mem_filter.mp hg).2 x hx j hj
    · intro p hp
      funext j
      by_cases h : j ∈ unused ask A
      · simp only [f,h,dite_eq_left,readOff]
      simp only [f,dite_eq_right h]
      rw [unused,mem_compl,not_not] at h
      obtain ⟨x,hx,hj⟩ := mem_biUnion.mp h
      exact ((mem_filter.mp hg).2 x hx j hj).trans ((mem_filter.mp hp).2 x hx j hj).symm
    · intro q _
      funext j
      exact dite_eq_left j.2
  rw [he,card_univ,Fintype.card_fun,Fintype.card_coe,Fintype.card_bool,unused,card_compl]

theorem count_tables (ask : X → Finset J) (bit : X → J → Bool) (A : Finset X) :
    (tables ask bit A).card =
    if compatible ask bit A then 2 ^ (Fintype.card J - (A.biUnion ask).card) else 0 := by
  split
  · exact count_compatible ‹_›
  rename_i h
  rw [not_nonempty_iff_eq_empty.mp (mt consistency.mp h),card_empty]

end DegreeInvariants.Signs

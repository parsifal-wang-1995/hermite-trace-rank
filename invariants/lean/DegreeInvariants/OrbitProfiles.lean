module

public import DegreeInvariants.OrbitRealization

/-!
# Exact profiles for a finite list of conjugation orbits

A stable orbit is counted using the fixed points of its affine involution.
Each exchanged pair of orbits contributes zero and an even number of sheets.
The realization theorem in the paper constructs polynomial families from
the affine subspaces. This file proves the finite equivalence on both sides.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Chamber
open Finset

inductive Admits (H : Type) [AddCommGroup H] : (H → ℕ) → ℕ → Prop where
  | empty : Admits H 0 0
  | pair {f n} : Admits H f n → Admits H f (n+2)
  | stable {f n} {D : Type} [AddCommGroup D] [Finite D] (a : Orbit H D) :
      Admits H f n → Admits H (fun s ↦ a.realCount s + f s) (Nat.card D+n)

variable {H : Type} [AddCommGroup H] [Module Bit H] {f : H → ℕ} {n : ℕ}

omit [Module Bit H] in
theorem Admits.pad (h : Admits H f n) (k : ℕ) : Admits H f (n+2*k) := by
  induction k with
  | zero => simpa
  | succ k ih => rw [Nat.mul_succ,← add_assoc]; exact .pair ih

variable [Fintype H] [DecidableEq H]

def value (L : List (Finset H)) (s : H) :=
  (L.map fun A ↦ if s ∈ A then cost H A else 0).sum

def Legal (L : List (Finset H)) := ∀ A ∈ L, Flat id A

def Profiles (H : Type) [AddCommGroup H] [Fintype H] [DecidableEq H] (f : H → ℕ) (n : ℕ) :=
  ∃ L : List (Finset H), Legal L ∧ value L = f ∧ ∃ k, n = bill H L + 2*k

theorem atom (a : Finset H) (ha : Flat id a) (hf : Admits H f n) :
    Admits H (fun s ↦ (if s ∈ a then cost H a else 0) + f s) (cost H a + n) := by
  obtain ⟨x,hx⟩ := ha.1
  have h := Admits.stable (ha.orbit hx) hf
  simpa only [Orbit.exact_count,ha.face hx,← ha.cost hx] using h

theorem realization {L : List (Finset H)} (hl : Legal L) : Admits H (value L) (bill H L) := by
  induction L with
  | nil => exact .empty
  | cons a L ih =>
    exact atom a (hl a (by simp)) (ih (fun A ha ↦ hl A (List.mem_cons_of_mem a ha)))

theorem classification : Admits H f n ↔ Profiles H f n := by
  constructor
  · intro h
    induction h with
    | empty => exact ⟨[],by simp [Legal],rfl,0,rfl⟩
    | pair _ ih =>
      obtain ⟨L,hl,e,k,ek⟩ := ih
      exact ⟨L,hl,e,k+1,by omega⟩
    | @stable f n D _ _ a _ ih =>
      obtain ⟨L,hl,e,k,ek⟩ := ih
      obtain ⟨l,hel⟩ := a.even_excess
      have he := a.cost_le
      refine ⟨a.face::L,?_,?_,k+l,?_⟩
      · intro A ha
        rcases List.mem_cons.mp ha with rfl|ha
        · exact a.flat
        exact hl _ ha
      · funext s
        by_cases hs : s ∈ a.face <;> simp [Orbit.exact_count,← e,value,hs]
      simp only [bill,List.map_cons,List.sum_cons] at ek ⊢
      omega
  rintro ⟨L,hl,rfl,k,rfl⟩
  exact (realization hl).pad k

omit [Module Bit H] in
theorem support {L : List (Finset H)} (hl : Legal L) (s : H) :
    0 < value L s ↔ ∃ A ∈ L, s ∈ A := by
  induction L with
  | nil => simp [value]
  | cons A L ih =>
    have he : value (A::L) s = (if s ∈ A then cost H A else 0) + value L s := rfl
    have hn := cost_pos Function.injective_id (hl A (by simp)).1
    rw [he,Nat.add_pos_iff_pos_or_pos,ih (fun B hb ↦ hl B (List.mem_cons_of_mem A hb))]
    by_cases hs : s ∈ A <;> simp [hs,hn]

def RealRegion (S : Finset H) (n : ℕ) :=
  ∃ f d, Admits H f d ∧ d ≤ n ∧ ∀ s, 0 < f s ↔ s ∈ S

theorem least_degree (S : Finset H) : RealRegion S n ↔ minimum id S ≤ n := by
  rw [← budget_iff]
  constructor
  · rintro ⟨f,d,hf,hb,hs⟩
    obtain ⟨L,hl,rfl,k,rfl⟩ := classification.mp hf
    refine ⟨L,⟨fun A ha ↦ ⟨hl A ha,?_⟩,?_⟩,by omega⟩
    · intro i hi
      exact (hs i).mp ((support hl i).mpr ⟨A,ha,hi⟩)
    exact fun i hi ↦ (support hl i).mp ((hs i).mpr hi)
  rintro ⟨L,hL,hb⟩
  have hl : Legal L := fun A ha ↦ (hL.legal A ha).1
  refine ⟨_,_,realization hl,hb,fun i ↦ (support hl i).trans ⟨?_,hL.all i⟩⟩
  rintro ⟨A,ha,hi⟩
  exact (hL.legal A ha).2 hi

end DegreeInvariants.Chamber

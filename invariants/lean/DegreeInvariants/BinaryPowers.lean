module

public import DegreeInvariants.RankFlats
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.ZMod.Basic

/-!
# Binary powers and the Boolean transform

The input is the explicit integer degree formula of reciprocal.tex at
two positive integer powers, ordered from low to high. This module does not assume any realization by a matrix
or any facts about the algebraic geometry of the critical equations.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Reciprocal
open Genus Finset

variable {E : Type} [DecidableEq E]

private theorem cancellation (e : E) (T : Finset (Finset E)) (f : Finset E → ℤ)
    (hi : ∀ A ∈ T, insert e A ∈ T) (he : ∀ A ∈ T, A.erase e ∈ T)
    (hf : ∀ A ∈ T, f (insert e A) = f A) :
    ∑ A ∈ T, (-1)^A.card * f A = 0 := by
  let u := fun A : Finset E ↦ if e ∈ A then A.erase e else insert e A
  have add (A : Finset E) (hA : A ∈ T) (ha : e ∉ A) :
      (-1)^A.card * f A + (-1)^(insert e A).card * f (insert e A) = 0 := by
    rw [card_insert_of_notMem ha,hf A hA,pow_succ]
    ring
  refine sum_involution (fun A _ ↦ u A) ?_ ?_ ?_ ?_
  · intro A hA
    by_cases h : e ∈ A
    · rw [add_comm]
      simpa only [u,ite_eq_left h,insert_erase h] using add (A.erase e) (he A hA)
        (notMem_erase _ _)
    simpa only [u,ite_eq_right h] using add A hA h
  · intro A _ _ h
    by_cases ha : e ∈ A
    · have hn : e ∉ u A := by simp [u,ha]
      rw [h] at hn
      exact hn ha
    exact ha (h ▸ (show e ∈ u A by simp [u,ha]))
  · intro A hA
    unfold u
    split
    · exact he A hA
    exact hi A hA
  intro A _
  by_cases h : e ∈ A <;> simp [u,h]

def transform (D : Finset E → ℤ) (F : Finset E) : ℤ :=
  (-1)^F.card * ∑ A ∈ F.powerset, (-1)^A.card * D A

def inside (a b : ℕ) (r : Finset E → ℕ) (F : Finset E) : ℤ :=
  ∑ A ∈ F.powerset, (-1)^A.card * ((a:ℤ)^r A * (b:ℤ)^(r F - r A))

variable [Fintype E]

def twoCosts (a b : ℕ) (r : Finset E → ℕ) (A : Finset E) : ℤ :=
  (-1)^r univ * ∑ S : Finset E, (-1)^S.card *
    ((a:ℤ)^r (S ∩ A) * (b:ℤ)^(r S - r (S ∩ A)))

def outside (b : ℕ) (r : Finset E → ℕ) (F : Finset E) : ℤ :=
  ∑ S : Finset E with F ⊆ S, (-1)^S.card * (b:ℤ)^(r S - r F)

variable (a b : ℕ) {r : Finset E → ℕ} {F S : Finset E}

omit [Fintype E] in
private theorem cross (hr : RankAxioms r) (F S : Finset E) :
    ∑ A ∈ F.powerset, (-1)^A.card *
      ((-1)^S.card * ((a:ℤ)^r (S ∩ A) * (b:ℤ)^(r S - r (S ∩ A))) : ℤ) =
    if F ⊆ S then (-1)^S.card * (b:ℤ)^(r S - r F) * inside a b r F else 0 := by
  split
  · rename_i h
    rw [inside,mul_sum]
    refine sum_congr rfl fun A hA ↦ ?_
    have ha := mem_powerset.mp hA
    have he : r S - r (S ∩ A) = (r S - r F) + (r F - r A) := by
      rw [inter_eq_right.mpr (ha.trans h)]
      have := hr.mono h
      have := hr.mono ha
      omega
    rw [he,inter_eq_right.mpr (ha.trans h),pow_add]
    ring
  rename_i h
  obtain ⟨e,he,hs⟩ := not_subset.mp h
  refine cancellation e _ _ ?_ ?_ ?_
  · exact fun A ha ↦ mem_powerset.mpr (insert_subset he (mem_powerset.mp ha))
  · exact fun A ha ↦ mem_powerset.mpr ((erase_subset _ _).trans (mem_powerset.mp ha))
  intro A _
  rw [inter_insert_of_notMem hs]

theorem two_factor (hr : RankAxioms r) (F : Finset E) :
    transform (twoCosts a b r) F =
      (-1)^F.card * ((-1)^r univ * (outside b r F * inside a b r F)) := by
  rw [transform,outside,sum_filter,sum_mul]
  congr 1
  simp_rw [twoCosts,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun S _ ↦ ?_
  simp_rw [mul_left_comm _ ((-1:ℤ)^r univ)]
  rw [← mul_sum,cross a b hr]
  split <;> simp

theorem outside_of_nonflat (hr : RankAxioms r) (hf : ¬Flat r F) : outside b r F = 0 := by
  unfold Flat at hf
  push Not at hf
  obtain ⟨e,he,h⟩ := hf
  have hz := le_antisymm h (hr.mono (subset_insert _ _))
  unfold outside
  refine cancellation e _ _ ?_ ?_ ?_
  · exact fun A ha ↦ mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ha).2.trans (subset_insert e A)⟩
  · intro A ha
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    exact fun i hi ↦ mem_erase.mpr ⟨by rintro rfl; contradiction, (mem_filter.mp ha).2 hi⟩
  intro A ha
  rw [dependent_mono hr hz (mem_filter.mp ha).2]

abbrev binary (r : Finset E → ℕ) := twoCosts 2 3 r

theorem binary_factor (hr : RankAxioms r) (F : Finset E) :
    transform (binary r) F =
      (-1)^F.card * ((-1)^r univ * (outside 3 r F * inside 2 3 r F)) :=
  two_factor 2 3 hr F

end DegreeInvariants.Reciprocal

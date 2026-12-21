module

public import DegreeInvariants.PlacedTests

/-!
# Signed recovery using the relation supplied by a character

All differences outside the active classes are known. For a
remaining class the translated probe consists of a representative b
and at most n-1 other exponents. Only an earlier lattice can also
contribute to its recovered weight.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Dictionaries
open Finset
open scoped Classical

variable {T M C : Type} [Fintype T] [DecidableEq C] [DecidableEq M]

theorem signed_recovery (f : T → M → C) (index : T → ℕ) (active : T → C → Prop)
    (base : T → C → M) (test : T → C → Finset M) {n : ℕ}
    (hs : ∀ t c, active t c → (test t c).card ≤ n)
    (key : ∀ t c, active t c → f t (base t c) = c ∧ ∀ a ∈ test t c, f t a = c)
    (step : ∀ t c j, active t c → active j (f j (base t c)) →
      (∀ a ∈ test t c, f j a = f j (base t c)) → j ≠ t → index j < index t)
    {x y : T → C → ℤ} (known : ∀ t c, ¬ active t c → x t c = y t c)
    (h : ∀ B : Finset M, B.card ≤ n+1 → reading f x B = reading f y B) :
    x = y := by
  classical
  funext t c
  suffices ht : ∀ d, ∀ i, index i = d → ∀ a, x i a = y i a from ht _ t rfl c
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro i hi a
    by_cases ha : active i a
    · obtain ⟨hb,hk⟩ := key i a ha
      have eq := sub_eq_zero.mpr (simultaneous f h (base i a) (test i a) ∅
        (by simpa using hs i a ha))
      unfold restrictions at eq
      rw [← sum_sub_distrib,sum_eq_single_of_mem i (mem_univ _)] at eq
      · simp [hb,sub_eq_zero] at eq
        rwa [ite_eq_left hk,ite_eq_left hk] at eq
      intro j _ hne
      by_cases he : ∀ b ∈ test i a, f j b = f j (base i a)
      · have e : x j (f j (base i a)) = y j (f j (base i a)) := by
          by_cases hj : active j (f j (base i a))
          · exact ih _ ((step i a j ha hj he hne).trans_eq hi) j rfl _
          exact known j _ hj
        rw [e,sub_self]
      simp only [he,false_and,ite_false,sub_self]
    exact known i a ha

end DegreeInvariants.Dictionaries

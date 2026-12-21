module

public import DegreeInvariants.SignTables

/-!
# Factorial moments of the number of successful parents

The left side sums one binomial coefficient per complete truth table.
Dividing both sides by 2^|J| gives the binomial moment for independent
fair predictions. Compatibility also characterizes the attainable
lower bounds on the number of successful parents.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Signs
open Finset
open scoped Classical

variable {X J : Type} [Fintype X] [Fintype J]
variable (ask : X → Finset J) (bit : X → J → Bool)

def successes (f : J → Bool) :=
    univ.filter fun x ↦ ∀ j ∈ ask x, f j = bit x j

theorem subset_successes {A : Finset X} {f : J → Bool} :
    A ⊆ successes ask bit f ↔ meets ask bit A f := by
  simp [successes,subset_iff,meets]

theorem maximum (k : ℕ) :
    (∃ f, k ≤ (successes ask bit f).card) ↔
    ∃ A : Finset X, k ≤ A.card ∧ compatible ask bit A := by
  constructor
  · rintro ⟨f,hf⟩
    refine ⟨_,hf,consistency.mp ⟨f,mem_filter.mpr ⟨mem_univ _,?_⟩⟩⟩
    exact (subset_successes ask bit).mp (Subset.refl _)
  rintro ⟨A,hA,h⟩
  obtain ⟨f,hf⟩ := consistency.mpr h
  exact ⟨f,hA.trans (card_le_card ((subset_successes ask bit).mpr (mem_filter.mp hf).2))⟩

theorem fixed_table (f : J → Bool) (k : ℕ) :
    (successes ask bit f).card.choose k =
      ∑ A ∈ powersetCard k (univ : Finset X), if meets ask bit A f then 1 else 0 := by
  have h : powersetCard k (successes ask bit f) =
      (powersetCard k univ).filter fun A ↦ meets ask bit A f := by
    ext A
    simp only [mem_powersetCard,mem_filter,subset_univ,true_and,subset_successes]
    exact and_comm
  rw [← card_powersetCard,h,card_filter]

theorem moments (k : ℕ) :
    (∑ f : J → Bool, (successes ask bit f).card.choose k) =
      ∑ A ∈ powersetCard k (univ : Finset X),
        if compatible ask bit A then 2 ^ (Fintype.card J - (A.biUnion ask).card) else 0 := by
  simp only [fixed_table]
  rw [sum_comm]
  refine sum_congr rfl fun A _ ↦ ?_
  rw [← count_tables, tables, card_filter]

end DegreeInvariants.Signs

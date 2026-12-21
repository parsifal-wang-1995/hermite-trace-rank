module

public import DegreeInvariants.RankFlats
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The signed spanning sum of a minor

For a contraction by A followed by restriction to B, the signed count
of spanning subsets is positive exactly when no element of B lies in
the closure of A. The proof works directly with finite rank axioms.
-/

@[expose] public section
namespace DegreeInvariants.Reciprocal
open Genus Finset

variable {E : Type} [DecidableEq E] {A B : Finset E} {r : Finset E → ℕ} {e : E}

def Spanning (r : Finset E → ℕ) (A B : Finset E) : ℤ :=
  ∑ S ∈ B.powerset, if r (A ∪ S) = r (A ∪ B)
    then (-1:ℤ)^(r (A ∪ B) - r A + S.card) else 0

def NoLoops (r : Finset E → ℕ) (A B : Finset E) : Prop :=
  ∀ i ∈ B, r A < r (insert i A)

private theorem sp_loop (hr : RankAxioms r) (h : r (insert e A) = r A) (he : e ∉ B) :
    Spanning r A (insert e B) = 0 := by
  rw [Spanning,sum_powerset_insert he,← sum_add_distrib]
  refine sum_eq_zero fun S hS ↦ ?_
  have hs : e ∉ S := fun h' ↦ he (mem_powerset.mp hS h')
  rw [union_insert,union_insert,dependent_mono hr h (subset_union_left (s₂ := S)),
    card_insert_of_notMem hs,Nat.add_succ,pow_succ]
  split <;> ring

private theorem sp_regular (hr : RankAxioms r) (h : r A < r (insert e A)) (he : e ∉ B) :
    Spanning r A (insert e B) =
      (if r (A ∪ B) = r (A ∪ insert e B) then Spanning r A B else 0) +
        Spanning r (insert e A) B := by
  have h₀ := gain_le hr e A
  have h₁ : r (insert e A) ≤ r (insert e (A ∪ B)) :=
    hr.mono (insert_subset_insert _ subset_union_left)
  rw [Spanning,sum_powerset_insert he]
  congr 1
  · split
    · rename_i eq
      rw [← eq]
      rfl
    rename_i hn
    have hl : r (A ∪ B) < r (A ∪ insert e B) := lt_of_le_of_ne
      (hr.mono (union_subset_union subset_rfl (subset_insert _ _))) hn
    apply sum_eq_zero
    intro S hS
    have hle : r (A ∪ S) ≤ r (A ∪ B) :=
      hr.mono (union_subset_union subset_rfl (mem_powerset.mp hS))
    rw [ite_eq_right (hle.trans_lt hl).ne]
  rw [Spanning]
  refine sum_congr rfl fun S hS ↦ ?_
  have hs : e ∉ S := fun h' ↦ he (mem_powerset.mp hS h')
  rw [union_insert,union_insert,insert_union,insert_union,card_insert_of_notMem hs]
  rw [show r (insert e (A ∪ B)) - r A + (S.card + 1) =
    r (insert e (A ∪ B)) - r (insert e A) + S.card + 2 by omega,pow_add]
  norm_num

private theorem sp_nonneg (hr : RankAxioms r) (A B : Finset E) :
    0 ≤ Spanning r A B ∧ (NoLoops r A B → 0 < Spanning r A B) := by
  induction B using Finset.induction_on generalizing A with
  | empty => simp [Spanning]
  | @insert e B he ih =>
    by_cases h : r A < r (insert e A)
    · rw [sp_regular hr h he]
      have hdel := ih A
      have hcon := ih (insert e A)
      constructor
      · split <;> omega
      intro hm
      split
      · exact add_pos_of_pos_of_nonneg
          (hdel.2 fun i hi ↦ hm i (mem_insert_of_mem hi)) hcon.1
      rename_i hn
      rw [zero_add]
      apply hcon.2
      intro i hi
      by_contra! hle
      have h₁ := hm i (mem_insert_of_mem hi)
      have h₂ := gain_le hr e A
      have h₃ : r (insert i A) ≤ r (insert i (insert e A)) :=
        hr.mono (insert_subset_insert _ (subset_insert _ _))
      have heq : r (insert e (insert i A)) = r (insert i A) := by
        rw [insert_comm]
        omega
      have sub : insert i A ⊆ A ∪ B :=
        insert_subset (mem_union_right _ hi) subset_union_left
      exact hn (by rw [union_insert,dependent_mono hr heq sub])
    have eq := le_antisymm (le_of_not_gt h) (hr.mono (subset_insert _ _))
    rw [sp_loop hr eq he]
    exact ⟨le_rfl,fun hf ↦ (h (hf e (mem_insert_self _ _))).elim⟩

theorem spanning_ne_iff (hr : RankAxioms r) (A B : Finset E) :
    Spanning r A B ≠ 0 ↔ NoLoops r A B := by
  refine ⟨fun h e he ↦ ?_,fun h ↦ ((sp_nonneg hr A B).2 h).ne'⟩
  by_contra! hle
  have eq := le_antisymm hle (hr.mono (subset_insert _ _))
  apply h
  have z := sp_loop hr eq (notMem_erase e B)
  rwa [insert_erase he] at z

end DegreeInvariants.Reciprocal

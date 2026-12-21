module

public import DegreeInvariants.DegreeDigit

/-!
# Labelled one-bit recovery for simple configurations

At t = 1 the test asks whether the degree equals one. At every t ≥ 2
it asks only whether the degree is congruent to one modulo t².
Minimal failures recover all circuits within the observed size range.
-/

@[expose] public section
namespace DegreeInvariants.Digits
open Genus Reconstruction Finset

variable {E : Type} [DecidableEq E] {r s : Finset E → ℕ} {A S : Finset E} {t : ℤ}

def pass (t : ℤ) (r : Finset E → ℕ) (S : Finset E) : Prop :=
  if t = 1 then degree t r S = 1 else (degree t r S - 1) % t^2 = 0

omit [DecidableEq E] in
theorem one_pass (t : ℤ) (h : degree t r S = 1) : pass t r S := by
  simp [pass,h]

theorem fail_one_short (hr : RankAxioms r) (ht : 0 < t) (h : simple r S)
    (hn : S.card = r S + 1) : ¬ pass t r S := by
  unfold pass
  split
  · rw [unique_iff hr ht h,Indep]
    omega
  rename_i hx
  have hx' : 1 < t := by omega
  rw [first_digit_mod hr ht.le h,hn]
  push_cast
  rw [add_sub_cancel_left,mul_one,Int.emod_eq_of_lt ht.le (by nlinarith)]
  omega

theorem all_pass (hr : RankAxioms r) (ht : 0 < t) (h : simple r S) :
    (∀ A ⊆ S, pass t r A) ↔ Indep r S := by
  refine ⟨?_,fun hi A ha ↦ one_pass t (independent_one hr t (indep_sub hr hi ha))⟩
  induction S using Finset.induction_on with
  | empty => exact fun _ ↦ hr.empty
  | @insert i B hi ih =>
    intro hp
    have ha := ih (h.sub (subset_insert _ _))
      (fun A hA ↦ hp _ (hA.trans (subset_insert _ _)))
    have hl := hr.mono (subset_insert i B)
    have hu := hr.size (insert i B)
    have hc := card_insert_of_notMem hi
    by_contra hn
    apply fail_one_short hr ht h _ (hp _ subset_rfl)
    unfold Indep at ha hn
    omega

theorem max_independent (hr : RankAxioms r) (S : Finset E) :
    ∃ A ⊆ S, Indep r A ∧ r A = r S := by
  classical
  let U := S.powerset.filter (Indep r)
  have he : (∅ : Finset E) ∈ U :=
    mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),hr.empty⟩
  obtain ⟨A,hA,hmax⟩ := U.exists_max_image card ⟨∅,he⟩
  obtain ⟨ha,hi⟩ := mem_filter.mp hA
  have hs := mem_powerset.mp ha
  refine ⟨A,hs,hi,le_antisymm (hr.mono hs) (rank_le_covered hr ?_)⟩
  intro e he
  by_cases hn : e ∈ A
  · rw [insert_eq_of_mem hn]
  by_contra hm
  have h₁ := hr.mono (subset_insert e A)
  have h₂ := hr.size (insert e A)
  have hc := card_insert_of_notMem hn
  have h' : insert e A ∈ U :=
    mem_filter.mpr ⟨mem_powerset.mpr (insert_subset he hs),by unfold Indep at *; omega⟩
  have := hmax _ h'
  omega

theorem same_rank_of_indep (hr : RankAxioms r) (hs : RankAxioms s)
    (h : ∀ A ⊆ S, Indep r A ↔ Indep s A) : r S = s S := by
  obtain ⟨A,ha,hi,he⟩ := max_independent hr S
  obtain ⟨B,hb,hj,hf⟩ := max_independent hs S
  rw [← he,hi,← (h A ha).mp hi]
  apply le_antisymm (hs.mono ha)
  rw [(h A ha).mp hi,← hi,he,← hf,hj,← (h B hb).mpr hj]
  exact hr.mono hb

omit [DecidableEq E] in
theorem degree_congr (t : ℤ) (h : ∀ A ⊆ S, r A = s A) :
    degree t r S = degree t s S := by
  unfold degree endpoints
  rw [h _ subset_rfl]
  refine sum_congr rfl fun A hA ↦ ?_
  rw [h _ (mem_powerset.mp hA)]

variable [Fintype E]

/-- This equivalence holds at every restriction level, also k = 0. -/
theorem test_hierarchy (hr : RankAxioms r) (hs : RankAxioms s)
    (h₁ : simple r univ) (h₂ : simple s univ) (ht : 0 < t) (k : ℕ) :
    (∀ S : Finset E, S.card ≤ k → (pass t r S ↔ pass t s S)) ↔
      (∀ S : Finset E, S.card ≤ k → r S = s S) := by
  constructor
  · intro h S hS
    apply same_rank_of_indep hr hs
    intro A hA
    rw [← all_pass hr ht (h₁.sub (subset_univ A)),← all_pass hs ht (h₂.sub (subset_univ A))]
    exact forall_congr' fun B ↦ forall_congr' fun hB ↦
      h _ ((card_le_card (hB.trans hA)).trans hS)
  intro h S hS
  unfold pass
  rw [degree_congr t (r := r) (s := s) (S := S)
    (fun A hA ↦ h A ((card_le_card hA).trans hS))]

end DegreeInvariants.Digits

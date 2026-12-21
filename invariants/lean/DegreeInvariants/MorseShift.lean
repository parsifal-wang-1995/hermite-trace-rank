module

public import DegreeInvariants.MorseClosure

/-!
# One more label

For two ordered loopless matroids, knowing the first point of each
closure through size k is equivalent to knowing every rank through
size k+1. The proof compares the earliest label of a minimal discrepancy.
-/

@[expose] public section
namespace DegreeInvariants.Morse
open Finset Genus Reciprocal

variable {E : Type} [LinearOrder E] {r s : Finset E → ℕ}
  {S T U : Finset E} {a b : E} {k : ℕ}

def RanksThrough (r s : Finset E → ℕ) (k : ℕ) :=
  ∀ A : Finset E, A.card ≤ k → r A = s A

def HitsThrough (r s : Finset E → ℕ) (k : ℕ) :=
  ∀ A : Finset E, A.card ≤ k → ∀ i, Hit r A i ↔ Hit s A i

theorem exchange (hr : RankAxioms r) (hl : Loopless r) (h : r (insert b S) = r S) :
    ∃ T, T ⊆ insert b S ∧ T.card ≤ S.card ∧ b ∈ T ∧ r T = r S := by
  have hg : r ∅ < r (insert b ∅) := by
    change r ∅ < r {b}
    rw [hr.empty,hl]
    decide
  obtain ⟨F,_,hf,he,hb,_,ht⟩ := largest hr (empty_subset S) hg
  have hle := (hr.mono (insert_subset_insert b hf)).trans_eq h
  have hn : F ⊂ S := ⟨hf,fun hs ↦ he.not_ge (hle.trans (hr.mono hs))⟩
  exact ⟨insert b F,insert_subset_insert b hf,
    by rw [card_insert_of_notMem hb]; exact card_lt_card hn,
    mem_insert_self _ _,le_antisymm hle (ht.trans he)⟩

private theorem lift_eq (hr : RankAxioms r) (ht : T ⊆ U) (he : r T = r U)
    (a : E) : r (insert a T) = r (insert a U) := by
  have h := hr.submodular U (insert a T)
  rw [union_insert,union_eq_left.mpr ht] at h
  have hb := hr.mono (subset_inter ht (subset_insert a T))
  exact le_antisymm (hr.mono (insert_subset_insert _ ht)) (by omega)

private theorem change_set (hr : RankAxioms r) (ht : T ⊆ insert b S)
    (he : r T = r S) (hb : r (insert b S) = r S) (a : E) :
    r (insert a S) = r (insert a T) :=
  (lift_eq hr (subset_insert b S) hb.symm a).trans
    (lift_eq hr ht (he.trans hb.symm) a).symm

private theorem recover_next (hr : RankAxioms r) (hl : Loopless r) (hs : RankAxioms s)
    (prev : RanksThrough r s k) (hc : HitsThrough r s k) (ha : a ∈ U) (hk : U.card ≤ k+1)
    (minimize : ∀ b, b < a → ∀ A : Finset E, A.card ≤ k+1 → b ∈ A → r A = s A) :
    r U = s U := by
  let T := U.erase a
  have hT : T.card ≤ k := by
    have := card_erase_lt_of_mem ha
    unfold T
    omega
  have eq := prev T hT
  have eqT : insert a T = U := insert_erase ha
  have bonus (A : Finset E) (h : A.card ≤ k) (i) : (insert i A).card ≤ k+1 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right h _)
  by_cases smaller : ∃ b, b < a ∧ r (insert b T) = r T
  · obtain ⟨b,hba,hb⟩ := smaller
    have hs' : s (insert b T) = s T :=
      (minimize b hba _ (bonus T hT b) (mem_insert_self _ _)).symm.trans (hb.trans eq)
    obtain ⟨A,hA,hkA,hbA,hAr⟩ := exchange hr hl hb
    have hAs := (prev A (hkA.trans hT)).symm.trans (hAr.trans eq)
    rw [← eqT,change_set hr hA hAr hb,change_set hs hA hAs hs']
    exact minimize b hba _ (bonus A (hkA.trans hT) a) (mem_insert_of_mem hbA)
  have noS (b) (h : b < a) : s (insert b T) ≠ s T := by
    intro he
    have e := minimize b h _ (bonus T hT b) (mem_insert_self _ _)
    exact smaller ⟨b,h,e.trans (he.trans eq.symm)⟩
  have er : Hit r T a ↔ r (insert a T) = r T := by
    refine ⟨?_,fun h ↦ ⟨_,le_rfl,h⟩⟩
    rintro ⟨b,hb,h⟩
    rcases hb.eq_or_lt with rfl|lt
    · exact h
    exact (smaller ⟨b,lt,h⟩).elim
  have es : Hit s T a ↔ s (insert a T) = s T := by
    refine ⟨?_,fun h ↦ ⟨_,le_rfl,h⟩⟩
    rintro ⟨b,hb,h⟩
    rcases hb.eq_or_lt with rfl|lt
    · exact h
    exact (noS b lt h).elim
  have h : r (insert a T) = r T ↔ s (insert a T) = s T :=
    er.symm.trans ((hc T hT a).trans es)
  have a₁ := gain_le hr a T
  have a₂ := gain_le hs a T
  have a₃ := hr.mono (subset_insert a T)
  have a₄ := hs.mono (subset_insert a T)
  rw [← eqT]
  omega

variable [Fintype E]

theorem recover_hits (hr : RankAxioms r) (hl : Loopless r) (hs : RankAxioms s)
    : ∀ k, HitsThrough r s k → RanksThrough r s (k+1) := by
  suffices step : ∀ k, RanksThrough r s k → HitsThrough r s k → RanksThrough r s (k+1) by
    intro k
    induction k with
    | zero =>
      intro h
      exact step 0 (fun A hA ↦ by rw [card_eq_zero.mp (show A.card = 0 by omega),hr.empty,hs.empty]) h
    | succ k ih =>
      intro h
      exact step _ (ih fun A hA ↦ h A (by omega)) h
  intro k prev h A hA
  by_contra neq
  let B := univ.filter fun i ↦ ∃ T : Finset E, T.card ≤ k+1 ∧ i ∈ T ∧ r T ≠ s T
  have hn : B.Nonempty := by
    have hp : A.Nonempty :=
      card_pos.mp (Nat.zero_lt_of_lt (lt_of_not_ge (fun hle ↦ neq (prev A hle))))
    obtain ⟨i,hi⟩ := hp
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,A,hA,hi,neq⟩⟩
  obtain ⟨_,U,hk,ha,ne⟩ := mem_filter.mp (min'_mem B hn)
  apply ne
  apply recover_next hr hl hs prev h ha hk
  intro b hb C hC hc
  by_contra hbad
  exact hb.not_ge (min'_le B b (mem_filter.mpr ⟨mem_univ _,C,hC,hc,hbad⟩))

omit [Fintype E] in
theorem ranks_to_hits (h : RanksThrough r s (k+1)) : HitsThrough r s k := by
  intro A ha i
  have he (j) := h (insert j A) ((card_insert_le _ _).trans (Nat.add_le_add_right ha _))
  simp only [Hit,he,h A (by omega)]

theorem shift (hr : RankAxioms r) (hl : Loopless r) (hs : RankAxioms s) (ht : Loopless s)
    (k : ℕ) :
    (∀ A : Finset E, A.card ≤ k → ∀ i, Below (sheets r univ) A i ↔
      Below (sheets s univ) A i) ↔ RanksThrough r s (k+1) := by
  simp only [threshold hr hl,threshold hs ht]
  exact ⟨recover_hits hr hl hs k,ranks_to_hits⟩

end DegreeInvariants.Morse

module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union

/-!
# Rado's independent-transversal theorem for a finite rank function

The input is the rank version of Hall's inequalities on all subsets
of positions, with repetitions allowed among the permitted sets.
At each step protect the largest tight subfamily of the remaining
positions. This avoids contracting the rank function explicitly.
-/

@[expose] public section
namespace DegreeInvariants.BranchQuotas
open Finset

variable {E I : Type*} [DecidableEq E]

structure Rank (r : Finset E → ℕ) : Prop where
  empty : r ∅ = 0
  size : ∀ A, r A ≤ A.card
  mono : Monotone r
  submod : ∀ A B, r (A ∪ B) + r (A ∩ B) ≤ r A + r B

variable {r : Finset E → ℕ} {P U V : Finset E} {x : E}

theorem Rank.small (hr : Rank r) (P : Finset E) (x : E) :
    r (insert x P) ≤ r P+1 := by
  have h := hr.submod P {x}
  rw [union_singleton] at h
  have hh := hr.size {x}
  rw [card_singleton] at hh
  omega

theorem Rank.smaller (hr : Rank r) (h : U ⊆ V) (hx : r V < r (insert x V)) :
    r U < r (insert x U) := by
  have hh := hr.submod V (insert x U)
  rw [union_insert,union_eq_left.mpr h] at hh
  have h' := hr.mono (show U ⊆ V ∩ insert x U from subset_inter h (subset_insert _ _))
  omega

theorem Rank.pick (hr : Rank r) (h : r P < r (P ∪ U)) :
    ∃ x ∈ U, r P < r (insert x P) := by
  induction U using Finset.induction_on with
  | empty => simp at h
  | @insert x S hx ih =>
    rw [union_insert] at h
    by_cases H : r P < r (P ∪ S)
    · obtain ⟨y,hy,hy'⟩ := ih H
      exact ⟨y,mem_insert_of_mem hy,hy'⟩
    exact ⟨x,mem_insert_self _ _,hr.smaller (V := P ∪ S) subset_union_left (by omega)⟩

variable [DecidableEq I] {A : I → Finset E} {S : Finset I}

def enough (r : Finset E → ℕ) (A : I → Finset E) (P : Finset E) (S : Finset I) : Prop :=
  ∀ T ⊆ S, r P + T.card ≤ r (P ∪ T.biUnion A)

omit [DecidableEq I] in
theorem coverage (P : Finset E) (A : I → Finset E) {B C : Finset I} (h : B ⊆ C) :
    P ∪ B.biUnion A ⊆ P ∪ C.biUnion A :=
  union_subset subset_union_left ((biUnion_subset_biUnion_of_subset_left A h).trans
    subset_union_right)

theorem largest (hr : Rank r) (h : enough r A P S) :
    ∃ B ⊆ S, r (P ∪ B.biUnion A) = r P+B.card ∧
      ∀ T ⊆ S, r (P ∪ T.biUnion A) = r P+T.card → T ⊆ B := by
  let H := S.powerset.filter (fun D ↦ r (P ∪ D.biUnion A) = r P+D.card)
  have hh : H.Nonempty := ⟨∅,by simp [H]⟩
  obtain ⟨B,hB,hm⟩ := H.exists_max_image card hh
  obtain ⟨hb,he⟩ := mem_filter.mp hB
  have hbs := mem_powerset.mp hb
  refine ⟨B,hbs,he,?_⟩
  intro T ht ht'
  have hit : P ∪ (B ∩ T).biUnion A ⊆ (P ∪ B.biUnion A) ∩ (P ∪ T.biUnion A) :=
    subset_inter (coverage P A inter_subset_left) (coverage P A inter_subset_right)
  have hi := (h _ (inter_subset_left.trans hbs)).trans (hr.mono hit)
  have hu := h _ (union_subset hbs ht)
  have h₁ := hr.submod (P ∪ B.biUnion A) (P ∪ T.biUnion A)
  have h₂ : (P ∪ B.biUnion A) ∪ (P ∪ T.biUnion A) = P ∪ (B ∪ T).biUnion A := by
    rw [union_biUnion]
    ext i
    simp only [mem_union]
    tauto
  rw [h₂] at h₁
  have hc := card_union_add_card_inter B T
  have hm' := hm (B ∪ T) (mem_filter.mpr
    ⟨mem_powerset.mpr (union_subset hbs ht),by omega⟩)
  exact union_eq_left.mp (eq_of_subset_of_card_le subset_union_left hm').symm

theorem step (hr : Rank r) {i : I} (hi : i ∉ S) (h : enough r A P (insert i S)) :
    ∃ x ∈ A i, r (insert x P) = r P+1 ∧ enough r A (insert x P) S := by
  obtain ⟨B,hb,he,hmax⟩ := largest hr (show enough r A P S from
    fun T ht ↦ h T (ht.trans (subset_insert _ _)))
  have hu := h (insert i B) (insert_subset_insert i hb)
  rw [card_insert_of_notMem (fun e ↦ hi (hb e)),biUnion_insert,← union_assoc,
    union_right_comm P (A i)] at hu
  obtain ⟨x,hx,hrise⟩ := hr.pick (show r (P ∪ B.biUnion A) < r (P ∪ B.biUnion A ∪ A i)
    by omega)
  have hh := hr.smaller (U := P) subset_union_left hrise
  have h1 := hr.small P x
  refine ⟨x,hx,by omega,?_⟩
  intro T ht
  rw [insert_union]
  have hlo := h T (ht.trans (subset_insert _ _))
  rcases hlo.eq_or_lt with eq|lt
  · have := hr.smaller (coverage P A (hmax T ht eq.symm)) hrise
    omega
  have := hr.mono (subset_insert x (P ∪ T.biUnion A))
  omega

theorem extend [Nonempty E] (hr : Rank r) (h : enough r A P S) :
    ∃ f : I → E, (∀ i ∈ S, f i ∈ A i) ∧ r (P ∪ S.image f) = r P+S.card := by
  induction S using Finset.induction_on generalizing P with
  | empty =>
    obtain ⟨e⟩ := ‹Nonempty E›
    exact ⟨fun _ ↦ e,by simp⟩
  | @insert i S hi ih =>
    obtain ⟨x,hx,he,ht⟩ := step hr hi h
    obtain ⟨f,hf,hr'⟩ := ih ht
    let g := fun j ↦ if j = i then x else f j
    have hs (j : I) (hj : j ∈ S) : g j = f j :=
      ite_eq_right (fun hji : j = i ↦ hi (hji ▸ hj))
    refine ⟨g,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with hji|hj'
      · subst j
        simpa [g] using hx
      rw [hs j hj']
      exact hf j hj'
    rw [image_insert,show g i = x by simp [g],image_congr (show Set.EqOn g f S from
      fun j hj ↦ hs j hj),union_insert,← insert_union,hr',he,card_insert_of_notMem hi]
    omega

/-- Finite Rado theorem. Each member of S denotes one required position.
For quotas, repeat the allowed set of a block once per position. -/
theorem rado [Nonempty E] (hr : Rank r) (h : ∀ T ⊆ S, T.card ≤ r (T.biUnion A)) :
    ∃ f : I → E, (∀ i ∈ S, f i ∈ A i) ∧ Set.InjOn f S ∧ r (S.image f) = S.card := by
  have he : enough r A ∅ S := by simpa only [enough,hr.empty,empty_union,zero_add] using h
  obtain ⟨f,hf,hr'⟩ := extend hr he
  rw [hr.empty,empty_union,zero_add] at hr'
  exact ⟨f,hf,card_image_iff.mp (le_antisymm card_image_le
    (hr'.symm.trans_le (hr.size _))),hr'⟩

end DegreeInvariants.BranchQuotas

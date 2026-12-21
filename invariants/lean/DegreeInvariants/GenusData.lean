module

public import DegreeInvariants.Pencils

/-!
# The genus Tutte data of Miezaki, Oura, Sakuma and Shinohara

Each input slot, unordered pair intersection, and unordered pair union
has an independent pair of variables in the Whitney polynomial.
Here the data are stored as sizes and ranks in those indexed slots.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Genus
open Finset

abbrev Edge (I : Type) [Fintype I] :=
  ↥((univ : Finset I).powersetCard 2)

abbrev Slot (I : Type) [Fintype I] := I ⊕ (Bool × Edge I)
abbrev Profile (I : Type) [Fintype I] := Slot I → ℕ × ℕ

variable {I P L : Type} [Fintype I] {d : ℕ}

theorem edge_count (I : Type) [Fintype I] :
    Fintype.card (Edge I) = (Fintype.card I).choose 2 := by
  simp [Edge]

theorem edge_size (e : Edge I) : e.val.card = 2 :=
  (mem_powersetCard.mp e.property).2

theorem edge_pair [DecidableEq I] (e : Edge I) : ∃ i j, i ≠ j ∧ e.val = {i,j} :=
  card_eq_two.mp (edge_size e)

def edge [DecidableEq I] (i j : I) (h : i ≠ j) : Edge I :=
  ⟨{i,j},mem_powersetCard.mpr ⟨subset_univ _,by simp [h]⟩⟩

variable [DecidableEq P] [Fintype P]

open Classical in
def both (A : I → Finset P) (e : Edge I) : Finset P :=
  univ.filter fun x => ∀ i ∈ e.val, x ∈ A i

def either (A : I → Finset P) (e : Edge I) : Finset P :=
  e.val.biUnion A

theorem both_pair [DecidableEq I] (A : I → Finset P) {e : Edge I} {i j : I}
    (h : e.val = {i,j}) : both A e = A i ∩ A j := by
  classical
  ext x
  simp [both,h]

omit [Fintype P] in
theorem either_pair [DecidableEq I] (A : I → Finset P) {e : Edge I} {i j : I}
    (h : e.val = {i,j}) : either A e = A i ∪ A j := by
  ext x
  simp [either,h]

theorem both_subset (A : I → Finset P) {e : Edge I} {i : I} (h : i ∈ e.val) :
    both A e ⊆ A i := by
  intro x hx
  have hx' : ∀ j ∈ e.val, x ∈ A j := by simpa [both] using hx
  exact hx' i h

omit [Fintype P] in
theorem subset_either (A : I → Finset P) {e : Edge I} {i : I} (h : i ∈ e.val) :
    A i ⊆ either A e :=
  fun _ hx => mem_biUnion.mpr ⟨i,h,hx⟩

def query (A : I → Finset P) : Slot I → Finset P
  | .inl i => A i
  | .inr (false,e) => both A e
  | .inr (true,e) => either A e

def data (r : Finset P → ℕ) (A : I → Finset P) : Profile I :=
  fun s => ((query A s).card, r (query A s))

variable [DecidableEq I]

/-- The coefficient table. Each slot is indexed, even when the subsets
or their size and rank pairs happen to coincide. -/
def freq (r : Finset P → ℕ) (v : Profile I) : ℕ :=
  (univ.filter (fun A : I → Finset P => data r A = v)).card

def TableEq (I : Type) [Fintype I] [DecidableEq I] (r r' : Finset P → ℕ) : Prop :=
  ∀ v : Profile I, freq r v = freq r' v

def triples (A : I → Finset P) : Finset (Finset P) :=
  (univ.image (query A)).filter (fun S => S.card = 3)

omit [DecidableEq I] in
theorem mem_triples {A : I → Finset P} {S : Finset P} :
    S ∈ triples A ↔ (∃ i, query A i = S) ∧ S.card = 3 := by
  simp [triples]

omit [DecidableEq I] in
def pairChoice (A : I → Finset P) (e : Edge I) : Finset P :=
  if (both A e).card = 3 then both A e else either A e

theorem triples_le (A : I → Finset P) :
    (triples A).card ≤ (univ.filter fun i => (A i).card = 3).card +
      (Fintype.card I).choose 2 := by
  let s := univ.filter fun i => (A i).card = 3
  have sub : triples A ⊆ s.image A ∪ univ.image (pairChoice A) := by
    intro B hb
    obtain ⟨⟨pos,rfl⟩,hc⟩ := mem_triples.mp hb
    rcases pos with i|⟨b,e⟩
    · exact mem_union_left _ (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hc⟩,rfl⟩)
    apply mem_union_right
    refine mem_image.mpr ⟨e,mem_univ _,?_⟩
    cases b
    · exact ite_eq_left hc
    change (if (both A e).card = 3 then both A e else either A e) = either A e
    split
    · rename_i h
      obtain ⟨i,j,_,he⟩ := edge_pair e
      apply eq_of_subset_of_card_le
      · rw [both_pair A he,either_pair A he]
        exact inter_subset_left.trans subset_union_left
      · exact (show (either A e).card = 3 from hc).trans_le h.ge
    rfl
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add card_image_le (card_image_le.trans_eq ((card_univ).trans (edge_count I)))))

theorem triples_lt (A : I → Finset P) (h : 2 ≤ Fintype.card I) :
    (triples A).card < (Fintype.card I + 1).choose 2 := by
  have c : (Fintype.card I + 1).choose 2 =
      Fintype.card I + (Fintype.card I).choose 2 := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
  rw [c]
  by_cases all : ∀ i, (A i).card = 3
  · have sub : triples A ⊆ univ.image A := by
      intro B hb
      obtain ⟨⟨pos,rfl⟩,hc⟩ := mem_triples.mp hb
      rcases pos with i|⟨b,e⟩
      · exact mem_image.mpr ⟨i,mem_univ _,rfl⟩
      obtain ⟨i,hi⟩ := card_pos.mp ((edge_size e).symm ▸ (by decide : 0 < 2))
      refine mem_image.mpr ⟨i,mem_univ _,?_⟩
      cases b
      · exact (eq_of_subset_of_card_le (both_subset A hi) ((all i).trans_le hc.ge)).symm
      exact eq_of_subset_of_card_le (subset_either A hi) (hc.trans_le (all i).ge)
    have pos := Nat.choose_pos h
    exact ((card_le_card sub).trans card_image_le).trans_lt (by rw [card_univ]; omega)
  obtain ⟨i,hi⟩ := not_forall.mp all
  have ht := card_lt_card (filter_ssubset.mpr
    (show ∃ j ∈ univ, ¬ (A j).card = 3 from ⟨i,mem_univ _,hi⟩))
  rw [card_univ] at ht
  exact (triples_le A).trans_lt (Nat.add_lt_add_right ht _)

end DegreeInvariants.Genus

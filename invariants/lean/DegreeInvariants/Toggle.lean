module

public import DegreeInvariants.GenusData

/-!
# An unused candidate label gives a rank-preserving involution

The choice of a missing label is made on the *potential* triples.
The visible label set is preserved by every block flip, even a flip
that does not preserve ranks.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Genus
open Finset

variable {L I : Type} [DecidableEq L] {d : ℕ}

def toggle (e : L) (F : Finset L) := if e ∈ F then F.erase e else insert e F

@[simp] theorem toggle_twice (e : L) (F : Finset L) : toggle e (toggle e F) = F := by
  by_cases he : e ∈ F <;> simp [toggle,he]

theorem mem_toggle {e l : L} (h : l ≠ e) (F : Finset L) :
    l ∈ toggle e F ↔ l ∈ F := by
  by_cases he : e ∈ F <;> simp [toggle,he,h]

theorem parity_toggle (e : L) (F : Finset L) :
    parity (toggle e F) = !parity F := by
  unfold parity
  by_cases he : e ∈ F
  · rw [toggle,ite_eq_left he,card_erase_of_mem he]
    have h := card_pos.mpr (show F.Nonempty from ⟨e,he⟩)
    apply Bool.eq_iff_iff.mpr
    simp
    omega
  rw [toggle,ite_eq_right he,card_insert_of_notMem he]
  apply Bool.eq_iff_iff.mpr
  simp
  omega

def turn (e : L) (p : Ground L d) : Ground L d := (toggle e p.1,p.2)

@[simp] theorem turn_twice (e : L) (p : Ground L d) : turn e (turn e p) = p := by
  simp [turn]

theorem turn_injective (e : L) : Function.Injective (turn (d := d) e) :=
  Function.LeftInverse.injective (g := turn e) (turn_twice e)

def move (e : L) (S : Finset (Ground L d)) := S.image (turn e)

@[simp] theorem move_twice (e : L) (S : Finset (Ground L d)) : move e (move e S) = S := by
  simp [move,image_image,Function.comp_def]

@[simp] theorem move_card (e : L) (S : Finset (Ground L d)) :
    (move e S).card = S.card := card_image_of_injective _ (turn_injective e)

@[simp] theorem move_line (e l : L) (F : Finset L) :
    move e (line d F l) = line d (toggle e F) l := by
  simp [line,center,tip,move,turn]

theorem move_rank {S : Finset (Ground L d)} {e : L} (hn : ∀ F, S ≠ line d F e)
    (s : Bool) : rank (!s) (move e S) = rank s S := by
  by_cases he : ∃ F l, S = line d F l
  · obtain ⟨F,l,rfl⟩ := he
    have hl : l ≠ e := fun h => hn F (by rw [h])
    rw [move_line]
    classical
    have hnot (u v : Bool) : ((!u) = (!v)) ↔ u = v := by cases u <;> cases v <;> decide
    simp only [rank,hit_line,parity_toggle,hnot,mem_toggle hl,line_card]
  have h1 : ¬ Hit s S := by rintro ⟨F,l,_,_,eq⟩; exact he ⟨F,l,eq⟩
  have h2 : ¬ Hit (!s) (move e S) := by
    rintro ⟨F,l,_,_,eq⟩
    apply he
    exact ⟨toggle e F,l,by rw [← move_line,← eq,move_twice]⟩
  rw [rank_of_miss h1,rank_of_miss h2,move_card]

variable [Fintype I] [Fintype L]

abbrev Inputs (I L : Type) (d : ℕ) := I → Finset (Ground L d)

def moveAll (e : L) (A : Inputs I L d) : Inputs I L d := fun i => move e (A i)

theorem query_move (A : Inputs I L d) (e : L) (i : Slot I) :
    query (moveAll e A) i = move e (query A i) := by
  classical
  rcases i with j|⟨b,p⟩
  · rfl
  obtain ⟨i,j,_,hp⟩ := edge_pair p
  cases b
  · simp only [query,both_pair _ hp,moveAll,move,image_inter _ _ (turn_injective e)]
  simp only [query,either_pair _ hp,moveAll,move,image_union]

open Classical in
def visible (A : Inputs I L d) := univ.filter fun e => ∃ F, line d F e ∈ triples A

theorem mem_visible {A : Inputs I L d} {e : L} :
    e ∈ visible A ↔ ∃ F i, query A i = line d F e := by
  classical
  simp [visible,mem_triples]

theorem visible_le (A : Inputs I L d) : (visible A).card ≤ (triples A).card := by
  classical
  have ex (e : L) : ∃ F, e ∈ visible A → line d F e ∈ triples A := by
    by_cases h : e ∈ visible A
    · obtain ⟨F,i,he⟩ := mem_visible.mp h
      exact ⟨F,fun _ => mem_triples.mpr ⟨⟨i,he⟩,line_card _ _ _⟩⟩
    exact ⟨∅,fun h' => (h h').elim⟩
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice ex
  exact card_le_card_of_injOn (fun e => line d (f e) e) (fun _ h => hf _ h)
    (fun _ _ _ _ h => (line_eq h).2)

theorem visible_move (e : L) (A : Inputs I L d) : visible (moveAll e A) = visible A := by
  ext l
  rw [mem_visible,mem_visible]
  constructor
  · rintro ⟨F,i,he⟩
    rw [query_move] at he
    exact ⟨toggle e F,i,by rw [← move_line,← he,move_twice]⟩
  · rintro ⟨F,i,he⟩
    exact ⟨toggle e F,i,by rw [query_move,he,move_line]⟩

def missing (S : Finset L) (h : S ≠ univ) : L :=
  Classical.choose (exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ S,h⟩))

omit [DecidableEq L] in
theorem missing_spec (S : Finset L) (h : S ≠ univ) : missing S h ∉ S :=
  (Classical.choose_spec
    (exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ S,h⟩))).2

def flip (A : Inputs I L d) : Inputs I L d :=
  if h : visible A = univ then A else moveAll (missing (visible A) h) A

theorem visible_flip (A : Inputs I L d) : visible (flip A) = visible A := by
  unfold flip
  split
  · rfl
  exact visible_move _ _

@[simp] theorem flip_flip (A : Inputs I L d) : flip (flip A) = A := by
  unfold flip
  by_cases h : visible A = univ
  · simp [h]
  simp only [dite_eq_right h,visible_move]
  funext i
  exact move_twice _ _

theorem flip_injective : Function.Injective (flip (I := I) (L := L) (d := d)) :=
  Function.LeftInverse.injective (g := flip) flip_flip

theorem flip_data (A : Inputs I L d) (h : visible A ≠ univ) (s : Bool) :
    data (rank (!s)) (flip A) = data (rank s) A := by
  rw [flip,dite_eq_right h]
  let e := missing (visible A) h
  funext i
  have miss : ∀ F, query A i ≠ line d F e := fun F he =>
    missing_spec _ h (mem_visible.mpr ⟨F,i,he⟩)
  simp only [data,query_move,move_card]
  exact congrArg (fun a => ((query A i).card,a)) (move_rank miss s)

variable [DecidableEq I]

theorem lower_genus (d : ℕ)
    (ht : (Fintype.card I + 1).choose 2 ≤ Fintype.card L) (hl : 2 ≤ Fintype.card L) :
    TableEq I (rank (L := L) (d := d) false) (rank true) := by
  have miss (A : Inputs I L d) : visible A ≠ univ := by
    have hlt : (triples A).card < Fintype.card L := by
      by_cases h : 2 ≤ Fintype.card I
      · exact (triples_lt A h).trans_le ht
      have he := (triples_le A).trans (Nat.add_le_add_right (card_le_univ _) _)
      rw [Nat.choose_eq_zero_of_lt (by omega : Fintype.card I < 2)] at he
      omega
    exact fun e => (visible_le A).trans_lt hlt |>.ne (e ▸ card_univ)
  intro v
  apply le_antisymm
  · refine card_le_card_of_injOn flip ?_ flip_injective.injOn
    intro A ha
    exact mem_filter.mpr ⟨mem_univ _,(flip_data A (miss A) false).trans (mem_filter.mp ha).2⟩
  · refine card_le_card_of_injOn flip ?_ flip_injective.injOn
    intro A ha
    exact mem_filter.mpr ⟨mem_univ _,(flip_data A (miss A) true).trans (mem_filter.mp ha).2⟩

end DegreeInvariants.Genus

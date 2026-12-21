module

public import DegreeInvariants.IncidentLines
public import Mathlib.Data.Fintype.Perm

/-!
# The extra data type at the upper genus

A complete tuple realizes every candidate label in some observed slot.
First cancel all incomplete tuples by the involution. Then parametrize
the remaining data type by permutations of the labels.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Genus
open Finset

variable {I L : Type} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L] {d : ℕ}

def fiber (L : Type) [Fintype L] [DecidableEq L] (d : ℕ) (s : Bool) (v : Profile I) :=
  univ.filter fun A : Inputs I L d => data (rank s) A = v

def complete (L : Type) [Fintype L] [DecidableEq L] (d : ℕ) (s : Bool) (v : Profile I) :=
  (fiber L d s v).filter fun A => visible A = univ

def partialFiber (L : Type) [Fintype L] [DecidableEq L] (d : ℕ) (s : Bool) (v : Profile I) :=
  (fiber L d s v).filter fun A => ¬visible A = univ

@[simp] theorem mem_complete {s : Bool} {v : Profile I} {A : Inputs I L d} :
    A ∈ complete L d s v ↔ data (rank s) A = v ∧ visible A = univ := by
  simp [complete,fiber]

@[simp] theorem mem_partial {s : Bool} {v : Profile I} {A : Inputs I L d} :
    A ∈ partialFiber L d s v ↔ data (rank s) A = v ∧ visible A ≠ univ := by
  simp [partialFiber,fiber]

theorem partial_equal (L : Type) [Fintype L] [DecidableEq L] (d : ℕ) (v : Profile I) :
    (partialFiber L d false v).card = (partialFiber L d true v).card := by
  have le (s : Bool) : (partialFiber L d s v).card ≤ (partialFiber L d (!s) v).card := by
    refine card_le_card_of_injOn flip ?_ flip_injective.injOn
    intro A ha
    obtain ⟨hA,hn⟩ := mem_partial.mp ha
    exact mem_partial.mpr ⟨(flip_data A hn s).trans hA,by rw [visible_flip]; exact hn⟩
  exact le_antisymm (le false) (le true)

theorem split_count (L : Type) [Fintype L] [DecidableEq L] (d : ℕ) (s : Bool)
    (v : Profile I) :
    (complete L d s v).card + (partialFiber L d s v).card =
      freq (rank (L := L) (d := d) s) v :=
  card_filter_add_card_filter_not (s := fiber L d s v) _

theorem gap_of_complete (L : Type) [Fintype L] [DecidableEq L] (d : ℕ)
    (v : Profile I) {m : ℕ} (n0 : (complete L d false v).card = m)
    (n1 : complete L d true v = ∅) :
    freq (rank (L := L) (d := d) false) v = freq (rank (L := L) (d := d) true) v + m := by
  rw [← split_count,← split_count,n0,n1,card_empty,zero_add,partial_equal,Nat.add_comm]

def target (I : Type) [Fintype I] : Profile I
  | .inl _ => (2*(Fintype.card I - 1) + 1,3)
  | .inr (false,_) => (3,2)
  | .inr (true,_) => (4*(Fintype.card I - 1) - 1,3)

def star (d : ℕ) (a : Equiv.Perm (Edge I)) : Inputs I (Edge I) d := fun i =>
  insert (center d ∅) (tips d (fun _ => ∅) a i)

theorem star_size (a : Equiv.Perm (Edge I)) (i : I) :
    (star d a i).card = 2*(Fintype.card I - 1) + 1 := by
  rw [star,card_insert_of_notMem (no_center _),tips_card _ a.injective]

theorem star_both (a : Equiv.Perm (Edge I)) (e : Edge I) :
    both (star d a) e = line d ∅ (a e) := by
  obtain ⟨i,j,ne,hij⟩ := edge_pair e
  rw [both_pair _ hij]
  ext x
  constructor
  · intro h
    obtain ⟨hi,hj⟩ := mem_inter.mp h
    rcases mem_insert.mp hi with hc|hi
    · rw [hc]; simp
    rcases mem_insert.mp hj with hc|hj
    · rw [hc]; simp
    obtain ⟨u,hu,b,rfl⟩ := mem_tips.mp hi
    obtain ⟨v,hv,c,hc⟩ := mem_tips.mp hj
    have ev : v = u := by
      simp only [tip,Prod.mk.injEq,Option.some.injEq,Sum.inl.injEq] at hc
      exact a.injective hc.2.1
    subst v
    have he : e = u := by
      apply Subtype.ext
      apply eq_of_subset_of_card_le
      · rw [hij]
        exact insert_subset hu (singleton_subset_iff.mpr hv)
      rw [edge_size,edge_size]
    rw [he]
    simp
  · intro h
    have hm (l : I) (hl : l ∈ e.val) : x ∈ star d a l := by
      simp only [line,mem_insert,mem_singleton] at h
      rcases h with rfl|rfl|rfl
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_tips.mpr ⟨e,hl,false,rfl⟩)
      · exact mem_insert_of_mem (mem_tips.mpr ⟨e,hl,true,rfl⟩)
    exact mem_inter.mpr ⟨hm i (by simp [hij]),hm j (by simp [hij])⟩

theorem star_complete (h : 3 ≤ Fintype.card I) (a : Equiv.Perm (Edge I)) :
    star d a ∈ complete (Edge I) d false (target I) := by
  apply mem_complete.mpr
  constructor
  · funext pos
    rcases pos with i|⟨b,e⟩
    · change ((star d a i).card,rank false (star d a i)) = _
      have gt : 3 < (star d a i).card := by rw [star_size]; omega
      rw [rank_of_size false gt.ne',min_eq_right gt.le,star_size]
      rfl
    cases b
    · change ((both (star d a) e).card,rank false (both (star d a) e)) = _
      rw [star_both,line_card,rank_of_hit (hit_line.mpr
        ⟨by simp [parity], notMem_empty _⟩)]
      rfl
    obtain ⟨i,j,_,he⟩ := edge_pair e
    have card : (either (star d a) e).card = 4*(Fintype.card I - 1) - 1 := by
      have eq := card_union_add_card_inter (star d a i) (star d a j)
      rw [← both_pair _ he,← either_pair _ he,star_both,line_card,star_size,star_size] at eq
      omega
    have gt : 3 < (either (star d a) e).card := by omega
    change ((either (star d a) e).card,rank false (either (star d a) e)) = _
    rw [rank_of_size false gt.ne',min_eq_right gt.le,card]
    rfl
  · apply eq_univ_of_forall
    intro l
    obtain ⟨e,rfl⟩ := a.surjective l
    exact mem_visible.mpr ⟨∅, .inr (false,e),star_both a e⟩

theorem star_injective (d : ℕ) : Function.Injective (star (I := I) d) := by
  intro a b he
  apply Equiv.ext
  intro e
  have eq := congrArg (fun A => both A e) he
  rw [star_both,star_both] at eq
  exact (line_eq eq).2

end DegreeInvariants.Genus

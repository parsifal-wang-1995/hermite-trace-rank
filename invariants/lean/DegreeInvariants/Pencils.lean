module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# A pair of rank-three matroids built from pencils of three-point lines

A block is indexed by its set of missing labels. The bit s selects a parity.
Each candidate consists of a center and the two private points of a label.
The spare points serve only to vary the size. All rank axioms are verified
on finite subsets, directly from the incidence rule.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Genus
open Finset

abbrev Ground (L : Type) (d : ℕ) := Finset L × Option ((L × Bool) ⊕ Fin d)

variable {L : Type} {d : ℕ}

def center (d : ℕ) (F : Finset L) : Ground L d := (F,none)
def tip (d : ℕ) (F : Finset L) (e : L) (b : Bool) : Ground L d :=
  (F,some (.inl (e,b)))

def parity (F : Finset L) : Bool := decide (F.card % 2 = 1)

variable [DecidableEq L]

def line (d : ℕ) (F : Finset L) (e : L) : Finset (Ground L d) :=
  {center d F,tip d F e false,tip d F e true}

def Hit (s : Bool) (A : Finset (Ground L d)) : Prop :=
  ∃ F e, parity F = s ∧ e ∉ F ∧ A = line d F e

open Classical in
def rank (s : Bool) (A : Finset (Ground L d)) : ℕ :=
  if Hit s A then 2 else min A.card 3

variable {s : Bool} {F G : Finset L} {e l : L} {A B : Finset (Ground L d)}

@[simp] theorem line_card (d : ℕ) (F : Finset L) (e : L) : (line d F e).card = 3 := by
  simp [line,center,tip]

theorem Hit.card (h : Hit s A) : A.card = 3 := by
  obtain ⟨F,e,_,_,rfl⟩ := h
  exact line_card _ _ _

theorem rank_of_hit (h : Hit s A) : rank s A = 2 := by
  classical
  rw [rank,ite_eq_left h]

theorem rank_of_miss (h : ¬ Hit s A) : rank s A = min A.card 3 := by
  classical
  rw [rank,ite_eq_right h]

theorem rank_of_size (s : Bool) (h : A.card ≠ 3) : rank s A = min A.card 3 :=
  rank_of_miss (fun hh => h hh.card)

theorem hit_iff_rank (h : A.card = 3) : Hit s A ↔ rank s A = 2 := by
  refine ⟨rank_of_hit, fun e => ?_⟩
  by_contra hm
  rw [rank_of_miss hm,h] at e
  contradiction

@[simp] theorem center_mem : center d F ∈ line d G l ↔ F = G := by
  simp [line,center,tip]

@[simp] theorem tip_mem (b : Bool) : tip d F e b ∈ line d G l ↔ F = G ∧ e = l := by
  cases b <;> simp [line,center,tip]

theorem line_eq (h : line d F e = line d G l) : F = G ∧ e = l := by
  apply (tip_mem (d := d) false).mp
  rw [← h]
  simp

@[simp] theorem hit_line : Hit s (line d F e) ↔ parity F = s ∧ e ∉ F := by
  constructor
  · rintro ⟨G,l,hg,hl,he⟩
    obtain ⟨rfl,rfl⟩ := line_eq he
    exact ⟨hg,hl⟩
  exact fun h => ⟨F,e,h.1,h.2,rfl⟩

theorem line_through {p : Ground L d} (h : p ∈ line d F e) : p.1 = F := by
  simp only [line,mem_insert,mem_singleton] at h
  rcases h with rfl|rfl|rfl <;> rfl

theorem shared_point {p : Ground L d} (h : p ∈ line d F e)
    (h' : p ∈ line d G l) (ne : line d F e ≠ line d G l) : p = center d F := by
  simp only [line,mem_insert,mem_singleton] at h
  rcases h with rfl|rfl|rfl
  · rfl
  · obtain ⟨rfl,rfl⟩ := (tip_mem false).mp h'
    exact (ne rfl).elim
  · obtain ⟨rfl,rfl⟩ := (tip_mem true).mp h'
    exact (ne rfl).elim

theorem hit_inter (ha : Hit s A) (hb : Hit s B) (ne : A ≠ B) :
    (A ∩ B).card ≤ 1 := by
  obtain ⟨F,e,_,_,rfl⟩ := ha
  obtain ⟨G,l,_,_,rfl⟩ := hb
  apply card_le_one.mpr
  intro x hx y hy
  exact (shared_point (mem_inter.mp hx).1 (mem_inter.mp hx).2 ne).trans
    (shared_point (mem_inter.mp hy).1 (mem_inter.mp hy).2 ne).symm

/-- Finite rank axioms, equivalent to the independent-set definition. -/
structure RankAxioms {α : Type} [DecidableEq α] (r : Finset α → ℕ) : Prop where
  empty : r ∅ = 0
  size : ∀ A, r A ≤ A.card
  mono : Monotone r
  submodular : ∀ A B, r (A ∪ B) + r (A ∩ B) ≤ r A + r B

theorem rank_bounds (s : Bool) (A : Finset (Ground L d)) :
    min A.card 2 ≤ rank s A ∧ rank s A ≤ min A.card 3 := by
  by_cases h : Hit s A
  · rw [rank_of_hit h,h.card]; decide
  rw [rank_of_miss h]
  omega

theorem rank_mono (s : Bool) : Monotone (rank (L := L) (d := d) s) := by
  intro A B ha
  rcases (card_le_card ha).eq_or_lt with he|he
  · rw [eq_of_subset_of_card_le ha he.ge]
  have h1 := rank_bounds s A
  have h2 := rank_bounds s B
  by_cases hb : B.card = 3
  · omega
  rw [rank_of_size s hb]
  omega

theorem rank_axioms (s : Bool) : RankAxioms (rank (L := L) (d := d) s) := by
  refine ⟨by rw [rank_of_size s (by simp)]; simp,fun A => (rank_bounds s A).2.trans (min_le_left _ _),
    rank_mono s,?_⟩
  intro A B
  by_cases ha : A ⊆ B
  · rw [union_eq_right.mpr ha,inter_eq_left.mpr ha,Nat.add_comm]
  by_cases hb : B ⊆ A
  · rw [union_eq_left.mpr hb,inter_eq_right.mpr hb]
  have h₁ : (A ∩ B).card < A.card :=
    card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_left,fun e =>
      ha (e ▸ inter_subset_right)⟩)
  have h₂ : (A ∩ B).card < B.card :=
    card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_right,fun e =>
      hb (e ▸ inter_subset_left)⟩)
  have h3 := rank_bounds s (A ∪ B)
  have h4 := rank_bounds s (A ∩ B)
  have h5 := card_union_add_card_inter A B
  by_cases hA : Hit s A
  · rw [rank_of_hit hA]
    have eA := hA.card
    by_cases hB : Hit s B
    · rw [rank_of_hit hB]
      have hh := hit_inter hA hB (fun e => ha e.le)
      omega
    rw [rank_of_miss hB]
    omega
  rw [rank_of_miss hA]
  by_cases hB : Hit s B
  · rw [rank_of_hit hB]
    have eB := hB.card
    omega
  rw [rank_of_miss hB]
  omega

omit [DecidableEq L] in
theorem ground_card [Fintype L] (d : ℕ) :
    Fintype.card (Ground L d) = 2^(Fintype.card L) * (1 + 2*Fintype.card L + d) := by
  simp [Ground,Fintype.card_finset,Fintype.card_prod,Fintype.card_sum,Fintype.card_option]
  ring

theorem full_rank [Fintype L] (hn : 2 ≤ Fintype.card L) (s : Bool) (d : ℕ) :
    rank (L := L) (d := d) s univ = 3 := by
  have h : 3 < (univ : Finset (Ground L d)).card := by
    rw [card_univ,ground_card]
    have hp := Nat.one_le_two_pow (n := Fintype.card L)
    exact lt_of_lt_of_le (by omega : 3 < 1 + 2*Fintype.card L + d)
      (Nat.le_mul_of_pos_left _ hp)
  rw [rank_of_size s (ne_of_gt h),min_eq_right h.le]

end DegreeInvariants.Genus

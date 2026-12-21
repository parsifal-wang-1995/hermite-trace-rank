module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Int.Basic
public import Mathlib.Order.Monotone.Basic

/-!
# Inverting a triangle of sorted pair profiles

For each pair, subtract a known shift from both endpoint lists, one
index at a time. The two residual lists are sorted and only their
merged multiset is observed. The shifts can vary from edge to edge.
A first strict discrepancy at one endpoint forces an opposite strict
discrepancy at the other endpoint. This proves uniqueness along an
odd cycle, in particular on a triangle.
-/

@[expose] public section
namespace DegreeInvariants.PairProfiles
open Finset

variable {m n l : ℕ}

def Earlier (a b : Fin m → ℤ) : Prop :=
  ∃ k, a k < b k ∧ ∀ i, i < k → a i = b i

def initial (a : Fin m → ℤ) (t : ℤ) := univ.filter fun i ↦ a i ≤ t

def shift (a f : Fin m → ℤ) := fun i ↦ a i-f i

variable {a a' : Fin m → ℤ} {b b' : Fin n → ℤ} {c c' : Fin l → ℤ}

theorem compare (h : a ≠ a') : Earlier a a' ∨ Earlier a' a := by
  let D := univ.filter (fun i ↦ a i ≠ a' i)
  have hd : D.Nonempty := by
    by_contra he
    apply h
    funext i
    by_contra hi
    exact he ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  let k := D.min' hd
  have hk := (mem_filter.mp (min'_mem _ hd)).2
  have hh (i : Fin m) (hi : i < k) : a i = a' i := by
    by_contra he
    exact hi.not_ge (min'_le _ i (mem_filter.mpr ⟨mem_univ _,he⟩))
  rcases lt_or_gt_of_ne hk with e|e
  · exact Or.inl ⟨k,e,hh⟩
  · exact Or.inr ⟨k,e,fun i h ↦ (hh i h).symm⟩

theorem Earlier.asymm (h : Earlier a a') (g : Earlier a' a) : False := by
  obtain ⟨i,hi,h₁⟩ := h
  obtain ⟨j,hj,h₂⟩ := g
  rcases lt_trichotomy i j with e|e|e
  · exact hi.ne (h₂ i e).symm
  · subst i
    exact hi.not_ge hj.le
  · exact hj.ne (h₁ j e).symm

theorem shifted (f : Fin m → ℤ) : Earlier (shift a f) (shift a' f) ↔ Earlier a a' := by
  unfold Earlier shift
  constructor <;> rintro ⟨k,h,t⟩ <;> exact ⟨k,by omega,fun i hi ↦ by
    have := t i hi
    omega⟩

theorem earlier_counts (h : Earlier a a') (hs : Monotone a') :
    ∃ t, (initial a' t).card < (initial a t).card ∧
      ∀ s ≤ t, (initial a' s).card ≤ (initial a s).card := by
  obtain ⟨k,hk,first⟩ := h
  have le (s) (e : s ≤ a k) : initial a' s ⊆ initial a s := by
    intro i hi
    have ht := mem_filter.mp hi
    have hl : i < k := lt_of_not_ge (fun h ↦
      hk.not_ge ((hs h).trans (ht.2.trans e)))
    exact mem_filter.mpr ⟨mem_univ _,(first i hl).trans_le ht.2⟩
  refine ⟨a k,card_lt_card ⟨le _ le_rfl,?_⟩,fun s e ↦ card_le_card (le s e)⟩
  intro back
  have h' := back (show k ∈ initial a (a k) from mem_filter.mpr ⟨mem_univ _,le_rfl⟩)
  exact hk.not_ge (mem_filter.mp h').2

def Merge (a a' : Fin m → ℤ) (b b' : Fin n → ℤ) :=
  ∀ t, (initial a t).card+(initial b t).card =
       (initial a' t).card+(initial b' t).card

/-- The common initial increments and the same sorted merge are the
only inputs to the combinatorial three-branch inverse. -/
def Related (a a' : Fin m → ℤ) (b b' : Fin n → ℤ) :=
  ∃ f g, Monotone (shift a f) ∧ Monotone (shift a' f) ∧
         Monotone (shift b g) ∧ Monotone (shift b' g) ∧
         Merge (shift a f) (shift a' f) (shift b g) (shift b' g)

theorem Related.reverse (h : Related a a' b b') : Related a' a b' b := by
  obtain ⟨f,g,h₁,h₂,h₃,h₄,e⟩ := h
  exact ⟨f,g,h₂,h₁,h₄,h₃,fun t ↦ (e t).symm⟩

theorem Related.swap (h : Related a a' b b') : Related b b' a a' := by
  obtain ⟨f,g,h₁,h₂,h₃,h₄,e⟩ := h
  exact ⟨g,f,h₃,h₄,h₁,h₂,fun t ↦ by have := e t; omega⟩

theorem Related.opposite (h : Related a a' b b') (ha : Earlier a a') : Earlier b' b := by
  obtain ⟨f,g,_,sa,_,sb,e⟩ := h
  obtain ⟨t,h₁,h₂⟩ := earlier_counts ((shifted f).mpr ha) sa
  have hb : b ≠ b' := by
    intro H
    subst b'
    have := e t
    omega
  rcases compare hb with he|he
  · obtain ⟨u,h₃,h₄⟩ := earlier_counts ((shifted g).mpr he) sb
    rcases le_total t u with e'|e'
    · have := h₄ t e'
      have := e t
      omega
    · have := h₂ u e'
      have := e u
      omega
  exact he

theorem pair_anchor (h : Related a a' b b') (ha : a = a') : b = b' := by
  by_contra he
  rcases compare he with e|e
  · obtain ⟨i,hi,_⟩ := h.swap.opposite e
    rw [ha] at hi
    exact hi.false
  obtain ⟨i,hi,_⟩ := h.swap.reverse.opposite e
  rw [ha] at hi
  exact hi.false

theorem triangle (p : Related a a' b b') (q : Related a a' c c')
    (r : Related b b' c c') : a = a' ∧ b = b' ∧ c = c' := by
  have h : a = a' := by
    by_contra he
    rcases compare he with e|e
    · exact (q.opposite e).asymm (r.reverse.opposite (p.opposite e))
    exact (q.reverse.opposite e).asymm (r.opposite (p.reverse.opposite e))
  exact ⟨h,pair_anchor p h,pair_anchor q h⟩

end DegreeInvariants.PairProfiles

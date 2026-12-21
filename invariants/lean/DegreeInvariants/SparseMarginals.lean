module

public import DegreeInvariants.GenusData
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Joint marginals and reconstruction

A nonzero signed measure with vanishing marginals through order k
requires at least 2^(k+1) distinct tables. This works for arbitrary
finite supports, with no finiteness assumption on the index or value
types. The joint observations are lists of index/value constraints.
-/

@[expose] public section
namespace DegreeInvariants.Marginal
open Finset

variable {I A : Type*}
abbrev Table (I A : Type*) := I → A

def Hit (f : Table I A) (q : List (I × A)) : Prop :=
  ∀ p ∈ q, f p.1 = p.2

open Classical in
def Vanish (X : Finset (Table I A)) (w : Table I A → ℤ) (k : ℕ) : Prop :=
  ∀ q, q.length ≤ k → ∑ f ∈ X with Hit f q, w f = 0

variable {X : Finset (Table I A)} {w : Table I A → ℤ} {k : ℕ}

theorem two_points (h : Vanish X w k) (hne : X.Nonempty)
    (hs : ∀ f ∈ X, w f ≠ 0) : ∃ f ∈ X, ∃ g ∈ X, f ≠ g := by
  classical
  obtain ⟨f,hf⟩ := hne
  by_contra! hh
  have he : X = {f} := by
    ext g
    rw [mem_singleton]
    exact ⟨fun hg ↦ hh g hg f hf, fun e ↦ e ▸ hf⟩
  have hz := h [] (Nat.zero_le _)
  rw [he] at hz
  exact hs f hf (by simpa [Hit] using hz)

open Classical in
theorem slice (h : Vanish X w (k+1)) (i : I) (a : A) :
    Vanish (X.filter fun f ↦ f i = a) w k := by
  intro q hq
  have he := h ((i,a)::q) (Nat.succ_le_succ hq)
  have hs (f : Table I A) : Hit f ((i,a)::q) ↔ f i = a ∧ Hit f q := by simp [Hit]
  rw [filter_filter]
  simpa only [hs] using he

theorem support_bound (h : Vanish X w k) (hne : X.Nonempty)
    (hs : ∀ f ∈ X, w f ≠ 0) : 2^(k+1) ≤ X.card := by
  classical
  induction k generalizing X with
  | zero =>
    obtain ⟨f,hf,g,hg,hfg⟩ := two_points h hne hs
    exact one_lt_card.mpr ⟨f,hf,g,hg,hfg⟩
  | succ k ih =>
    obtain ⟨f,hf,g,hg,hfg⟩ := two_points h hne hs
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hfg
    let S := X.filter fun x ↦ x i = f i
    let T := X.filter fun x ↦ x i = g i
    have h₁ : 2^(k+1) ≤ S.card := ih (slice h i (f i))
      ⟨f,mem_filter.mpr ⟨hf,rfl⟩⟩ fun _ hx ↦ hs _ (mem_filter.mp hx).1
    have h₂ : 2^(k+1) ≤ T.card := ih (slice h i (g i))
      ⟨g,mem_filter.mpr ⟨hg,rfl⟩⟩ fun _ hx ↦ hs _ (mem_filter.mp hx).1
    have hd : Disjoint S T := disjoint_left.mpr fun x hx hy ↦
      hi ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)
    have hsub : S ∪ T ⊆ X := union_subset (filter_subset _ _) (filter_subset _ _)
    rw [pow_succ,mul_two]
    exact (Nat.add_le_add h₁ h₂).trans
      ((card_union_of_disjoint hd).ge.trans (card_le_card hsub))

open Classical in
theorem recover (X : Finset (Table I A)) (u v : Table I A → ℤ)
    (bound : X.card ≤ 2^k)
    (h : ∀ q, q.length ≤ k →
      ∑ f ∈ X with Hit f q, u f = ∑ f ∈ X with Hit f q, v f) :
    ∀ f ∈ X, u f = v f := by
  let S := X.filter fun f ↦ u f ≠ v f
  have hz : Vanish S (fun f ↦ u f - v f) k := by
    intro q hq
    have hsub : (S.filter fun f ↦ Hit f q) ⊆ X.filter fun f ↦ Hit f q := by
      exact filter_subset_filter _ (filter_subset _ _)
    apply Eq.trans (sum_subset hsub ?_)
    · rw [sum_sub_distrib,h q hq, sub_self]
    intro f hf hn
    have he := mem_filter.mp hf
    simp only [S,mem_filter,he.1,he.2,true_and,and_true,ne_eq,not_not] at hn
    exact sub_eq_zero.mpr hn
  intro f hf
  by_contra hn
  have hlow := support_bound hz ⟨f,mem_filter.mpr ⟨hf,hn⟩⟩
    (fun _ hx ↦ sub_ne_zero.mpr (mem_filter.mp hx).2)
  have hhigh : S.card ≤ 2^k := (card_le_card (filter_subset (fun f ↦ u f ≠ v f) X)).trans bound
  have hpos := Nat.one_le_two_pow (n := k)
  rw [pow_succ] at hlow
  omega

end DegreeInvariants.Marginal

module

public import DegreeInvariants.DualRanks
public import Mathlib.Data.Nat.Sqrt

/-!
# Parallel classes outside a basis

One representative of each nonloop class gives distinct basis
extensions for all its singletons and pairs.
-/

@[expose] public section
namespace DegreeInvariants.Reconstruction
open Genus Reciprocal Finset

variable {E I : Type} [DecidableEq E] {r : Finset E → ℕ}
    {X D : Finset E} {x y z : E}

theorem one_of_ne_zero (hr : RankAxioms r) (h : r {x} ≠ 0) : r {x} = 1 := by
  have hi := hr.size {x}
  rw [card_singleton] at hi
  omega

theorem dependent_pair (hr : RankAxioms r) (hx : r {x} = 1) (h : r {x,y} ≠ 2) :
    r {x,y} = 1 := by
  have hl := hr.mono (show {x} ⊆ ({x,y} : Finset E) by simp)
  have hu := hr.size {x,y}
  have hle := card_insert_le x {y}
  rw [card_singleton] at hle
  omega

theorem pair_trans (hr : RankAxioms r) (hx : r {x} = 1) (hy : r {y} = 1)
    (hxy : r {x,y} = 1) (hyz : r {y,z} = 1) : r {x,z} = 1 := by
  have h := dependent_mono hr (hxy.trans hy.symm)
    (show {y} ⊆ ({y,z} : Finset E) by simp)
  have hl := hr.mono (show {x} ⊆ ({x,z} : Finset E) by simp)
  have hu := hr.mono (show {x,z} ⊆ insert x ({y,z} : Finset E) by simp)
  omega

/-- All loops are placed together, even if there are none. -/
structure Division (r : Finset E → ℕ) (D : Finset E) (P : Option I → Finset E) : Prop where
  cover : ∀ x, x ∈ D ↔ ∃ i, x ∈ P i
  unique : ∀ {i j x}, x ∈ P i → x ∈ P j → i = j
  zero : ∀ x, x ∈ P none ↔ r {x} = 0
  one : ∀ i, r (P (some i)) = 1

variable [Fintype E]

structure Reps (r : Finset E → ℕ) (X D : Finset E) : Prop where
  out : D ⊆ Xᶜ
  nonloop : ∀ x ∈ D, r {x} = 1
  diff : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → r {x,y} = 2

theorem maximal_reps (hr : RankAxioms r) (X : Finset E) :
    ∃ D, Reps r X D ∧ ∀ x ∈ Xᶜ, r {x} = 1 → ∃ i ∈ D, r {x,i} = 1 := by
  classical
  let T := univ.filter fun D ↦ Reps r X D
  have ht : (∅ : Finset E) ∈ T := mem_filter.mpr
    ⟨mem_univ _,by constructor <;> simp⟩
  obtain ⟨D,hD,hmax⟩ := T.exists_max_image card ⟨∅,ht⟩
  have h := (mem_filter.mp hD).2
  refine ⟨D,h,?_⟩
  intro x ho hx
  by_contra! hnone
  have he : x ∉ D := fun h' ↦ hnone x h' (by simpa using hx)
  have h₂ (y : E) (hy : y ∈ D) : r {x,y} = 2 := by
    by_contra hn
    exact hnone y hy (dependent_pair hr hx hn)
  have hi : insert x D ∈ T := by
    refine mem_filter.mpr ⟨mem_univ _,insert_subset ho h.out,?_,?_⟩
    · intro y hy
      rcases mem_insert.mp hy with rfl|hd
      · exact hx
      exact h.nonloop y hd
    intro a ha b hb hab
    rcases mem_insert.mp ha with rfl|h₁ <;> rcases mem_insert.mp hb with rfl|h₃
    · contradiction
    · exact h₂ _ h₃
    · rw [pair_comm]; exact h₂ _ h₁
    exact h.diff a h₁ b h₃ hab
  have := hmax _ hi
  rw [card_insert_of_notMem he] at this
  omega

theorem Basis.outside_loops (hr : RankAxioms r) (hx : Basis r X) (h : r {x} = 0) :
    x ∈ Xᶜ := by
  apply mem_compl.mpr
  intro he
  have hi := indep_sub hr hx.indep (singleton_subset_iff.mpr he)
  simp [Indep,h] at hi

theorem division_exists (hr : RankAxioms r) (hx : Basis r X) (hd : Reps r X D)
    (hs : ∀ x ∈ Xᶜ, r {x} = 1 → ∃ i ∈ D, r {x,i} = 1) :
    ∃ P : Option (↥D) → Finset E, Division r Xᶜ P := by
  let P : Option (↥D) → Finset E
    | none => univ.filter fun x ↦ r {x} = 0
    | some i => Xᶜ.filter fun x ↦ r {x} = 1 ∧ r {x,i.val} = 1
  refine ⟨P,?_,?_,?_,?_⟩
  · intro x
    constructor
    · intro h
      by_cases he : r {x} = 0
      · exact ⟨none,by simp [P,he]⟩
      have h₁ := one_of_ne_zero hr he
      obtain ⟨i,hi,he⟩ := hs x h h₁
      exact ⟨some ⟨i,hi⟩,mem_filter.mpr ⟨h,h₁,he⟩⟩
    rintro ⟨_|i,hi⟩
    · exact Basis.outside_loops hr hx (mem_filter.mp hi).2
    exact (mem_filter.mp hi).1
  · rintro (_|a) (_|b) x h₁ h₂
    · rfl
    · have he : r {x} = 0 := (mem_filter.mp h₁).2
      have hf : r {x} = 1 := (mem_filter.mp h₂).2.1
      omega
    · have he : r {x} = 0 := (mem_filter.mp h₂).2
      have hf : r {x} = 1 := (mem_filter.mp h₁).2.1
      omega
    obtain ⟨hx,hy⟩ := (mem_filter.mp h₁).2
    have he : r {a.val,b.val} = 1 := pair_trans hr (hd.nonloop a.val a.property) hx
      (by rw [pair_comm]; exact hy) (mem_filter.mp h₂).2.2
    by_contra hn
    have hne : a.val ≠ b.val := fun h ↦ hn (congrArg some (Subtype.ext h))
    have := hd.diff _ a.property _ b.property hne
    omega
  · intro x
    simp [P]
  intro i
  have hi := hd.nonloop _ i.property
  have hm : i.val ∈ P (some i) :=
    mem_filter.mpr ⟨hd.out i.property, hi,by simpa using hi⟩
  apply le_antisymm
  · rw [← hi]
    exact rank_le_covered hr (fun _ h ↦ ((mem_filter.mp h).2.2).trans hi.symm)
  exact hi.symm.trans_le (hr.mono (singleton_subset_iff.mpr hm))

theorem reps_bound (hr : RankAxioms r) (hx : Basis r X) (hd : Reps r X D) :
    D.card ≤ Nat.sqrt (2 * (bases r).card) := by
  let T := D.powersetCard 1 ∪ D.powersetCard 2
  have hsub : T ⊆ (bases r).image (fun Y ↦ Y \ X) := by
    intro S hS
    have he : S ⊆ D ∧ (S.card = 1 ∨ S.card = 2) := by
      unfold T at hS
      simp only [mem_union,mem_powersetCard] at hS
      tauto
    have hi : Indep r S := by
      unfold Indep
      rcases he.2 with h|h
      · obtain ⟨e,rfl⟩ := card_eq_one.mp h
        simpa using hd.nonloop _ (he.1 (mem_singleton_self e))
      obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp h
      rw [h]
      exact hd.diff _ (he.1 (by simp)) _ (he.1 (by simp)) hxy
    obtain ⟨Y,hy⟩ := exchange_code hr hx hi (he.1.trans hd.out)
    exact mem_image.mpr ⟨_,Y.property,hy⟩
  have dis : Disjoint (D.powersetCard 1) (D.powersetCard 2) := by
    apply disjoint_left.mpr
    intro S h₁ h₂
    have := (mem_powersetCard.mp h₁).2
    have := (mem_powersetCard.mp h₂).2
    omega
  have h := (card_le_card hsub).trans card_image_le
  unfold T at h
  rw [card_union_of_disjoint dis, card_powersetCard,card_powersetCard,
    Nat.choose_one_right,Nat.choose_two_right] at h
  apply Nat.le_sqrt.mpr
  by_cases e : D.card = 0
  · simp [e]
  rw [Nat.mul_sub,Nat.mul_one] at h
  omega

end DegreeInvariants.Reconstruction

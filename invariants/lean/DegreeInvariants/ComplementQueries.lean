module

public import DegreeInvariants.ComplementaryOrders

/-!
# Counting restriction queries when the conductor is supplied

One representative of each pair of complementary nontrivial
restrictions is necessary. A transcript on one reference input has
to distinguish all alternatives which agree off one such pair.
-/

@[expose] public section
namespace DegreeInvariants.Conductor.Queries
open Finset

variable {E : Type*} [Fintype E] [DecidableEq E]

def representatives (i : E) :=
  ((univ.erase i).powerset).filter (fun A ↦ 2 ≤ A.card ∧ A.card + 2 ≤ Fintype.card E)

def cost (n : ℕ) := 2^(n-1)-n-1

theorem count (i : E) (hn : 3 ≤ Fintype.card E) :
    (representatives i).card = cost (Fintype.card E) := by
  let V := univ.erase i
  have hv : V.card = Fintype.card E-1 := by
    simp [V,card_erase_of_mem]
  let P := fun A : Finset E ↦ 2 ≤ A.card ∧ A.card+2 ≤ Fintype.card E
  have d : Disjoint (V.powersetCard 0) (V.powersetCard 1) := by
    apply disjoint_left.mpr
    intro a ha hb
    have := (mem_powersetCard.mp ha).2
    have := (mem_powersetCard.mp hb).2
    omega
  have u : V ∉ V.powersetCard 0 ∪ V.powersetCard 1 := by
    simp only [mem_union,mem_powersetCard]
    omega
  have h₁ : V.powerset.filter (fun A ↦ ¬ P A) =
      insert V (V.powersetCard 0 ∪ V.powersetCard 1) := by
    ext A
    simp only [mem_filter,mem_powerset,mem_insert,mem_union,mem_powersetCard,P]
    constructor
    · rintro ⟨h,h'⟩
      have := card_le_card h
      by_cases big : 2 ≤ A.card
      · exact Or.inl (eq_of_subset_of_card_le h (by omega))
      right
      by_cases he : A.card = 0
      · exact Or.inl ⟨h,he⟩
      exact Or.inr ⟨h,by omega⟩
    · rintro (rfl|⟨h,h'⟩|⟨h,h'⟩)
      · exact ⟨Subset.rfl,by omega⟩
      · exact ⟨h,by omega⟩
      · exact ⟨h,by omega⟩
  have hh := card_filter_add_card_filter_not (s := V.powerset) P
  rw [h₁,card_insert_of_notMem u,card_union_of_disjoint d,card_powersetCard,
    card_powersetCard,Nat.choose_zero_right,Nat.choose_one_right,card_powerset,hv] at hh
  change (V.powerset.filter P).card = _
  unfold cost
  omega

def orient (i : E) (S : Finset E) := if i ∈ S then Sᶜ else S

theorem cover (i : E) (S : Finset E) (hs : 2 ≤ S.card) (ht : 2 ≤ Sᶜ.card) :
    orient i S ∈ representatives i := by
  have hn := card_compl S
  have hu := card_le_univ S
  unfold orient
  split
  · rename_i hi
    exact mem_filter.mpr ⟨mem_powerset.mpr (subset_erase.mpr
      ⟨subset_univ _,fun h ↦ mem_compl.mp h hi⟩),ht,by omega⟩
  · rename_i hi
    exact mem_filter.mpr ⟨mem_powerset.mpr (subset_erase.mpr
      ⟨subset_univ _,hi⟩),hs,by omega⟩

theorem lower_bound {Y : Type*} (i : E) (hn : 3 ≤ Fintype.card E)
    (base : Finset E → Y) (other : Finset E → Finset E → Y)
    (hidden : ∀ A ∈ representatives i, ∀ S, S ≠ A → S ≠ Aᶜ → base S = other A S)
    (Q : Finset (Finset E))
    (detect : ∀ A ∈ representatives i, ∃ S ∈ Q, base S ≠ other A S) :
    cost (Fintype.card E) ≤ Q.card := by
  rw [← count i hn]
  have h : representatives i ⊆ Q.image (orient i) := by
    intro A ha
    have hi := (subset_erase.mp (mem_powerset.mp (mem_filter.mp ha).1)).2
    obtain ⟨S,hs,hne⟩ := detect A ha
    refine mem_image.mpr ⟨S,hs,?_⟩
    by_cases H : S = A
    · rw [H,orient,ite_eq_right hi]
    have hc : S = Aᶜ := by
      by_contra he
      exact hne (hidden A ha S H he)
    rw [hc,orient,ite_eq_left (mem_compl.mpr hi),compl_compl]
  exact (card_le_card h).trans card_image_le

theorem sufficient {f g : Finset E → ℤ} {b : E → ℤ}
    (hf : Reciprocal f b) (hg : Reciprocal g b)
    (hs : ∀ S : Finset E, S.card ≤ 1 → f S = g S)
    (i : E) (h : ∀ A ∈ representatives i, f A = g A) : f = g := by
  have hu : f univ = g univ := by linarith [hf.total,hg.total]
  funext S
  have eq : f S = g S ∨ f Sᶜ = g Sᶜ := by
    by_cases H : S.card ≤ 1
    · exact Or.inl (hs S H)
    by_cases K : Sᶜ.card ≤ 1
    · exact Or.inr (hs Sᶜ K)
    have hh := h _ (cover i S (by omega) (by omega))
    unfold orient at hh
    split at hh
    · exact Or.inr hh
    · exact Or.inl hh
  rcases eq with h'|h'
  · exact h'
  linarith [hf.dual S,hg.dual S]

end DegreeInvariants.Conductor.Queries

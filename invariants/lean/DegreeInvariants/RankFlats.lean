module

public import DegreeInvariants.Pencils

/-!
# Recovering a finite rank function from its flats

All hypotheses use the same finite rank axioms as the genus polynomials.
-/

@[expose] public section
namespace DegreeInvariants.Reciprocal
open Finset Genus

variable {E : Type} [DecidableEq E] {r r' : Finset E → ℕ} {A B : Finset E} {e : E}

def Flat (r : Finset E → ℕ) (F : Finset E) : Prop :=
  ∀ e, e ∉ F → r F < r (insert e F)

def Loopless (r : Finset E → ℕ) : Prop := ∀ e, r {e} = 1

theorem gain_le (hr : RankAxioms r) (e : E) (A : Finset E) :
    r (insert e A) ≤ r A + 1 := by
  have h := hr.submodular A {e}
  rw [union_singleton] at h
  have hl := hr.size {e}
  rw [card_singleton] at hl
  omega

theorem dependent_mono (hr : RankAxioms r) (h : r (insert e A) = r A)
    (hle : A ⊆ B) : r (insert e B) = r B := by
  have hs := hr.submodular B (insert e A)
  rw [union_insert,union_eq_left.mpr hle,h] at hs
  have hl := hr.mono (show A ⊆ B ∩ insert e A from
    subset_inter hle (subset_insert _ _))
  exact le_antisymm (by omega) (hr.mono (subset_insert _ _))

variable [Fintype E]

theorem some_flat (hr : RankAxioms r) (A : Finset E) :
    ∃ F, A ⊆ F ∧ r F = r A ∧ Flat r F := by
  let T := univ.filter fun B ↦ A ⊆ B ∧ r B = r A
  have hne : T.Nonempty := ⟨A, mem_filter.mpr ⟨mem_univ _,subset_rfl,rfl⟩⟩
  obtain ⟨F,hF,hmax⟩ := T.exists_max_image card hne
  obtain ⟨_,ha,he⟩ := mem_filter.mp hF
  refine ⟨F,ha,he,?_⟩
  intro e he'
  by_contra! h
  have hi : insert e F ∈ T := mem_filter.mpr ⟨mem_univ _,ha.trans (subset_insert _ _),
    (le_antisymm h (hr.mono (subset_insert _ _))).trans he⟩
  have hl := hmax _ hi
  rw [card_insert_of_notMem he'] at hl
  omega

theorem gain_iff (hr : RankAxioms r) (A : Finset E) (e : E) :
    r (insert e A) = r A ↔ ∀ F, Flat r F → A ⊆ F → e ∈ F := by
  constructor
  · intro h F hf ha
    by_contra he
    exact (hf e he).ne' (dependent_mono hr h ha)
  intro h
  obtain ⟨F,ha,he,hf⟩ := some_flat hr A
  exact le_antisymm ((hr.mono (insert_subset (h F hf ha) ha)).trans_eq he)
    (hr.mono (subset_insert _ _))

theorem flats_determine (hr : RankAxioms r) (hs : RankAxioms r')
    (h : ∀ F, Flat r F ↔ Flat r' F) : r = r' := by
  funext A
  induction A using Finset.induction_on with
  | empty => exact hr.empty.trans hs.empty.symm
  | @insert e A he ih =>
    have heq : r (insert e A) = r A ↔ r' (insert e A) = r' A := by
      simp_rw [gain_iff hr, gain_iff hs, h]
    have h₁ := gain_le hr e A
    have h₂ := gain_le hs e A
    have h₃ := hr.mono (subset_insert e A)
    have h₄ := hs.mono (subset_insert e A)
    omega

end DegreeInvariants.Reciprocal

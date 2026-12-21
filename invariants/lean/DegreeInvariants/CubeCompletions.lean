module

public import DegreeInvariants.CubeRectangles

/-!
# Counting the possible third corners for a fixed pair

Count ordered completions at the level of third vertices. A rectangle
is counted twice, so the arithmetic uses no division by two.
-/

@[expose] public section
namespace DegreeInvariants.Collision
open Finset
open scoped symmDiff

variable {I : Type} [DecidableEq I] [Fintype I] {A B : Finset I}

def smaller (A : Finset I) := (A.powerset.erase ∅).erase A
def outer (A : Finset I) := Aᶜ.powerset.erase ∅
def larger (A : Finset I) := (univ.filter fun B ↦ A ⊆ B).erase A

omit [Fintype I] in
theorem sm_iff : B ∈ smaller A ↔ B ≠ A ∧ B.Nonempty ∧ B ⊆ A := by
  simp only [smaller,mem_erase,mem_powerset,ne_empty_iff_nonempty]

theorem out_iff : B ∈ outer A ↔ B.Nonempty ∧ Disjoint A B := by
  simp only [outer,mem_erase,mem_powerset,ne_empty_iff_nonempty,
    subset_compl_iff_disjoint_right,disjoint_comm]

theorem lg_iff : B ∈ larger A ↔ B ≠ A ∧ A ⊆ B := by
  simp [larger]

theorem corners (ha : A.Nonempty) :
    B ∈ (smaller A ∪ outer A) ∪ larger A ↔ Fits A B := by
  simp only [mem_union,sm_iff,out_iff,lg_iff]
  constructor
  · rintro ((⟨hne,hb,h⟩|⟨hb,h⟩)|⟨hne,h⟩)
    · exact ⟨ha,hb,Ne.symm hne,Or.inr (Or.inr h)⟩
    · obtain ⟨i,hi⟩ := ha
      exact ⟨⟨i,hi⟩,hb,fun e ↦ disjoint_left.mp h hi (e ▸ hi), Or.inl h⟩
    exact ⟨ha,ha.mono h,Ne.symm hne,Or.inr (Or.inl h)⟩
  rintro ⟨_,hb,hne,h|h|h⟩
  · exact Or.inl (Or.inr ⟨hb,h⟩)
  · exact Or.inr ⟨Ne.symm hne,h⟩
  exact Or.inl (Or.inl ⟨Ne.symm hne,hb,h⟩)

theorem disjoint_sm : Disjoint (smaller A) (outer A) := by
  refine disjoint_left.mpr ?_
  intro B hs ho
  obtain ⟨_,⟨i,hi⟩,h⟩ := sm_iff.mp hs
  exact disjoint_left.mp (out_iff.mp ho).2 (h hi) hi

theorem disjoint_lg (ha : A.Nonempty) : Disjoint (smaller A ∪ outer A) (larger A) := by
  rw [disjoint_union_left]
  refine ⟨disjoint_left.mpr ?_,disjoint_left.mpr ?_⟩
  · intro B hs hl
    obtain ⟨hne,_,h⟩ := sm_iff.mp hs
    exact hne (Subset.antisymm h (lg_iff.mp hl).2)
  intro B ho hl
  obtain ⟨i,hi⟩ := ha
  exact disjoint_left.mp (out_iff.mp ho).2 hi ((lg_iff.mp hl).2 hi)

theorem large_count (A : Finset I) : (larger A).card+1 = 2^(Aᶜ.card) := by
  have eq : (larger A).card = (Aᶜ.powerset.erase Aᶜ).card := by
    apply card_bij (fun B _ ↦ Bᶜ)
    · intro B h
      simpa only [mem_erase,mem_powerset,ne_eq,compl_inj_iff,compl_subset_compl] using
        (lg_iff.mp h)
    · exact fun _ _ _ _ h ↦ compl_injective h
    intro B h
    refine ⟨Bᶜ,lg_iff.mpr ?_,compl_compl _⟩
    obtain ⟨hne,h⟩ := mem_erase.mp h
    have hs := mem_powerset.mp h
    exact ⟨fun eq ↦ hne (by rw [← eq,compl_compl]),
      compl_subset_compl.mp (by rw [compl_compl]; exact hs)⟩
  rw [eq,card_erase_add_one (mem_powerset.mpr subset_rfl),card_powerset]

theorem count (ha : A.Nonempty) :
    ((smaller A ∪ outer A) ∪ larger A).card+4 =
      2^A.card+2^(Fintype.card I+1-A.card) := by
  have hm : A ∈ A.powerset.erase ∅ :=
    mem_erase.mpr ⟨ne_empty_iff_nonempty.mpr ha,mem_powerset.mpr subset_rfl⟩
  have c₁ : (smaller A).card+1 = (A.powerset.erase ∅).card := card_erase_add_one hm
  have c₂ : (A.powerset.erase ∅).card+1 = 2^A.card := by
    rw [card_erase_add_one (mem_powerset.mpr (empty_subset _)),card_powerset]
  have c₃ : (outer A).card+1 = 2^(Aᶜ.card) := by
    rw [outer,card_erase_add_one (mem_powerset.mpr (empty_subset _)),card_powerset]
  have c₄ := large_count A
  have hsize : Fintype.card I + 1 - A.card = Aᶜ.card + 1 := by
    rw [card_compl]
    have := card_le_univ A
    omega
  rw [card_union_of_disjoint (disjoint_lg ha),card_union_of_disjoint disjoint_sm,hsize,pow_succ]
  omega

end DegreeInvariants.Collision

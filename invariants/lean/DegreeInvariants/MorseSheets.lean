module

public import DegreeInvariants.MorseBeta
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# The multiset of leader maps

A term of the recursion first removes the block carrying the smallest
remaining label. A proper subflat F occurs with the beta multiplicity
of the contraction. Each map remembers the leader of every block.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Morse
open Finset Genus Reciprocal

variable {E : Type} [LinearOrder E] {r : Finset E → ℕ} {U S F : Finset E}
  {e : E} {p : E → E}

def join (e : E) (F : Finset E) (p : E → E) (i : E) : E := if i ∈ F then p i else e

def sheets (r : Finset E → ℕ) (U : Finset E) : Multiset (E → E) :=
  if h : U.Nonempty then
    let e := U.min' h
    ∑ F ∈ (U.erase e).powerset, if _hf : F ⊆ U.erase e then
      mass r U F • (sheets r F).map (join e F) else 0
  else {id}
termination_by U.card
decreasing_by
  exact (card_le_card _hf).trans_lt (card_erase_lt_of_mem (min'_mem _ _))

@[simp] theorem sheets_empty (r : Finset E → ℕ) : sheets r ∅ = {id} := by
  rw [sheets,dite_eq_right Finset.not_nonempty_empty]

theorem sheets_rec (r : Finset E → ℕ) (hu : U.Nonempty) :
    sheets r U =
      ∑ F ∈ (U.erase (U.min' hu)).powerset,
        mass r U F • (sheets r F).map (join (U.min' hu) F) := by
  rw [sheets,dite_eq_left hu]
  exact sum_congr rfl fun F hF ↦ dite_eq_left (mem_powerset.mp hF)

theorem member (hu : U.Nonempty) :
    p ∈ sheets r U ↔ ∃ F, F ⊆ U ∧ U.min' hu ∉ F ∧ mass r U F ≠ 0 ∧
      ∃ a ∈ sheets r F, join (U.min' hu) F a = p := by
  rw [sheets_rec _ hu]
  simp only [Multiset.mem_sum,mem_powerset,subset_erase,Multiset.mem_nsmul,
    Multiset.mem_map,and_assoc]

theorem leader (hp : p ∈ sheets r U) : ∀ i ∈ U, p i ∈ U ∧ p i ≤ i := by
  induction U using Finset.strongInductionOn generalizing p
  · rename_i U ih
    intro i hi
    obtain ⟨F,hf,hn,_,a,ha,rfl⟩ := (member ⟨i,hi⟩).mp hp
    have he := min'_mem U (show U.Nonempty from ⟨i,hi⟩)
    have hs : F ⊂ U := ⟨hf,fun h ↦ hn (h he)⟩
    by_cases hin : i ∈ F
    · rw [join,ite_eq_left hin]
      have h := ih _ hs ha i hin
      exact ⟨hf h.1,h.2⟩
    rw [join,ite_eq_right hin]
    exact ⟨he,min'_le _ _ hi⟩

def levels (S : Finset E) (p : E → E) := (S.image p).card

theorem image_join (he : e ∉ F) (hp : p ∈ sheets r F) (S : Finset E) :
    levels S (join e F p) = levels (S ∩ F) p + if S ⊆ F then 0 else 1 := by
  by_cases hs : S ⊆ F
  · rw [inter_eq_left.mpr hs,ite_eq_left hs,Nat.add_zero,levels,levels]
    exact congrArg card (image_congr (fun i hi ↦ ite_eq_left (hs hi)))
  have hi : (S.image (join e F p)) = insert e ((S ∩ F).image p) := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      by_cases hin : i ∈ F
      · rw [join,ite_eq_left hin]
        exact mem_insert_of_mem (mem_image_of_mem p (mem_inter.mpr ⟨hi,hin⟩))
      rw [join,ite_eq_right hin]
      exact mem_insert_self _ _
    intro hx
    rcases mem_insert.mp hx with rfl|h
    · obtain ⟨i,hi,hn⟩ := not_subset.mp hs
      exact mem_image.mpr ⟨i,hi,ite_eq_right hn⟩
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨i,(mem_inter.mp hi).1,ite_eq_left (mem_inter.mp hi).2⟩
  have hn : e ∉ (S ∩ F).image p := by
    intro h
    obtain ⟨i,hii,eq⟩ := mem_image.mp h
    exact he (eq ▸ (leader hp i (mem_inter.mp hii).2).1)
  rw [levels,hi,card_insert_of_notMem hn,levels,ite_eq_right hs]

theorem levels_join (hu : F ⊆ U) (hm : e ∈ U) (he : e ∉ F) (hp : p ∈ sheets r F) :
    levels U (join e F p) = levels F p + 1 := by
  rw [image_join he hp,inter_eq_right.mpr hu,ite_eq_right (fun h ↦ he (h hm))]

end DegreeInvariants.Morse

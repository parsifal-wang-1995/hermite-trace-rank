module

public import DegreeInvariants.GenusSeparation
public import Mathlib.Data.Rat.Defs
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Tactic.Ring

/-!
# Linear interpolation on one independent set

Free parameters are attached to all centers and private points.
The second tip of an active line is replaced by center plus first tip.
We can prescribe arbitrary values at any independent set. This is the
nonvanishing witness for each determinant in the simultaneous argument.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Genus
open Finset

theorem RankAxioms.basis {P : Type} [DecidableEq P] {r : Finset P → ℕ}
    (h : RankAxioms r) (S : Finset P) :
    ∃ B ⊆ S, r B = B.card ∧ r B = r S := by
  induction S using Finset.induction_on with
  | empty => exact ⟨∅,Subset.rfl,h.empty,rfl⟩
  | @insert x S hx ih =>
    obtain ⟨B,hB,hi,he⟩ := ih
    have hs : B ⊆ insert x S := hB.trans (subset_insert _ _)
    by_cases hz : r B = r (insert x S)
    · exact ⟨B,hs,hi,hz⟩
    have h₁ : insert x B ∪ S = insert x S := by rw [insert_union,union_eq_right.mpr hB]
    have h₂ : insert x B ∩ S = B := by ext; simp; grind
    have h₃ := h.submodular (insert x B) S
    rw [h₁,h₂] at h₃
    have h₄ := h.size (insert x B)
    have h₅ := h.mono hs
    have h₆ : (insert x B).card = B.card+1 := card_insert_of_notMem (fun hm => hx (hB hm))
    exact ⟨insert x B,insert_subset (mem_insert_self _ _) hs,by omega,by omega⟩

variable {L : Type} [DecidableEq L] {d : ℕ} {s : Bool} {S : Finset (Ground L d)}

/-- This definition is valid for polynomial variables as well as rational values. -/
def coordinate {R : Type} [Add R] (s : Bool)
    (b : Ground L d → R) (p : Ground L d) : R :=
  match p with
  | (F, some (.inl (e,true))) =>
    if parity F = s ∧ e ∉ F then b (center d F) + b (tip d F e false) else b p
  | _ => b p

def filled (s : Bool) (S : Finset (Ground L d)) (F : Finset L) (e : L) :=
  parity F = s ∧ e ∉ F ∧ tip d F e false ∈ S ∧ tip d F e true ∈ S

private theorem filled_unique {F : Finset L} {e l : L} (hs : S.card ≤ 3)
    (he : filled s S F e) (hl : filled s S F l) : e = l := by
  by_contra h
  let T := ({tip d F e false,tip d F e true,tip d F l false,tip d F l true} :
      Finset (Ground L d))
  have ht : T ⊆ S := by
    simp only [T,insert_subset_iff,singleton_subset_iff]
    exact ⟨he.2.2.1,he.2.2.2,hl.2.2⟩
  have hc : T.card = 4 := by simp [T,tip,h]
  have hh := card_le_card ht
  omega

private theorem center_free {F : Finset L} {e : L} (hs : S.card ≤ 3)
    (hh : ¬Hit s S) (he : filled s S F e) : center d F ∉ S := by
  intro h
  have sub : line d F e ⊆ S := insert_subset h
    (insert_subset he.2.2.1 (singleton_subset_iff.mpr he.2.2.2))
  have eq := eq_of_subset_of_card_le sub (hs.trans_eq (line_card d F e).symm)
  exact hh ⟨F,e,he.1,he.2.1,eq.symm⟩

open Classical in
private def centerValue (s : Bool) (S : Finset (Ground L d))
    (g : Ground L d → ℚ) (F : Finset L) : ℚ :=
  if h : ∃ e, filled s S F e then
    g (tip d F (Classical.choose h) true) - g (tip d F (Classical.choose h) false)
  else g (center d F)

private def assign (s : Bool) (S : Finset (Ground L d))
    (g : Ground L d → ℚ) (p : Ground L d) : ℚ :=
  match p with
  | (F,none) => centerValue s S g F
  | (F,some (.inl (e,false))) =>
    if parity F = s ∧ e ∉ F ∧ tip d F e true ∈ S then
      g (tip d F e true) - centerValue s S g F
    else g p
  | _ => g p

/-- On every set of rank equal to its cardinality, the scalar parameters
can be chosen to give any prescribed values. -/
theorem interpolate (h : rank s S = S.card) (g : Ground L d → ℚ) :
    ∃ b : Ground L d → ℚ, ∀ p ∈ S, coordinate s b p = g p := by
  classical
  have hs : S.card ≤ 3 := h ▸ ((rank_bounds s S).2.trans (min_le_right _ _))
  have hh : ¬ Hit s S := by
    intro hh
    have hc := hh.card
    rw [rank_of_hit hh] at h
    omega
  refine ⟨assign s S g,?_⟩
  rintro ⟨F,_|⟨e,b⟩|i⟩ hp
  · change centerValue s S g F = g (center d F)
    have ne : ¬∃ e, filled s S F e :=
      fun he => center_free hs hh he.choose_spec hp
    exact dite_eq_right ne
  · cases b
    · change (if parity F = s ∧ e ∉ F ∧ tip d F e true ∈ S then
        g (tip d F e true) - centerValue s S g F else g (tip d F e false)) = _
      split
      · rename_i ht
        have he : filled s S F e := ⟨ht.1,ht.2.1,hp,ht.2.2⟩
        have ex : ∃ l, filled s S F l := ⟨e,he⟩
        rw [centerValue,dite_eq_left ex,filled_unique hs (Classical.choose_spec ex) he]
        exact sub_sub_cancel _ _
      rfl
    · by_cases he : parity F = s ∧ e ∉ F
      · have ht : tip d F e true ∈ S := hp
        simp [coordinate,assign,center,tip,he.1,he.2,show (F,some (Sum.inl (e,true))) ∈ S from ht]
      · simp [coordinate,he,assign]
  · rfl

end DegreeInvariants.Genus

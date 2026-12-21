module

public import DegreeInvariants.TransportFrames

/-!
# Whole-cell tests are visible in the tuple data

Once marker edges and their sizes are fixed, a probe which is a union
of cells is forced uniquely on either ground set.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Reconstruction
open Genus Finset

variable {E F I J K : Type} [DecidableEq E] [DecidableEq F]
    {r : Finset E → ℕ} {s : Finset F → ℕ}

theorem Align.boolean_cell {A : K → Finset E} {B : K → Finset F}
    (ha : Align r s A B) {i j : K} {P : Prop}
    (he : ∀ x ∈ A i, x ∈ A j ↔ P) (x : F) (hx : x ∈ B i) :
    x ∈ B j ↔ P := by
  by_cases h : P
  · have sub : A i ⊆ A j := fun a ha ↦ (he a ha).mpr h
    exact iff_of_true (ha.sub sub hx) h
  have hd : Disjoint (A i) (A j) := disjoint_left.mpr fun a hi hj ↦ h ((he a hi).mp hj)
  exact iff_of_false (fun hj ↦ disjoint_left.mp (ha.disjoint hd) hx hj) h

theorem Align.subcard {A : K → Finset E} {B : K → Finset F}
    (h : Align r s A B) (i j : K) :
    (A i \ A j).card = (B i \ B j).card := by
  have h₁ := card_sdiff_add_card_inter (A i) (A j)
  have h₂ := card_sdiff_add_card_inter (B i) (B j)
  rw [h.meet,h.size] at h₁
  omega

variable [Fintype E] [Fintype F] {M : Frame E I J} {N : Frame F I J}

def withTests (M : Frame E I J) (t : K → Probe I J) : Slots I J ⊕ K → Finset E :=
  Sum.elim M (probe M ∘ t)

theorem test_forced (hm : Good r M) (hn : Good s N) (t : K → Probe I J)
    (y : K → Finset F) (ha : Align r s (withTests M t) (Sum.elim N y)) (k : K) :
    y k = probe N (t k) := by
  ext x
  by_cases h : x ∈ base N
  · obtain ⟨j,hj⟩ := (hn.inside.cover x).mp h
    exact (ha.boolean_cell (i := .inl (inSlot j)) (j := .inr k)
      (P := ¬active (t k).2 j) (fun _ hx ↦ hm.inside_probe hx _) _ hj).trans
      (hn.inside_probe hj _).symm
  obtain ⟨i,hi⟩ := (hn.outside.cover x).mp (mem_compl.mpr h)
  exact (ha.boolean_cell (i := .inl (outSlot i)) (j := .inr k)
    (P := active (t k).1 i) (fun _ hx ↦ hm.outside_probe hx _) _ hi).trans
    (hn.outside_probe hi _).symm

theorem read_test (hm : Good r M) (hn : Good s N) (t : K → Probe I J)
    (y : K → Finset F) (ha : Align r s (withTests M t) (Sum.elim N y)) (k : K) :
    grid r M (t k) = grid s N (t k) := by
  have h₁ : r (probe M (t k)) = s (y k) := ha.rank (.inr k)
  have h₂ : (base M \ probe M (t k)).card = (base N \ y k).card :=
    ha.subcard (.inl axis) (.inr k)
  rw [grid,grid,normRank,normRank,← test_forced hm hn t y ha k,h₁,h₂]

theorem prep_test (hm : Good r M) {Y : Slots I J ⊕ K → Finset F}
    (hn : Good s (Y ∘ Sum.inl)) (t : K → Probe I J)
    (ha : Align r s (withTests M t) Y) :
    Y = withTests (Y ∘ Sum.inl) t ∧
      ∀ k, grid r M (t k) = grid s (Y ∘ Sum.inl) (t k) := by
  let y := Y ∘ Sum.inr
  have heq : Sum.elim (Y ∘ Sum.inl) y = Y := by
    funext b
    cases b <;> rfl
  have hb : Align r s (withTests M t) (Sum.elim (Y ∘ Sum.inl) y) := heq.symm ▸ ha
  refine ⟨?_,read_test hm hn t y hb⟩
  funext b
  cases b with
  | inl i => rfl
  | inr k => exact test_forced hm hn t y hb k

end DegreeInvariants.Reconstruction

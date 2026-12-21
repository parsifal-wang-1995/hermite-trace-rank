module

public import DegreeInvariants.CubeDistance

/-!
# Distances on projective sign classes

A sign vector is represented by its set of negative coordinates. Taking
its complement has no effect on distance. Pick the smaller representative
after translating a chosen vertex to the empty set.
-/

@[expose] public section
namespace DegreeInvariants.Collision
open Finset
open scoped symmDiff

variable {I E : Type} [DecidableEq I] [Fintype I]

def gap (A B : Finset I) := fold (Fintype.card I) (A ∆ B).card

def side (A : Finset I) :=
  if 2*A.card ≤ Fintype.card I then A else Aᶜ

def Complete (f : E → Finset I) := ∀ A, ∃ x, f x = A ∨ f x = Aᶜ

def center (f : E → Finset I) (o x : E) := side (f o ∆ f x)

theorem flip_left (A B : Finset I) : gap Aᶜ B = gap A B := by
  have h : Aᶜ ∆ B = (A ∆ B)ᶜ := by
    ext
    simp only [mem_symmDiff,mem_compl]
    tauto
  rw [gap,gap,h,fold,fold,card_compl,Nat.sub_sub_self (card_le_univ _),min_comm]

theorem flip_right (A B : Finset I) : gap A Bᶜ = gap A B := by
  simpa only [gap,symmDiff_comm B A,symmDiff_comm Bᶜ A] using flip_left B A

theorem left_side (A B : Finset I) : gap (side A) B = gap A B := by
  unfold side
  split
  · rfl
  exact flip_left _ _

theorem right_side (A B : Finset I) : gap A (side B) = gap A B := by
  unfold side
  split
  · rfl
  exact flip_right _ _

theorem translate (A B C : Finset I) : gap (C ∆ A) (C ∆ B) = gap A B := by
  rw [gap,gap,symmDiff_assoc,symmDiff_left_comm A,symmDiff_symmDiff_cancel_left]

theorem side_size (A : Finset I) : (side A).card = fold (Fintype.card I) A.card := by
  unfold side fold
  split
  next => rw [min_eq_left (by omega)]
  next => rw [card_compl,min_eq_right (by omega)]

theorem centered_size (f : E → Finset I) (o x : E) :
    (center f o x).card = gap (f o) (f x) := side_size _

theorem centered_bound (f : E → Finset I) (o x : E) :
    2*(center f o x).card ≤ Fintype.card I := by
  rw [centered_size,gap,fold]
  omega

theorem centered_gap (f : E → Finset I) (o x y : E) :
    gap (center f o x) (center f o y) = gap (f x) (f y) := by
  rw [center,center,left_side,right_side,translate]

theorem Complete.find {f : E → Finset I} (h : Complete f) (o : E) (A : Finset I)
    (ha : 2*A.card < Fintype.card I) : ∃ x, center f o x = A := by
  obtain ⟨x,hx⟩ := h (f o ∆ A)
  refine ⟨x,?_⟩
  rcases hx with hx|hx
  · rw [center,hx,symmDiff_symmDiff_cancel_left,side,ite_eq_left ha.le]
  have he : f o ∆ (f o ∆ A)ᶜ = Aᶜ := by
    ext
    simp only [mem_symmDiff,mem_compl]
    tauto
  rw [center,hx,he,side,ite_eq_right (by rw [card_compl]; omega),compl_compl]

omit [Fintype I] in
theorem toggle_in {A : Finset I} {i : I} (h : i ∈ A) :
    (A ∆ {i}).card + 1 = A.card := by
  have e : A ∆ {i} = A.erase i := by
    ext j
    by_cases hj : j = i <;> simp [hj,mem_symmDiff,h]
  rw [e,card_erase_add_one h]

omit [Fintype I] in
theorem toggle_out {A : Finset I} {i : I} (h : i ∉ A) :
    (A ∆ {i}).card = A.card+1 := by
  have e : A ∆ {i} = insert i A := by
    ext j
    by_cases hj : j = i <;> simp [hj,mem_symmDiff,h]
  rw [e,card_insert_of_notMem h]

theorem closer {A : Finset I} (ha : 2*A.card < Fintype.card I) (i : I) :
    gap A {i} < A.card ↔ i ∈ A := by
  rw [gap,fold]
  by_cases hi : i ∈ A
  · have := toggle_in hi
    exact iff_of_true (by omega) hi
  rw [toggle_out hi]
  exact iff_of_false (by omega) hi

theorem closer_pair {A : Finset I} (ha : 2*A.card = Fintype.card I) {i j : I} (hne : i ≠ j) :
    gap A {i,j} < A.card ↔ (i ∈ A ↔ j ∈ A) := by
  have e : ({i,j} : Finset I) = {i} ∆ {j} := by
    ext k
    simp only [mem_insert,mem_singleton,mem_symmDiff]
    grind
  rw [gap,fold,e,← symmDiff_assoc]
  have hh : j ∈ A ∆ {i} ↔ j ∈ A := by simp [mem_symmDiff,Ne.symm hne]
  by_cases hi : i ∈ A
  · have h₁ := toggle_in hi
    by_cases hj : j ∈ A
    · have h₂ := toggle_in (hh.mpr hj)
      exact iff_of_true (by omega) (iff_of_true hi hj)
    rw [toggle_out (hh.not.mpr hj)]
    exact iff_of_false (by omega) (fun h ↦ hj (h.mp hi))
  have h₁ := toggle_out hi
  by_cases hj : j ∈ A
  · have h₂ := toggle_in (hh.mpr hj)
    exact iff_of_false (by omega) (fun h ↦ hi (h.mpr hj))
  have hx : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨i⟩
  rw [toggle_out (hh.not.mpr hj)]
  exact iff_of_true (by omega) (iff_of_false hi hj)

end DegreeInvariants.Collision

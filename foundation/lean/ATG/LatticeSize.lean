module

public import ATG.Levels

/-!
# One-sided differences of modular functions

For lattices the function to use is minus the determinant valuation.
The difference between x and y counts only the part of x missing in y.
The proof needs a lattice, with no top or bottom element.
-/

@[expose] public section
noncomputable section

namespace ATG

open Finset

variable {X : Type*} [Lattice X]

structure Size (X : Type*) [Lattice X] where
  val : X → ℝ
  mono : Monotone val
  modular : ∀ x y, val (x ⊔ y) + val (x ⊓ y) = val x + val y

namespace Size

def loss (v : Size X) (x y : X) := v.val (x ⊔ y) - v.val y

theorem loss_inf (v : Size X) (x y : X) : v.loss x y = v.val x - v.val (x ⊓ y) := by
  unfold loss
  linarith only [v.modular x y]

theorem nonneg (v : Size X) (x y : X) : 0 ≤ v.loss x y :=
  sub_nonneg.mpr (v.mono le_sup_right)

theorem left (v : Size X) {x x' : X} (h : x ≤ x') (y : X) :
    v.loss x y ≤ v.loss x' y :=
  sub_le_sub (v.mono (sup_le_sup_right h y)) le_rfl

theorem right (v : Size X) (x : X) {y y' : X} (h : y ≤ y') :
    v.loss x y' ≤ v.loss x y := by
  rw [loss_inf, loss_inf]
  exact sub_le_sub le_rfl (v.mono (inf_le_inf_left _ h))

theorem triangle (v : Size X) (x y z : X) :
    v.loss x z ≤ v.loss x y + v.loss y z := by
  calc
    v.loss x z ≤ v.loss (x ⊔ y) z := v.left le_sup_left _
    _ = v.loss x (y ⊔ z) + v.loss y z := by
      unfold loss
      rw [sup_assoc]
      linarith
    _ ≤ _ := add_le_add_left (v.right x le_sup_left) _

theorem sup_left (v : Size X) (x x' y : X) :
    v.loss (x ⊔ x') y ≤ v.loss x y + v.loss x' y := by
  calc
    v.loss (x ⊔ x') y = v.loss x (x' ⊔ y) + v.loss x' y := by
      unfold loss
      rw [sup_assoc]
      linarith
    _ ≤ _ := add_le_add_left (v.right x le_sup_right) _

theorem join (v : Size X) (x x' y y' : X) :
    v.loss (x ⊔ x') (y ⊔ y') ≤ v.loss x y + v.loss x' y' :=
  (v.sup_left _ _ _).trans (add_le_add (v.right _ le_sup_left) (v.right _ le_sup_right))

theorem meet (v : Size X) (x y y' : X) :
    v.loss x (y ⊓ y') ≤ v.loss x y + v.loss x y' := by
  have h := v.mono (show (x ⊓ y) ⊔ (x ⊓ y') ≤ x from sup_le inf_le_left inf_le_left)
  have hm := v.modular (x ⊓ y) (x ⊓ y')
  rw [show (x ⊓ y) ⊓ (x ⊓ y') = x ⊓ (y ⊓ y') from by
    rw [inf_inf_inf_comm, inf_idem]] at hm
  simp only [loss_inf]
  linarith only [h,hm]

theorem meet_finset (v : Size X) (x : X) {T : Type*} (f : T → X)
    (s : Finset T) (hs : s.Nonempty) :
    v.loss x (s.inf' hs f) ≤ ∑ t ∈ s, v.loss x (f t) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (not_nonempty_empty hs).elim
  | @insert t s ht ih =>
    by_cases h : s.Nonempty
    · rw [inf'_insert h, sum_insert ht]
      exact (v.meet _ _ _).trans (add_le_add_right (ih h) _)
    · simp [not_nonempty_iff_eq_empty.mp h]

end Size
end ATG

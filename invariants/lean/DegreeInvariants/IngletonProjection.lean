module

public import DegreeInvariants.FiveMinima

/-!
# Projection through an auxiliary lattice element

Ingleton is preserved by X ↦ min(f(X ⊔ e), f(X) + t).
Normalization is unnecessary since every inequality is balanced
in its number of summands.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Ingleton
open Prices

variable {L : Type*} [Lattice L] {f : L → ℝ}

def slack (f : L → ℝ) (a b c d : L) : ℝ :=
  f (a⊔b) + f (a⊔c) + f (a⊔d) + f (b⊔c) + f (b⊔d) -
  (f a + f b + f (c⊔d) + f (a⊔b⊔c) + f (a⊔b⊔d))

structure Good (f : L → ℝ) : Prop where
  mono : Monotone f
  sub : Diminishing f
  ing : ∀ a b c d, 0 ≤ slack f a b c d

def project (f : L → ℝ) (e : L) (t : ℝ) (x : L) :=
  min (f (x ⊔ e)) (f x + t)

def gain (f : L → ℝ) (e x : L) := f (x ⊔ e) - f x

theorem gain_anti (h : Good f) (e : L) : Antitone (gain f e) := by
  intro x y he
  have h1 := h.sub y (x ⊔ e)
  rw [← sup_assoc,sup_eq_left.mpr he] at h1
  have h2 := h.mono (le_inf he (le_sup_left : x ≤ x ⊔ e))
  unfold gain
  linarith

theorem project_sub (h : Good f) (e : L) (t : ℝ) : Diminishing (project f e t) := by
  intro x y
  have hl (x : L) := min_le_left (f (x ⊔ e)) (f x + t)
  have hr (x : L) := min_le_right (f (x ⊔ e)) (f x + t)
  have cross (x y : L) : project f e t (x⊔y) + project f e t (x⊓y) ≤ f (x ⊔ e) + (f y + t) := by
    have h1 := h.sub (x ⊔ e) y
    rw [sup_right_comm] at h1
    have h2 := h.mono (inf_le_inf (le_sup_left : x ≤ x ⊔ e) (le_refl y))
    exact (add_le_add (hl _) (hr _)).trans (by linarith)
  unfold project
  conv_rhs => rw [min_add,add_min,add_min]
  refine le_min (le_min ?_ (cross x y)) (le_min ?_ ?_)
  · have h1 := h.sub (x⊔e) (y⊔e)
    rw [sup_sup_sup_comm,sup_idem] at h1
    have h2 := h.mono (le_inf
      (sup_le_sup (inf_le_left : x⊓y ≤ x) (le_refl e))
      (sup_le_sup (inf_le_right : x⊓y ≤ y) (le_refl e)))
    exact (add_le_add (hl _) (hl _)).trans (by linarith)
  · simpa only [project,sup_comm y x,inf_comm y x,add_comm] using cross y x
  exact (add_le_add (hr _) (hr _)).trans (by linarith [h.sub x y])

theorem project_eq (e : L) (t : ℝ) (x : L) :
    project f e t x = f x + min (gain f e x) t := by
  rw [project,add_min,gain,add_sub_cancel]

set_option maxHeartbeats 1400000 in
theorem project_ing (h : Good f) (e : L) (t : ℝ) (a b c d : L) :
    0 ≤ slack (project f e t) a b c d := by
  let g := gain f e
  have ha := gain_anti h e
  have abc1 : g (a⊔b⊔c) ≤ g (a⊔b) := ha le_sup_left
  have abc2 : g (a⊔b⊔c) ≤ g (a⊔c) := ha (sup_le_sup le_sup_left le_rfl)
  have abc3 : g (a⊔b⊔c) ≤ g (b⊔c) := ha (sup_le_sup le_sup_right le_rfl)
  have abd1 : g (a⊔b⊔d) ≤ g (a⊔b) := ha le_sup_left
  have abd2 : g (a⊔b⊔d) ≤ g (a⊔d) := ha (sup_le_sup le_sup_left le_rfl)
  have abd3 : g (a⊔b⊔d) ≤ g (b⊔d) := ha (sup_le_sup le_sup_right le_rfl)
  have full : g a+g b+g (c⊔d)+g (a⊔b⊔c)+g (a⊔b⊔d) ≤
      slack f a b c d + g (a⊔b)+g (a⊔c)+g (a⊔d)+g (b⊔c)+g (b⊔d) := by
    have raw := h.ing (a⊔e) (b⊔e) (c⊔e) (d⊔e)
    simp only [slack,g,gain,sup_comm,sup_left_comm,sup_left_idem] at raw ⊢
    linarith
  have A : g a+g (a⊔b⊔c)+g (a⊔b⊔d) ≤
      slack f a b c d + g (a⊔b)+g (a⊔c)+g (a⊔d) := by
    have raw := h.ing (a⊔e) b c d
    simp only [slack,g,gain,sup_comm,sup_left_comm] at raw ⊢
    linarith
  have B : g b+g (a⊔b⊔c)+g (a⊔b⊔d) ≤
      slack f a b c d + g (a⊔b)+g (b⊔c)+g (b⊔d) := by
    have raw := h.ing a (b⊔e) c d
    simp only [slack,g,gain,sup_comm,sup_left_comm] at raw ⊢
    linarith
  have C : g (c⊔d)+g (a⊔b⊔c) ≤ slack f a b c d + g (a⊔c)+g (b⊔c) := by
    have raw := h.ing a b (c⊔e) d
    simp only [slack,g,gain,sup_comm,sup_left_comm] at raw ⊢
    linarith
  have D : g (c⊔d)+g (a⊔b⊔d) ≤ slack f a b c d + g (a⊔d)+g (b⊔d) := by
    have raw := h.ing a b c (d⊔e)
    simp only [slack,g,gain,sup_comm,sup_left_comm] at raw ⊢
    linarith
  have aux := five_minima (t := t) (h.ing a b c d) full A B C D
    abc1 abc2 abc3 abd1 abd2 abd3 (ha le_sup_left) (ha le_sup_left) (ha le_sup_left)
    (ha le_sup_left) (ha le_sup_left)
    (min_le_left _ _) (min_le_right _ _) (min_le_left _ _) (min_le_right _ _)
    (min_le_left _ _) (min_le_right _ _) (min_le_left _ _) (min_le_right _ _)
    (min_le_left _ _) (min_le_right _ _)
  simp only [slack,g,project_eq] at aux ⊢
  linarith only [aux]

theorem projection (h : Good f) (e : L) (t : ℝ) :
    Good (project f e t) :=
  ⟨fun _ _ hxy ↦ min_le_min (h.mono (sup_le_sup_right hxy e))
    (add_le_add_left (h.mono hxy) t),project_sub h e t,project_ing h e t⟩

end DegreeInvariants.Ingleton

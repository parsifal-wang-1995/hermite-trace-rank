module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# A linear test on eight groups of variables

A through G are the three axes, three face diagonals and full
diagonal in the example. H is one additional subgroup. All
formulas use only joins. For arbitrary subspaces we apply these
expressions to dimension. The sign convention is violation > 0.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.MixedLinear

variable {L : Type*} [Lattice L]

def cond (f : L → ℝ) (x y : L) := f (x ⊔ y) - f y

def info (f : L → ℝ) (x y : L) := f x + f y - f (x ⊔ y)

def cmi (f : L → ℝ) (x y z : L) := cond f x z - cond f x (y ⊔ z)

def triangles (f : L → ℝ) (A B C D E F G : L) :=
  cond f D (B⊔C) + cond f E (A⊔C) + cond f F (A⊔B) +
  cond f G (A⊔D) + cond f G (B⊔E) + cond f G (C⊔F)

def excess (f : L → ℝ) (A B C : L) := f A + f B + f C - f (A⊔B⊔C)

def common (f : L → ℝ) (A B C : L) :=
  f (A⊔B) + f (A⊔C) + f (B⊔C) - 2*f (A⊔B⊔C)

def evenError (f : L → ℝ) (A B C D E F G : L) :=
  f E - cond f G B + triangles f A B C D E F G + common f A B C

def oddError (f : L → ℝ) (A B C D E F G : L) :=
  f D + f E + f F - cond f G (B⊔C) - cond f G (A⊔C) - cond f G (A⊔B)
    + 3 * triangles f A B C D E F G + common f A B C + excess f A B C

def overlap (f : L → ℝ) (A C F G H : L) :=
  info f H (A⊔F) + info f H C + info f H G - info f H F

def evenCost (f : L → ℝ) (A C D E F G H : L) :=
  3 * cond f H (D⊔E⊔F) + cmi f D A F +
    info f (D⊔E) C + info f (D⊔E) G

def oddCost (f : L → ℝ) (A C F G H : L) :=
  info f H A + cond f G (F⊔C) +
    cond f C (F⊔G) + 2 * info f C G

def violation (f : L → ℝ) (A B C D E F G H : L) :=
  overlap f A C F G H - 2 * cond f F (D⊔E) -
    evenCost f A C D E F G H - oddCost f A C F G H -
    evenError f A B C D E F G - 2 * oddError f A B C D E F G

/-- Dimension on vector subspaces, or logarithmic size on subgroups
of a finite abelian group. -/
structure Regular (f : L → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ f x
  mono : Monotone f
  mod : ∀ x y, f (x⊔y) + f (x⊓y) = f x + f y

variable {f : L → ℝ}

namespace Regular

theorem inc (h : Regular f) (x y : L) : 0 ≤ cond f x y :=
  sub_nonneg.mpr (h.mono le_sup_right)

theorem pair (h : Regular f) (x y : L) : info f x y = f (x⊓y) := by
  unfold info
  linarith only [h.mod x y]

theorem mi (h : Regular f) (x y : L) : 0 ≤ info f x y :=
  (h.nonneg _).trans_eq (h.pair x y).symm

theorem add_le (h : Regular f) (x y : L) : f (x⊔y) ≤ f x + f y :=
  sub_nonneg.mp (h.mi x y)

theorem cond_le (h : Regular f) (x y : L) : cond f x y ≤ f x :=
  sub_le_iff_le_add.mpr (h.add_le x y)

theorem reduce (h : Regular f) (x : L) {y z : L} (hy : y ≤ z) :
    cond f x z ≤ cond f x y := by
  unfold cond
  have hm := h.mod (x⊔y) z
  rw [sup_assoc,sup_eq_right.mpr hy] at hm
  have hi := h.mono (le_inf (le_sup_right : y ≤ x⊔y) hy)
  linarith only [hm,hi]

theorem left (h : Regular f) {x y : L} (hx : x ≤ y) (z : L) :
    cond f x z ≤ cond f y z :=
  sub_le_sub_right (h.mono (sup_le_sup_right hx z)) _

theorem conditional (h : Regular f) (x y z : L) : 0 ≤ cmi f x y z :=
  sub_nonneg.mpr (h.reduce x le_sup_right)

theorem triangle (h : Regular f) (x y z : L) :
    cond f x z ≤ cond f x (y⊔z) + cond f y z := by
  have hh := h.mono (sup_le_sup (le_refl x) (le_sup_right : z ≤ y⊔z))
  unfold cond
  linarith only [hh]

theorem relax (h : Regular f) (x y z : L) :
    cond f x z ≤ cond f x y + cond f y z :=
  (h.triangle _ _ _).trans (add_le_add_left (h.reduce _ le_sup_left) _)

theorem use_one (h : Regular f) (x y z : L) :
    cond f x z ≤ f y + cond f x (z⊔y) := by
  have h1 := h.triangle x y z
  rw [sup_comm y z] at h1
  linarith only [h1,h.cond_le y z]

theorem shared (h : Regular f) (x y z : L) :
    info f x y ≤ info f z y + cond f x z := by
  have h1 := h.reduce z (show x ≤ x⊔y from le_sup_left)
  have h2 := h.mono (sup_le_sup (le_refl z) (le_sup_right : y ≤ x⊔y))
  rw [cond,cond,sup_comm z x] at h1
  unfold info cond at *
  linarith only [h1,h2]

theorem cross (h : Regular f) (x y z : L) :
    f x ≤ f z + info f x y + cond f x (z⊔y) := by
  have hh := h.use_one x z y
  rw [sup_comm y z] at hh
  unfold info cond at *
  linarith only [hh]

theorem excess_nonneg (h : Regular f) (a b c : L) : 0 ≤ excess f a b c := by
  unfold excess
  linarith only [h.add_le a b,h.add_le (a⊔b) c]

theorem common_eq (h : Regular f) (a b c : L) :
    common f a b c = f ((a⊔b) ⊓ (a⊔c) ⊓ (b⊔c)) := by
  have h1 := h.mod (a⊔b) (a⊔c)
  have h2 := h.mod ((a⊔b) ⊓ (a⊔c)) (b⊔c)
  have hx : ((a⊔b) ⊓ (a⊔c)) ⊔ (b⊔c) = a⊔b⊔c := by
    rw [sup_assoc]
    apply le_antisymm
    · exact sup_le (inf_le_left.trans (sup_le_sup le_rfl le_sup_left)) le_sup_right
    exact sup_le (le_sup_of_le_left (le_inf le_sup_left le_sup_left)) le_sup_right
  rw [hx] at h2
  rw [sup_sup_sup_comm,sup_idem,← sup_assoc] at h1
  unfold common
  linarith only [h1,h2]

theorem common_nonneg (h : Regular f) (a b c : L) : 0 ≤ common f a b c :=
  (h.nonneg _).trans_eq (h.common_eq a b c).symm

end Regular
end DegreeInvariants.MixedLinear

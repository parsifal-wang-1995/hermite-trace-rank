module

public import DegreeInvariants.MixedBounds

/-!
# Measuring the loss in the three triangle constraints

The argument up to this point applies to any lattice with a
monotone modular size. Only two containments in the next module
use vector spaces and the characteristic.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.MixedLinear
variable {L : Type*} [Lattice L] {f : L → ℝ}

def part (A D B C : L) := A ⊔ (D ⊓ (B⊔C))

def core (A B C D E F G : L) :=
  G ⊓ part A D B C ⊓ part B E A C ⊓ part C F A B

def err (A B C : L) := (A⊔B) ⊓ (A⊔C) ⊓ (B⊔C)

def wide (A B C D E F : L) := (D⊔E⊔F) ⊔ err A B C

namespace Regular

theorem meet_loss (h : Regular f) (x y : L) :
    f x - f (x⊓y) = cond f x y := by
  unfold cond
  linarith only [h.mod x y]

theorem part_loss (h : Regular f) (A D B C G : L) :
    cond f G (part A D B C) ≤ cond f G (A⊔D) + cond f D (B⊔C) := by
  have h1 := h.relax G (A⊔D) (part A D B C)
  refine h1.trans (add_le_add_right ?_ _)
  have h2 := h.reduce D (le_sup_right : D⊓(B⊔C) ≤ part A D B C)
  have he : (A⊔D) ⊔ part A D B C = A⊔D := by
    exact sup_eq_left.mpr (sup_le le_sup_left (inf_le_left.trans le_sup_right))
  have he' : D ⊔ part A D B C = A⊔D := by
    rw [part,sup_left_comm,sup_inf_self]
  change cond f D (part A D B C) ≤ cond f D (D⊓(B⊔C)) at h2
  unfold cond at *
  rw [he',sup_inf_self] at h2
  rw [he]
  linarith only [h2,h.mod D (B⊔C)]

theorem core_loss (h : Regular f) (A B C D E F G : L) :
    f G - f (core A B C D E F G) ≤ triangles f A B C D E F G := by
  have hx (A₁ D₁ B₁ C₁ X : L) (hle : X ≤ G) :
      f X - f (X ⊓ part A₁ D₁ B₁ C₁) ≤ cond f G (A₁⊔D₁)+cond f D₁ (B₁⊔C₁) :=
    (h.meet_loss _ _).trans_le ((h.left hle _).trans (h.part_loss _ _ _ _ _))
  unfold core triangles
  linarith only [hx A D B C G le_rfl, hx B E A C _ (inf_le_left : G⊓part A D B C ≤ G),
    hx C F A B (G ⊓ part A D B C ⊓ part B E A C) (inf_le_left.trans inf_le_left)]

theorem core_le (A B C D E F G : L) : core A B C D E F G ≤ G :=
  inf_le_left.trans (inf_le_left.trans inf_le_left)

theorem cover (h : Regular f) {A B C D E F G X Y : L}
    (hc : core A B C D E F G ≤ X ⊔ Y) :
    cond f G Y ≤ f X + triangles f A B C D E F G := by
  have h1 := h.reduce Y (core_le A B C D E F G)
  have h2 := (h.left hc Y).trans (show cond f (X⊔Y) Y ≤ f X by
    rw [cond,sup_right_idem]
    exact h.cond_le X Y)
  have h3 := h.core_loss A B C D E F G
  simp only [cond,sup_comm] at h1 h2 ⊢
  linarith only [h1,h2,h3]

theorem even_end (h : Regular f) {A B C D E F G : L}
    (hc : core A B C D E F G ≤ (E ⊓ ((D⊔F)⊔err A B C)) ⊔ B) :
    cond f E (D⊔F) ≤ evenError f A B C D E F G := by
  have h1 := h.cover hc
  have h2 := h.meet_loss E ((D⊔F)⊔err A B C)
  have h3 := h.triangle E (err A B C) (D⊔F)
  rw [sup_comm (err _ _ _) (D⊔F)] at h3
  rw [evenError,h.common_eq]
  unfold err at *
  linarith only [h1,h2,h3,h.cond_le ((A⊔B)⊓(A⊔C)⊓(B⊔C)) (D⊔F)]

theorem three_parts (h : Regular f) (A B C Y : L) :
    f (A⊓Y)+f (B⊓Y)+f (C⊓Y) ≤ f Y + excess f A B C := by
  let a := A⊓Y
  let b := B⊓Y
  let c := C⊓Y
  have h1 := h.mono (show a⊓b ≤ A⊓B from inf_le_inf inf_le_left inf_le_left)
  have h2 := h.mono (show (a⊔b)⊓c ≤ (A⊔B)⊓C from
    inf_le_inf (sup_le_sup inf_le_left inf_le_left) inf_le_left)
  have h3 := h.mono (show a⊔b⊔c ≤ Y from sup_le (sup_le inf_le_right inf_le_right) inf_le_right)
  unfold excess
  change f a + f b + f c ≤ _
  linarith only [h.mod a b,h.mod (a⊔b) c,h.mod A B,h.mod (A⊔B) C,h1,h2,h3]

theorem odd_end (h : Regular f) {A B C D E F G : L}
    (ha : core A B C D E F G ≤ (A⊓wide A B C D E F)⊔(B⊔C))
    (hb : core A B C D E F G ≤ (B⊓wide A B C D E F)⊔(A⊔C))
    (hc : core A B C D E F G ≤ (C⊓wide A B C D E F)⊔(A⊔B)) :
    info f F (D⊔E) ≤ oddError f A B C D E F G := by
  let Y := wide A B C D E F
  have hu : f Y ≤ f (D⊔E⊔F) + common f A B C := by
    rw [h.common_eq]
    exact h.add_le _ _
  have hx := h.cover ha
  have hy := h.cover hb
  have hz := h.cover hc
  rw [info,sup_comm F,oddError]
  unfold Y at *
  linarith only [h.three_parts A B C (wide A B C D E F),hx,hy,hz,hu,h.add_le D E]

end Regular
end DegreeInvariants.MixedLinear

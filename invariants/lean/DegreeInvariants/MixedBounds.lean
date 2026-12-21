module

public import DegreeInvariants.MixedTests

/-!
# Joining the two characteristic-dependent estimates

Every term paid for using the other characteristic must itself
be nonnegative. This is what makes the final test linear and valid
on arbitrary sums across fields.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.MixedLinear.Regular

variable {L : Type*} [Lattice L] {f : L → ℝ}

theorem even_nonneg (h : Regular f) (A B C D E F G : L) :
    0 ≤ evenError f A B C D E F G := by
  unfold evenError triangles
  linarith only [h.use_one G E B,h.inc D (B⊔C),h.inc E (A⊔C),h.inc F (A⊔B),
    h.inc G (A⊔D),h.inc G (C⊔F),h.common_nonneg A B C]

theorem odd_nonneg (h : Regular f) (A B C D E F G : L) :
    0 ≤ oddError f A B C D E F G := by
  unfold oddError triangles
  linarith only [h.use_one G D A,h.use_one G E B,h.use_one G F C,
    h.reduce G (le_sup_left : A ≤ A⊔B),h.reduce G (le_sup_left : B ≤ B⊔C),
    h.reduce G (le_sup_right : C ≤ A⊔C),h.inc D (B⊔C),h.inc E (A⊔C),h.inc F (A⊔B),
    h.inc G (A⊔D),h.inc G (B⊔E),h.inc G (C⊔F),h.common_nonneg A B C,h.excess_nonneg A B C]

theorem even_cost_nn (h : Regular f) (A C D E F G H : L) :
    0 ≤ evenCost f A C D E F G H := by
  unfold evenCost
  linarith only [h.inc H (D⊔E⊔F),h.conditional D A F,h.mi (D⊔E) C,h.mi (D⊔E) G]

theorem odd_cost_nn (h : Regular f) (A C F G H : L) :
    0 ≤ oddCost f A C F G H := by
  unfold oddCost
  linarith only [h.mi H A,h.inc G (F⊔C),h.inc C (F⊔G),h.mi C G]

theorem cmi_symm (f : L → ℝ) (x y z : L) : cmi f x y z = cmi f y x z := by
  unfold cmi cond
  rw [sup_left_comm x y z]
  ring

theorem first_compare (h : Regular f) (H X F D : L) :
    cmi f H X F ≤ cmi f D X F + cond f H (D⊔F) := by
  have h1 := h.relax X (H⊔F) (D⊔F)
  have he : cond f (H⊔F) (D⊔F) = cond f H (D⊔F) := by
    rw [cond,cond,sup_assoc,sup_left_comm F D F,sup_idem]
  rw [he] at h1
  rw [cmi_symm f H,cmi_symm f D]
  unfold cmi
  linarith only [h1]

theorem merge (h : Regular f) (H C G : L) :
    info f H C + info f H G ≤ info f H (C⊔G) + info f C G := by
  have m := h.conditional C G H
  simp only [cmi,cond,info,sup_comm,sup_left_comm] at m ⊢
  linarith

theorem even_aux (h : Regular f) (A C D E F G H : L) :
    overlap f A C F G H ≤ 2*cond f F (D⊔E) +
      evenCost f A C D E F G H + cond f E (D⊔F) := by
  have h1 := h.triangle H E (D⊔F)
  rw [sup_left_comm E D F,← sup_assoc] at h1
  have h2 := h.triangle H F (D⊔E)
  rw [sup_comm F (D⊔E)] at h2
  have hf : info f H (A⊔F) - info f H F = cmi f H A F := by
    unfold info cmi cond
    ring
  unfold overlap evenCost
  linarith only [h1,h2,hf,h.first_compare H A F D,h.shared H C (D⊔E),h.shared H G (D⊔E)]

theorem odd_aux (h : Regular f) (A C F G H : L) :
    overlap f A C F G H ≤ 2*f F + oddCost f A C F G H := by
  have h1 : info f H (A⊔F) ≤ info f H A + f F := by
    have hh := h.mono (sup_le_sup (le_refl H) (le_sup_left : A ≤ A⊔F))
    unfold info
    linarith only [hh,h.add_le A F]
  have h2 : info f H (C⊔G) ≤ info f H F + cond f (C⊔G) F := by
    simpa only [info,sup_comm,add_comm] using! h.shared (C⊔G) H F
  have h3 : cond f (C⊔G) F ≤ f C + cond f G (F⊔C) := by
    have hh := h.add_le F C
    simp only [cond,sup_comm,sup_left_comm] at hh ⊢
    linarith
  unfold overlap oddCost
  linarith only [h1,h2,h3,h.merge H C G,h.cross C G F]

theorem glue_even (h : Regular f) {A B C D E F G : L} (H : L)
    (h2 : cond f E (D⊔F) ≤ evenError f A B C D E F G) :
    violation f A B C D E F G H ≤ 0 := by
  unfold violation
  linarith only [h.even_aux A C D E F G H,h2,h.odd_cost_nn A C F G H,
    h.odd_nonneg A B C D E F G]

theorem glue_odd (h : Regular f) {A B C D E F G : L} (H : L)
    (ho : info f F (D⊔E) ≤ oddError f A B C D E F G) :
    violation f A B C D E F G H ≤ 0 := by
  have he : f F = cond f F (D⊔E) + info f F (D⊔E) := by unfold info cond; ring
  unfold violation
  linarith only [he,h.odd_aux A C F G H,ho,h.even_cost_nn A C D E F G H,
    h.even_nonneg A B C D E F G]

end DegreeInvariants.MixedLinear.Regular

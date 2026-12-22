module

public import ATG.Composition

/-!
# A single diagonal and an intervening integral family

A level of the diagonal carries a shifted lattice inclusion and a price.
The gaps of the price sequence are the coefficients that recover the
two weighted dimensions. The inequality between projection and
intersection across one diagonal is an explicit hypothesis here.
-/

@[expose] public section
noncomputable section

namespace ATG
open Finset

variable {X Y : Type*} [Lattice X] [Lattice Y] {C : Type}

/-- Pay only for the part of a shifted input missing from the output. -/
def interval (v : Size X) (D : C → X → X) (p : C → ℝ) (c : C)
    (x y : X) (e : ℝ) := p c * v.loss (D c x) y ≤ e

/-- A map on lattices that charges no cost. -/
def transport (M : X → Y) (_ : Unit) (x : X) (y : Y) (e : ℝ) :=
  M x ≤ y ∧ 0 ≤ e

theorem transport_bound (F : X → ℝ) (G : Y → ℝ) (M : X → Y)
    (hG : Monotone G) (hm : Monotone M) (hj : ∀ x y, M (x ⊔ y) = M x ⊔ M y)
    (hp : ∀ x, F x ≤ G (M x)) : Bound F G (transport M) where
  final_mono := hG
  restrict := fun _ _ _ _ _ h h' ↦ ⟨(hm h).trans h'.1,h'.2⟩
  enlarge := fun _ _ _ _ _ h h' ↦ ⟨h'.1.trans h,h'.2⟩
  join := fun _ x x' _ _ _ _ h h' ↦
    ⟨(hj x x').le.trans (sup_le_sup h.1 h'.1), add_nonneg h.2 h'.2⟩
  cover := by
    intro T _ _ x y e h
    refine ⟨M x, fun t u hu ↦ (h () t).1.trans (hu ()), ?_⟩
    exact (hp x).trans (le_add_of_nonneg_right
      (sum_nonneg fun i _ ↦ sum_nonneg fun t _ ↦ (h i t).2))

/-- Source and target losses at the two ends suffice to pay the
single interval price if the smaller input maps to the larger output. -/
theorem interval_of_inclusion (v : Size X) (D : C → X → X) (p : C → ℝ) (c : C)
    (hp : 0 ≤ p c) (hd : ∀ u w, v.loss (D c u) (D c w) = v.loss u w)
    {a b x y : X} (ha : a ≤ x) (hb : y ≤ b) (h : D c a ≤ b) :
    interval v D p c x y (p c * ((v.val x - v.val a) + (v.val b - v.val y))) := by
  apply mul_le_mul_of_nonneg_left _ hp
  have hh := v.triangle (D c x) (D c a) y
  rw [hd] at hh
  have h' := hh.trans (add_le_add_right (v.left h y) _)
  simpa only [Size.loss, sup_eq_left.mpr ha, sup_eq_left.mpr hb] using h'

variable [Fintype C] [Nonempty C]

/-- Combine all order choices at one interval with an arbitrary finite
set of later choices. The coefficient of a threshold may be smaller
than the individual price of that threshold. -/
theorem interval_bound (v : Size X) (D : C → X → X) (p a : C → ℝ)
    (L R : C → X → ℝ) (F G : X → ℝ)
    (ha : ∀ c, 0 ≤ a c) (hp : ∀ c, a c ≤ p c)
    (hF : ∀ x, F x ≤ ∑ c, a c * L c x)
    (hG : ∀ x, (∑ c, a c * R c x) ≤ G x) (hg : Monotone G)
    (hm : ∀ c, Monotone (D c)) (hj : ∀ c x x', D c (x ⊔ x') = D c x ⊔ D c x')
    (hl : ∀ c x, L c x ≤ R c (D c x))
    (hr : ∀ c x y, R c x ≤ R c y + v.loss x y) :
    Bound F G (interval v D p) where
  final_mono := hg
  restrict := fun c _ _ y _ h h' ↦ (mul_le_mul_of_nonneg_left (v.left (hm c h) y)
      ((ha c).trans (hp c))).trans h'
  enlarge := fun c x _ _ _ h h' ↦ (mul_le_mul_of_nonneg_left (v.right (D c x) h)
      ((ha c).trans (hp c))).trans h'
  join := by
    intro c x x' y y' e e' h h'
    unfold interval
    rw [hj]
    have hle := mul_le_mul_of_nonneg_left (v.join (D c x) (D c x') y y') ((ha c).trans (hp c))
    rw [mul_add] at hle
    exact hle.trans (add_le_add h h')
  cover := by
    intro T _ _ x y e h
    let m := fun c ↦ univ.inf' univ_nonempty (y c)
    let b := univ.sup' univ_nonempty m
    refine ⟨b, fun t u hu ↦ sup'_le _ _ (fun c _ ↦
      (inf'_le (y c) (mem_univ t)).trans (hu c)), ?_⟩
    have hb (c : C) : v.loss (D c x) b ≤ ∑ t, v.loss (D c x) (y c t) :=
      (v.right (D c x) (le_sup' m (mem_univ c))).trans
        (v.meet_finset _ (y c) univ univ_nonempty)
    refine (hF x).trans (le_trans ?_ (add_le_add_left (hG b) _))
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro c _
    calc
      _ ≤ a c * (R c b + v.loss (D c x) b) :=
        mul_le_mul_of_nonneg_left ((hl c x).trans (hr c _ _)) (ha c)
      _ = a c * R c b + a c * v.loss (D c x) b := mul_add _ _ _
      _ ≤ a c * R c b + p c * (∑ t, v.loss (D c x) (y c t)) :=
        add_le_add_right (mul_le_mul (hp c) (hb c) (v.nonneg _ _) ((ha c).trans (hp c))) _
      _ ≤ _ := by
        rw [mul_sum]
        exact add_le_add_right (sum_le_sum fun t _ ↦ h c t) _

end ATG

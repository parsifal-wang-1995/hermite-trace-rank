module

public import ATG.LatticeSize

/-!
# Composing interval inequalities

At each step there is a finite nonempty set of possible orders. The
relation R c x y e means that the step of order c goes from input x to
output y with cost e. For the application these are inclusions of
lattices with a determinant loss. A local bound must allow a different
choice of output for every possible continuation of the path.
-/

@[expose] public section
noncomputable section

namespace ATG
open Finset

variable {X Y Z : Type*} [Lattice X] [Lattice Y] [Lattice Z]
variable {C D : Type} [Fintype C] [Fintype D]

/-- The last clause gives a common intermediate point bounded by the
join over c for *every* continuation t. -/
structure Bound (F : X → ℝ) (G : Y → ℝ) (R : C → X → Y → ℝ → Prop) : Prop where
  final_mono : Monotone G
  restrict : ∀ c x x' y e, x' ≤ x → R c x y e → R c x' y e
  enlarge : ∀ c x y y' e, y ≤ y' → R c x y e → R c x y' e
  join : ∀ c x x' y y' e e', R c x y e → R c x' y' e' → R c (x ⊔ x') (y ⊔ y') (e+e')
  cover : ∀ (T : Type) [Fintype T] [Nonempty T] (x : X) (y : C → T → Y) (e : C → T → ℝ),
    (∀ c t, R c x (y c t) (e c t)) →
    ∃ b : Y, (∀ t u, (∀ c, y c t ≤ u) → b ≤ u) ∧ F x ≤ G b + ∑ c, ∑ t, e c t

def chain (R : C → X → Y → ℝ → Prop) (S : D → Y → Z → ℝ → Prop)
    (cd : C × D) (x : X) (z : Z) (e : ℝ) : Prop :=
  ∃ y a b, R cd.1 x y a ∧ S cd.2 y z b ∧ a + b = e

namespace Bound

variable {F : X → ℝ} {G : Y → ℝ} {H : Z → ℝ}
    {R : C → X → Y → ℝ → Prop} {S : D → Y → Z → ℝ → Prop}

theorem aggregate (h : Bound F G R) (c : C) {T : Type} (x : T → X) (y : T → Y)
    (e : T → ℝ) (hr : ∀ t, R c (x t) (y t) (e t)) (s : Finset T) (hs : s.Nonempty) :
    R c (s.sup' hs x) (s.sup' hs y) (∑ t ∈ s, e t) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (not_nonempty_empty hs).elim
  | @insert t s ht ih =>
    by_cases hh : s.Nonempty
    · rw [sup'_insert hh, sup'_insert hh, sum_insert ht]
      exact h.join _ _ _ _ _ _ _ (hr t) (ih hh)
    · simpa [not_nonempty_iff_eq_empty.mp hh] using hr t

/-- A successive choice of two orders is indexed by the Cartesian product.
No common optimizer for the two steps or the different paths is assumed. -/
theorem comp [Nonempty C] [Nonempty D] (h : Bound F G R) (k : Bound G H S) : Bound F H (chain R S) where
  final_mono := k.final_mono
  restrict := by
    rintro cd x x' z e hxx ⟨y,a,b,hr,hs,he⟩
    exact ⟨y,a,b,h.restrict _ _ _ _ _ hxx hr,hs,he⟩
  enlarge := by
    rintro cd x z z' e hzz ⟨y,a,b,hr,hs,he⟩
    exact ⟨y,a,b,hr,k.enlarge _ _ _ _ _ hzz hs,he⟩
  join := by
    rintro cd x x' z z' e e' ⟨y,a,b,hr,hs,he⟩ ⟨y',a',b',hr',hs',he'⟩
    exact ⟨y ⊔ y',a+a',b+b',h.join _ _ _ _ _ _ _ hr hr',k.join _ _ _ _ _ _ _ hs hs',
      by rw [← he, ← he', add_add_add_comm]⟩
  cover := by
    intro T _ _ x z e hh
    have hw : ∀ c d t, ∃ y a b, R c x y a ∧ S d y (z (c,d) t) b ∧ a+b=e (c,d) t :=
      fun c d t ↦ hh (c,d) t
    choose y a b hr hs he using hw
    obtain ⟨m,hm,hcost⟩ := h.cover (D × T) x (fun c dt ↦ y c dt.1 dt.2)
      (fun c dt ↦ a c dt.1 dt.2) (fun c dt ↦ hr c dt.1 dt.2)
    let Z' := fun d t ↦ univ.sup' univ_nonempty (fun c ↦ z (c,d) t)
    have hs' : ∀ d t, S d m (Z' d t) (∑ c, b c d t) := by
      intro d t
      refine k.restrict _ _ _ _ _ ?_ (k.aggregate d (fun c ↦ y c d t)
        (fun c ↦ z (c,d) t) (fun c ↦ b c d t) (fun c ↦ hs c d t) univ univ_nonempty)
      exact hm (d,t) _ (fun c ↦ le_sup' (fun c ↦ y c d t) (mem_univ c))
    obtain ⟨o,ho,hout⟩ := k.cover T m Z' (fun d t ↦ ∑ c, b c d t) hs'
    refine ⟨o, fun t u hu ↦ ho t u (fun d ↦ sup'_le _ _ (fun c _ ↦ hu (c,d))), ?_⟩
    have he' : (∑ cd : C × D, ∑ t : T, e cd t) =
        (∑ c, ∑ dt : D × T, a c dt.1 dt.2) + ∑ d, ∑ t, ∑ c, b c d t := by
      simp only [Fintype.sum_prod_type, ← he, sum_add_distrib]
      congr 1
      rw [sum_comm]
      exact sum_congr rfl (fun d _ ↦ sum_comm)
    rw [he']
    linarith only [hcost,hout]

theorem finish (h : Bound F G R) (x : X) (y : Y) (e : C → ℝ) (hr : ∀ c, R c x y (e c)) :
    F x ≤ G y + ∑ c, e c := by
  obtain ⟨m,hm,hcost⟩ := h.cover Unit x (fun _ _ ↦ y) (fun c _ ↦ e c) (fun c _ ↦ hr c)
  simp only [Fintype.sum_unique] at hcost
  exact hcost.trans (add_le_add_left (h.final_mono (hm () y fun _ ↦ le_rfl)) _)

end Bound
end ATG

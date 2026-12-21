module

public import DegreeInvariants.SplitPrices

/-!
# Exact separated rectangles for the minor formula

This is the separation condition needed in the clipping proof.
It is deduced from the original increment bound and the discrete
norm. No quotient matrix or saturation oracle is assumed.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Grid
open Diagonal Filter Topology

variable {J : Type} {H : Set J} {x y z w : J → ℝ} {R : ℝ}
open scoped Classical

theorem split_inside (hr : 0 ≤ R)
    (sx : split R H x) (sy : split R H y) (sz : split R H z) (sw : split R H w)
    (hh : ∀ i ∈ H, x i = z i ∧ y i = w i)
    (hl : ∀ i ∉ H, x i = y i ∧ z i = w i)
    {s t : ℝ} (hs : s ∈ unitRange) (ht : t ∈ unitRange) :
    split R H (tile H x w s t) := by
  intro i hi j hj
  obtain ⟨hji,hjy⟩ := hl j hj
  obtain ⟨hix,hiw⟩ := hh i hi
  have hy := sy i hi j hj
  have hz := sz i hi j hj
  rw [← hji,hiw] at hy
  rw [hjy,← hix] at hz
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (tile_between H hs ht j).2 hr) ?_
  refine lt_of_lt_of_le ?_ (tile_between H hs ht i).1
  rcases le_total (x j) (w j) with he|he
  · rw [max_eq_right he]
    exact lt_min hz (sw i hi j hj)
  rw [max_eq_left he]
  exact lt_min (sx i hi j hj) hy

variable {O I : Type} [CommRing O] [Fintype I] [Nonempty I] [Fintype J] [DecidableEq J]
  {g : Integral O} {V : Matrix I J O} {Q : ℝ} {D : ℕ}

theorem matrix_split (depth : Depth g V (Q^D)) (hq : 1 < Q) (hg : discrete g Q)
    (hx : pos x) (hw : pos w) (sx : split (Q^D) H x) (sy : split (Q^D) H y)
    (sz : split (Q^D) H z) (sw : split (Q^D) H w)
    (hh : ∀ i ∈ H, x i = z i ∧ y i = w i) (hl : ∀ i ∉ H, x i = y i ∧ z i = w i) :
    quoteMass g V x + quoteMass g V w = quoteMass g V y + quoteMass g V z := by
  let W := tile H x w
  have e0 : W 0 0 = x := by ext i; simp [W,tile,along]
  have e1 : W 1 1 = w := by ext i; simp [W,tile,along]
  have ey : W 1 0 = y := by
    funext i
    by_cases h : i ∈ H
    · simp [W,tile,along,h,(hh i h).2]
    simp [W,tile,along,h,(hl i h).1]
  have ez : W 0 1 = z := by
    funext i
    by_cases h : i ∈ H
    · simp [W,tile,along,h,(hh i h).1]
    simp [W,tile,along,h,(hl i h).2]
  have hp (s t) (hs : s ∈ unitRange) (ht : t ∈ unitRange) : pos (W s t) :=
    tile_pos H hx hw hs ht
  suffices quoteMass g V (W 0 0) + quoteMass g V (W 1 1) =
      quoteMass g V (W 0 1) + quoteMass g V (W 1 0) by
    rw [e0,e1,ey,ez,add_comm (quoteMass g V z)] at this
    exact this
  apply rectangles_eq (fun a b ↦ quoteMass g V (W a b))
  intro s hs t ht
  have hr := pow_nonneg (zero_le_one.trans hq.le) D
  have h := split_inside hr sx sy sz sw hh hl hs ht
  filter_upwards [split_corner hq s t (hp _ _ hs ht) h] with a ha h1 h2
  obtain ⟨h1l,h1r⟩ := And.intro (unit_min hs h1) (unit_max hs h1)
  obtain ⟨h2l,h2r⟩ := And.intro (unit_min ht h2) (unit_max ht h2)
  have he := compatible_add depth hg hq (hp _ _ h1l h2l) (hp _ _ h1r h2r) ha.1
  have he' := compatible_add depth hg hq (hp _ _ h1l h2r) (hp _ _ h1r h2l) ha.2
  exact he.symm.trans ((congrArg (quoteMass g V) (tile_add H x w _ _ _ _)).trans he')

end DegreeInvariants.Grid

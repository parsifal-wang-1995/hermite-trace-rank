module

public import DegreeInvariants.PriceCorners
public import DegreeInvariants.PriceEnvelope

/-!
# Submodularity of the priced matrix function

On an ordered rectangle the diagonal pair of corners is compatible
on small boxes with a prescribed corner. Convexity then proves the
local inequality. The transitive extension gives the full result.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Grid
open Diagonal Filter Topology
open scoped Classical

variable {J : Type} [Fintype J] {x y : J → ℝ}

theorem unit_min {a b : ℝ} (ha : a ∈ unitRange) (hb : b ∈ unitRange) :
    min a b ∈ unitRange := ⟨le_min ha.1 hb.1,(min_le_left _ _).trans ha.2⟩

theorem unit_max {a b : ℝ} (ha : a ∈ unitRange) (hb : b ∈ unitRange) :
    max a b ∈ unitRange := ⟨ha.1.trans (le_max_left _ _),max_le ha.2 hb.2⟩

variable {O I : Type} [CommRing O] [Fintype I] [Nonempty I] [Nonempty J]
  [DecidableEq J] {g : Integral O} {z : O} {V : Matrix I J O} {Q : ℝ} {D : ℕ}

theorem matrix_sub (p : Laws g z) (depth : Depth g V (Q^D)) (hq : 1 < Q)
    (hg : discrete g Q) (hx : pos x) (hy : pos y) :
    quoteMass g V (x ⊓ y) + quoteMass g V (x ⊔ y) ≤ quoteMass g V x + quoteMass g V y := by
  let H := {i | x i ≤ y i}
  let W := tile H (x ⊓ y) (x ⊔ y)
  have w0 : W 0 0 = x ⊓ y := by ext i; simp [W,tile,along]
  have w1 : W 1 1 = x ⊔ y := by ext i; simp [W,tile,along]
  have e1 : W 0 1 = x := by
    funext i
    by_cases he : x i ≤ y i
    · simp [W,tile,H,along,he]
    simp [W,tile,H,along,he,sup_eq_left.mpr (le_of_not_ge he)]
  have e2 : W 1 0 = y := by
    funext i
    by_cases he : x i ≤ y i
    · simp [W,tile,H,along,he]
    simp [W,tile,H,along,he,inf_eq_right.mpr (le_of_not_ge he)]
  have goal := rectangles_le (fun a b ↦ quoteMass g V (W a b))
  have hp (s t) (hs : s ∈ unitRange) (ht : t ∈ unitRange) : pos (W s t) :=
    tile_pos H (pos_min hx hy) (pos_max hx) hs ht
  have cmp : x ⊓ y ≤ x ⊔ y := inf_le_left.trans le_sup_left
  suffices quoteMass g V (W 0 0) + quoteMass g V (W 1 1) ≤
      quoteMass g V (W 0 1) + quoteMass g V (W 1 0) by
    simpa only [w0,w1,e1,e2] using this
  apply goal
  intro s hs t ht
  filter_upwards [regular_corner H (zero_lt_one.trans hq) D cmp s t] with a ha h1 h2
  obtain ⟨h1l,h1r⟩ := And.intro (unit_min hs h1) (unit_max hs h1)
  obtain ⟨h2l,h2r⟩ := And.intro (unit_min ht h2) (unit_max ht h2)
  have he := compatible_add depth hg hq (hp _ _ h1l h2l) (hp _ _ h1r h2r) ha
  have hw : W (min s a.1) (min t a.2) + W (max s a.1) (max t a.2) =
      W (min s a.1) (max t a.2) + W (max s a.1) (min t a.2) := tile_add _ _ _ _ _ _ _
  exact he.symm.le.trans ((congrArg (quoteMass g V) hw).le.trans
    ((envelope p V).add (hp _ _ h1l h2r) (hp _ _ h1r h2l)))

end DegreeInvariants.Grid

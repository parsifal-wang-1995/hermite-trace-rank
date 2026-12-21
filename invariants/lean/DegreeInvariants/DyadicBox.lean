module

public import DegreeInvariants.IntegerLists

/-!
# Outward rounding of real intervals on a dyadic grid

Every computed endpoint is an integer in units of 2^(-512). The
semantics lives over the reals. Multiplication and division are rounded
outwards. The interval checks do not use a floating point primitive.
-/

@[expose] public section
namespace DegreeInvariants.Eliminant

structure Box where
  lo : ℤ
  hi : ℤ
  deriving Repr

namespace Box

def grid : ℤ := 2^512

def lift (k : ℤ) : Box := ⟨k * grid,k * grid⟩

def point (k : ℤ) : Box := ⟨k,k⟩

instance : Add Box := ⟨fun b c ↦ ⟨b.lo+c.lo,b.hi+c.hi⟩⟩
instance : Neg Box := ⟨fun b ↦ ⟨-b.hi,-b.lo⟩⟩
instance : Sub Box := ⟨fun b c ↦ b + -c⟩

def times (a b : Box) : Box :=
  let p := a.lo*b.lo
  let q := a.lo*b.hi
  let u := a.hi*b.lo
  let v := a.hi*b.hi
  ⟨min (min p q) (min u v) / grid, -(-max (max p q) (max u v) / grid)⟩

instance : Mul Box := ⟨times⟩

def positiveInverse (a : Box) : Box :=
  ⟨grid^2/a.hi,-(-(grid^2)/a.lo)⟩

instance : Inv Box := ⟨fun a ↦ if 0 < a.lo then a.positiveInverse else -(-a).positiveInverse⟩

def apart (a : Box) : Bool := decide (0 < a.lo ∨ a.hi < 0)
def positive (a : Box) : Bool := decide (0 < a.lo)

def horner (a : Box) : U → Box
  | [] => lift 0
  | c::p => lift c + a * a.horner p

noncomputable section
variable {a b : Box} {x y : ℝ}

def holds (a : Box) (x : ℝ) := (a.lo : ℝ) ≤ x*grid ∧ x*grid ≤ a.hi

def real (k : ℤ) : ℝ := k / (grid:ℝ)

theorem grid_pos : 0 < (grid:ℝ) := by
  have h : 0 < grid := by unfold grid; positivity
  exact_mod_cast h

theorem at_point (k : ℤ) : (point k).holds (real k) := by
  simp [holds,point,real,div_mul_cancel₀ _ grid_pos.ne']

theorem inside (h : x ∈ Set.Icc (real a.lo) (real a.hi)) : a.holds x :=
  ⟨(div_le_iff₀ grid_pos).mp h.1,(le_div_iff₀ grid_pos).mp h.2⟩

theorem lift_ok (k : ℤ) : (lift k).holds k := by simp [holds,lift]

theorem holds.plus (hx : a.holds x) (hy : b.holds y) : (a+b).holds (x+y) := by
  change ((↑(a.lo+b.lo) : ℝ) ≤ (x+y)*grid ∧ (x+y)*grid ≤ ↑(a.hi+b.hi))
  rw [Int.cast_add,Int.cast_add,add_mul]
  exact ⟨add_le_add hx.1 hy.1,add_le_add hx.2 hy.2⟩

theorem holds.minus (hx : a.holds x) : (-a).holds (-x) := by
  change ((↑(-a.hi) : ℝ) ≤ -x*grid ∧ -x*grid ≤ ↑(-a.lo))
  rw [Int.cast_neg,Int.cast_neg,neg_mul]
  exact ⟨neg_le_neg hx.2,neg_le_neg hx.1⟩

theorem holds.sub (hx : a.holds x) (hy : b.holds y) : (a-b).holds (x-y) := by
  rw [sub_eq_add_neg]
  exact hx.plus hy.minus

private theorem extremes {l r m n : ℝ} (hl : l ≤ x) (hr : x ≤ r)
    (hm : m ≤ y) (hn : y ≤ n) :
    min (min (l*m) (l*n)) (min (r*m) (r*n)) ≤ x*y ∧
    x*y ≤ max (max (l*m) (l*n)) (max (r*m) (r*n)) := by
  have ends (t : ℝ) : min (t*m) (t*n) ≤ t*y ∧ t*y ≤ max (t*m) (t*n) := by
    rcases le_total 0 t with h|h
    · exact ⟨min_le_of_left_le (mul_le_mul_of_nonneg_left hm h),
        le_max_of_le_right (mul_le_mul_of_nonneg_left hn h)⟩
    exact ⟨min_le_of_right_le (mul_le_mul_of_nonpos_left hn h),
      le_max_of_le_left (mul_le_mul_of_nonpos_left hm h)⟩
  rcases le_total 0 y with h|h
  · exact ⟨min_le_of_left_le ((ends l).1.trans (mul_le_mul_of_nonneg_right hl h)),
      le_max_of_le_right ((mul_le_mul_of_nonneg_right hr h).trans (ends r).2)⟩
  exact ⟨min_le_of_right_le ((ends r).1.trans (mul_le_mul_of_nonpos_right hr h)),
    le_max_of_le_left ((mul_le_mul_of_nonpos_right hl h).trans (ends l).2)⟩

private theorem floor_bound (l : ℤ) {k : ℤ} (hk : 0 < (k : ℝ)) :
    ((l / k : ℤ) : ℝ) * k ≤ l := by
  have hn : 0 < k := by exact_mod_cast hk
  exact_mod_cast Int.ediv_mul_le l hn.ne'

private theorem ceiling_bound (l : ℤ) {k : ℤ} (hk : 0 < (k : ℝ)) :
    (l:ℝ) ≤ ((-(-l / k) : ℤ) : ℝ) * k := by
  have h := floor_bound (-l) hk
  rw [Int.cast_neg] at h
  rw [Int.cast_neg,neg_mul]
  linarith

theorem holds.mul (hx : a.holds x) (hy : b.holds y) : (a*b).holds (x*y) := by
  have e := extremes hx.1 hx.2 hy.1 hy.2
  rw [show x*(grid:ℝ)*(y*grid) = x*y*grid*grid by ring] at e
  change (times a b).holds (x*y)
  unfold holds times
  dsimp only
  constructor
  · apply le_of_mul_le_mul_right _ grid_pos
    refine (floor_bound _ grid_pos).trans ?_
    simp only [Int.cast_min,Int.cast_mul]
    exact e.1
  apply le_of_mul_le_mul_right _ grid_pos
  refine le_trans ?_ (ceiling_bound _ grid_pos)
  simp only [Int.cast_max,Int.cast_mul]
  exact e.2

theorem holds.pos (hx : a.holds x) (h : a.positive) : 0 < x := by
  have hl : 0 < a.lo := of_decide_eq_true h
  have hm : 0 < (a.lo:ℝ) := by exact_mod_cast hl
  exact pos_of_mul_pos_left (hm.trans_le hx.1) grid_pos.le

theorem holds.neg (hx : a.holds x) (ha : a.apart) (h : ¬a.positive) : x < 0 := by
  have h0 : 0 < a.lo ∨ a.hi < 0 := of_decide_eq_true ha
  have hn : a.hi < 0 := h0.resolve_left fun he ↦ h (decide_eq_true he)
  have hm : (-a).positive := decide_eq_true (neg_pos.mpr hn)
  exact neg_pos.mp (hx.minus.pos hm)

theorem holds.ne (hx : a.holds x) (ha : a.apart) : x ≠ 0 := by
  by_cases h : a.positive
  · exact (hx.pos h).ne'
  exact (hx.neg ha h).ne

private theorem positive_inv (hx : a.holds x) (h : 0 < a.lo) :
    a.positiveInverse.holds x⁻¹ := by
  have h₁ : 0 < (a.lo:ℝ) := by exact_mod_cast h
  have h₂ := h₁.trans_le (hx.1.trans hx.2)
  have h₃ := h₁.trans_le hx.1
  have h₄ := hx.pos (decide_eq_true h)
  have e : (grid:ℝ)^2 / (x*grid) = x⁻¹ * grid := by
    have := grid_pos
    field_simp
  unfold holds positiveInverse
  dsimp only
  rw [← e]
  constructor
  · apply le_trans _ (div_le_div_of_nonneg_left (sq_nonneg _) h₃ hx.2)
    apply (le_div_iff₀ h₂).mpr
    rw [← Int.cast_pow]
    exact floor_bound (grid^2) h₂
  apply le_trans (div_le_div_of_nonneg_left (sq_nonneg _) h₁ hx.1)
  apply (div_le_iff₀ h₁).mpr
  rw [← Int.cast_pow]
  exact ceiling_bound (grid^2) h₁

theorem holds.inv (hx : a.holds x) (h : a.apart) : (a⁻¹).holds x⁻¹ := by
  change (if 0 < a.lo then a.positiveInverse else -(-a).positiveInverse).holds _
  split
  next hp => exact positive_inv hx hp
  next hp =>
    have hn : a.hi < 0 := (show 0 < a.lo ∨ a.hi < 0 from of_decide_eq_true h).resolve_left hp
    simpa using (positive_inv hx.minus (neg_pos.mpr hn)).minus

theorem holds.horner (hx : a.holds x) (p : U) : (a.horner p).holds (val x p) := by
  induction p with
  | nil => simpa [Box.horner] using lift_ok 0
  | cons c p ih =>
    rw [Box.horner,val_cons]
    exact (lift_ok c).plus (hx.mul ih)

end
end Box
end DegreeInvariants.Eliminant

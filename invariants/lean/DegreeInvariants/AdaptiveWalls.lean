module

public import DegreeInvariants.CopyWindows
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Adaptive measurements on two branches

The signed first moment of the scalar wall polynomial fixes the wall
without assuming different total charges. A median test discards at
least half of the surviving candidates. The line-intersection test
identifies a sector between the endpoints of a gap.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Adaptive
open Finset

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Laurent exponents, with repetition allowed. Each side supplies all its terms. -/
def moment (a : I → ℤ) (b : J → ℤ) (c d k : ℤ) : ℤ :=
  let U := (Fintype.card I:ℤ)*c
  let V := (Fintype.card J:ℤ)*d
  ∑ i, (U*a i + V*(a i+k)) + ∑ j, (U*(b j-k) + V*b j)

def order (a : I → ℤ) (b : J → ℤ) := (∑ i, a i) + ∑ j, b j

theorem first_moment (a : I → ℤ) (b : J → ℤ) (c d k : ℤ) :
    moment a b c d k =
      ((Fintype.card I:ℤ)*c+(Fintype.card J:ℤ)*d)*order a b +
          (Fintype.card I:ℤ)*Fintype.card J*(d-c)*k := by
  simp only [moment,order,sum_add_distrib,mul_add,mul_sub,sum_sub_distrib,
    ← mul_sum,sum_const,card_univ,nsmul_eq_mul]
  ring

variable [Nonempty I] [Nonempty J]

theorem signed_index {a a' : I → ℤ} {b b' : J → ℤ} {c d k l : ℤ}
    (hc : c ≠ d) (ho : order a b = order a' b')
    (hr : moment a b c d k = moment a' b' c d l) : k = l := by
  rw [first_moment, first_moment, ho] at hr
  have h₁ : (0:ℤ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have h₂ : (0:ℤ) < Fintype.card J := by exact_mod_cast Fintype.card_pos
  exact mul_left_cancel₀ (mul_ne_zero (mul_pos h₁ h₂).ne' (sub_ne_zero.mpr hc.symm))
    (add_left_cancel hr)

theorem halves {K : Type*} {T S : Finset K} {f : K → ℝ} {m r q : ℝ}
    (hq : 0 < q) (hm : q*m < r)
    (hc : 2*(S.filter (fun x ↦ m < f x)).card ≤ S.card)
    (ht : T ⊆ S) (hs : ∀ t ∈ T, r ≤ q*f t) :
    2*T.card ≤ S.card := by
  have h : T ⊆ S.filter (fun x ↦ m < f x) := by
    intro t h
    exact mem_filter.mpr ⟨ht h,lt_of_mul_lt_mul_left (hm.trans_le (hs t h)) hq.le⟩
  exact (Nat.mul_le_mul_left 2 (card_le_card h)).trans hc

theorem halves_right {K : Type*} {T S : Finset K} {f : K → ℝ} {m r q : ℝ}
    (hm : q*r < m)
    (hc : 2*(S.filter (fun x ↦ f x < m)).card ≤ S.card)
    (ht : T ⊆ S) (hs : ∀ t ∈ T, f t ≤ q*r) :
    2*T.card ≤ S.card := by
  have h : T ⊆ S.filter (fun x ↦ f x < m) := by
    intro t h
    exact mem_filter.mpr ⟨ht h,(hs t h).trans_lt hm⟩
  exact (Nat.mul_le_mul_left 2 (card_le_card h)).trans hc

/-- At the first wall h and last wall k the two extreme lines are
strictly ordered in opposite ways if an intermediate piece exists. -/
theorem crossing {a b c d h k : ℝ} (hs : b < d)
    (hh : c+d*h < a+b*h) (hk : a+b*k < c+d*k) :
    h < (a-c)/(d-b) ∧ (a-c)/(d-b) < k := by
  rw [lt_div_iff₀ (sub_pos.mpr hs),div_lt_iff₀ (sub_pos.mpr hs)]
  constructor <;> nlinarith

/-- The true minimizer lies between the two walls. The two implications
express the direction of the active slopes outside the gap. -/
theorem gap {x h k z y : ℝ} (hx : h < x) (hy : y < k)
    (hl : z < h → x ≤ z) (hr : k < z → z ≤ y) :
    h ≤ z ∧ z ≤ k := by
  constructor
  · by_contra! t
    exact t.not_ge (hx.le.trans (hl t))
  · by_contra! t
    exact t.not_ge ((hr t).trans hy.le)

end DegreeInvariants.Adaptive

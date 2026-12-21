module

public import DegreeInvariants.OddSplits
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The two moments that distinguish circular intervals

The measurement rows may be replaced by any linear combination.
For each difference, an affine function weakly positive on the
above-average coordinates and strictly negative elsewhere gives
a strict separation unless the vector is constant.
-/

@[expose] public section
namespace DegreeInvariants.Conductor.Splits
open Finset

def area (x y u v p q : ℝ) := (u-x)*(q-y)-(v-y)*(p-x)

/-- Three vertices in the same half of the polygon. -/
theorem parabola {M r s t : ℝ} (h : r < s) (k : s < t) :
    0 < area (M-r^2) r (M-s^2) s (M-t^2) t := by
  have he : area (M-r^2) r (M-s^2) s (M-t^2) t = (s-r)*(t-r)*(t-s) := by
    unfold area
    ring
  rw [he]
  exact mul_pos (mul_pos (sub_pos.mpr h) (sub_pos.mpr (h.trans k))) (sub_pos.mpr k)

/-- Two vertices in the first half and one in the opposite half. -/
theorem antipode {M r s t : ℝ} (hr : 0 ≤ r) (hs : r < s)
    (ht : 0 ≤ t) (hm : t^2 < M) :
    0 < area (M-r^2) r (M-s^2) s (-(M-t^2)) (-t) := by
  have he : area (M-r^2) r (M-s^2) s (-(M-t^2)) (-t) =
      (s-r)*(2*M-t^2+(r+s)*t+r*s) := by
    unfold area
    ring
  rw [he]
  have h := hr.trans hs.le
  exact mul_pos (sub_pos.mpr hs) (by
    linarith [sq_nonneg t,mul_nonneg (add_nonneg hr h) ht,mul_nonneg hr h])

theorem rotate (x y u v p q : ℝ) :
    area x y u v p q = area u v p q x y := by
  unfold area
  ring

theorem negate (x y u v p q : ℝ) :
    area (-x) (-y) (-u) (-v) (-p) (-q) = area x y u v p q := by
  unfold area
  ring

variable {I J : Type*} [Fintype I] [Fintype J]

def moment (x d : I → ℝ) := ∑ i, x i * d i

theorem combine {g : J → I → ℝ} {x d : I → ℝ}
    (h : ∀ j, moment (g j) d = 0)
    (a : J → ℝ) (hx : ∀ i, x i = ∑ j, a j*g j i) :
    moment x d = 0 := by
  simp only [moment,hx,sum_mul,mul_assoc]
  rw [sum_comm]
  refine sum_eq_zero fun j _ ↦ ?_
  rw [← mul_sum,show ∑ i, g j i * d i = 0 from h j,mul_zero]

def Separated (x y : I → ℝ) (S : Set I) : Prop :=
  ∃ a b c : ℝ, (∀ i ∈ S, 0 ≤ a*x i + b*y i + c) ∧
      ∀ i ∉ S, a*x i + b*y i + c < 0

omit [Fintype I] in
/-- A chord whose interior side contains precisely the intermediate
vertices of an interval gives an affine separator. -/
theorem chord {x y : I → ℝ} {S : Set I} {i j : I}
    (h : ∀ k ∈ S, area (x i) (y i) (x j) (y j) (x k) (y k) ≤ 0)
    (g : ∀ k ∉ S, 0 < area (x i) (y i) (x j) (y j) (x k) (y k)) :
    Separated x y S := by
  refine ⟨y j-y i,x i-x j,x j*y i-y j*x i,?_,?_⟩
  · intro k hk
    have := h k hk
    unfold area at this
    linarith
  intro k hk
  have := g k hk
  unfold area at this
  linarith

theorem separate {x y d : I → ℝ} {m : ℝ}
    (hx : ∑ i, x i = 0) (hy : ∑ i, y i = 0)
    (hm : ∑ i, (d i - m) = 0)
    (h₁ : moment x d = 0) (h₂ : moment y d = 0)
    (hp : Separated x y {i | m < d i}) :
    ∀ i, d i = m := by
  obtain ⟨a,b,c,ha,hb⟩ := hp
  let F := fun i ↦ a*x i+b*y i+c
  have h (z : I → ℝ) (h₃ : ∑ i, z i = 0) (h₄ : moment z d = 0) :
      ∑ i, z i*(d i-m) = 0 := by
    unfold moment at h₄
    simp only [mul_sub,sum_sub_distrib,← sum_mul,h₃,h₄,zero_mul,sub_zero]
  have hz : ∑ i, F i*(d i-m) = 0 := by
    simp only [F,add_mul,mul_assoc,sum_add_distrib,← mul_sum,h x hx h₁,h y hy h₂,hm,mul_zero,
      add_zero]
  have hn (i : I) : 0 ≤ F i*(d i-m) := by
    rcases lt_or_ge m (d i) with e|e
    · exact mul_nonneg (ha i e) (sub_nonneg.mpr e.le)
    · exact mul_nonneg_of_nonpos_of_nonpos (hb i (not_lt.mpr e)).le (sub_nonpos.mpr e)
  have lo (i : I) : m ≤ d i := by
    by_contra! e
    have ht := mul_pos_of_neg_of_neg (hb i (not_lt.mpr e.le)) (sub_neg.mpr e)
    have hh := (sum_eq_zero_iff_of_nonneg (fun j _ ↦ hn j)).mp hz i (mem_univ i)
    exact (ne_of_gt ht) hh
  intro i
  have eq := (sum_eq_zero_iff_of_nonneg
    (fun j (_ : j ∈ univ) ↦ sub_nonneg.mpr (lo j))).mp hm i (mem_univ i)
  exact sub_eq_zero.mp eq

end DegreeInvariants.Conductor.Splits

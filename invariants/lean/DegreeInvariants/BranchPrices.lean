module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-!
# Weighted repetitions and a positive support function

Each branch has size e i. A single repetition vector c gives a squared
midpoint reading in product form. The price is an arbitrary positive
vector. We prove exact reverse duality and a quantitative approximation
for an upward rounding of a supporting vector.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.BranchPrices
open Finset

variable {I : Type*} [Fintype I]
variable {M : (I → ℝ) → ℝ} {e a l x y c : I → ℝ} {z : ℝ}

def Pos (x : I → ℝ) := ∀ i, 0 < x i

def pair (a x : I → ℝ) := ∑ i, a i*x i

def cost (e c x : I → ℝ) := ∑ i, e i*c i/x i

structure Active (M : (I → ℝ) → ℝ) (a x : I → ℝ) : Prop where
  slope : Pos a
  price : Pos x
  support : ∀ y, Pos y → pair a y ≤ M y
  value : pair a x = M x

def trials (M : (I → ℝ) → ℝ) (e c : I → ℝ) :=
  {v | ∃ y, Pos y ∧ v = M y * cost e c y}

/-- c need not be integral. A common multiple clears denominators. -/
def copies (e l x : I → ℝ) := fun i ↦ l i*(x i)^2/e i

omit [Fintype I] in
theorem copies_pos (he : Pos e) (hl : Pos l) (hx : Pos x) :
    Pos (copies e l x) := fun i ↦ div_pos (mul_pos (hl i) (sq_pos_of_pos (hx i))) (he i)

theorem cost_eq (he : Pos e) (hx : Pos x) :
    cost e (copies e l x) x = pair l x := by
  unfold cost copies pair
  refine sum_congr rfl (fun i _ ↦ ?_)
  have := he i
  have := hx i
  field_simp

theorem Active.floor (ha : Active M a x) (he : Pos e) (hl : ∀ i, a i ≤ l i)
    (hy : Pos y) : (M x)^2 ≤ M y * cost e (copies e l x) y := by
  let f := fun i ↦ a i*y i
  let g := fun i ↦ e i*copies e l x i/y i
  have hf (i : I) (_ : i ∈ univ) : 0 ≤ f i := (mul_pos (ha.slope i) (hy i)).le
  have hl' : Pos l := fun i ↦ (ha.slope i).trans_le (hl i)
  have hg (i : I) (_ : i ∈ univ) : 0 ≤ g i :=
    (div_pos (mul_pos (he i) (copies_pos he hl' ha.price i)) (hy i)).le
  have hc (i : I) (_ : i ∈ univ) : (a i*x i)^2 ≤ f i*g i := by
    have hi := he i
    have hj := hy i
    have hh : f i*g i = a i*l i*(x i)^2 := by
      dsimp only [f,g,copies]
      field_simp
    rw [hh,mul_pow,sq (a i)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hl i) (ha.slope i).le) (sq_nonneg _)
  rw [← ha.value]
  exact (sum_sq_le_sum_mul_sum_of_sq_le_mul univ hf hg hc).trans
    (mul_le_mul_of_nonneg_right (ha.support y hy) (sum_nonneg hg))

theorem Active.expose (ha : Active M a x) (he : Pos e) :
    IsLeast (trials M e (copies e a x)) ((M x)^2) := by
  constructor
  · exact ⟨x, ha.price, by rw [cost_eq he ha.price,ha.value,sq]⟩
  rintro v ⟨y,hy,rfl⟩
  exact ha.floor he (fun _ ↦ le_rfl) hy

theorem upper (hz : IsGLB (trials M e c) z) (hx : Pos x) :
    z ≤ M x * cost e c x := hz.1 ⟨x,hx,rfl⟩

variable [Nonempty I]

theorem cost_pos (he : Pos e) (hc : Pos c) (hx : Pos x) :
    0 < cost e c x :=
  sum_pos (fun i _ ↦ div_pos (mul_pos (he i) (hc i)) (hx i)) univ_nonempty

/-- The reverse direction of the pricing formula, including attainment. -/
theorem recover (ha : Active M a x) (he : Pos e) (Z : (I → ℝ) → ℝ)
    (hZ : ∀ c, Pos c → IsGLB (trials M e c) (Z c)) :
    IsGreatest {u | ∃ c, Pos c ∧ u = Z c/cost e c x} (M x) := by
  constructor
  · have h := copies_pos he ha.slope ha.price
    refine ⟨_,h,?_⟩
    have hx := cost_pos he h ha.price
    rw [(hZ _ h).unique (ha.expose he).isGLB]
    apply (eq_div_iff hx.ne').mpr
    rw [cost_eq he ha.price,ha.value,sq]
  rintro u ⟨c,hc,rfl⟩
  exact (div_le_iff₀ (cost_pos he hc ha.price)).mpr (upper (hZ c hc) ha.price)

/-- A finite grid gives a certified enclosure without a bound on orders. -/
theorem rounded (ha : Active M a x) (he : Pos e) (hl : ∀ i, a i ≤ l i)
    (hz : IsGLB (trials M e (copies e l x)) z) :
    z/pair l x ≤ M x ∧ M x-z/pair l x ≤ pair l x-M x := by
  have hp : 0 < pair l x := sum_pos (fun i _ ↦
    mul_pos ((ha.slope i).trans_le (hl i)) (ha.price i)) univ_nonempty
  have h₁ := upper hz ha.price
  rw [cost_eq he ha.price] at h₁
  have h₂ : (M x)^2 ≤ z := by
    apply hz.2
    rintro v ⟨y,hy,rfl⟩
    exact ha.floor he hl hy
  refine ⟨(div_le_iff₀ hp).mpr h₁,?_⟩
  rw [sub_le_comm,le_div_iff₀ hp]
  nlinarith [sq_nonneg (pair l x-M x)]

end DegreeInvariants.BranchPrices

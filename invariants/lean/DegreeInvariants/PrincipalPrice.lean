module

public import DegreeInvariants.PrincipalBases
public import Mathlib.Analysis.Real.Sqrt

/-!
# The midpoint formula and its equality case

For a filtered constant matrix the priced Smith mass is the support
function of its weighted rank polytope. We take this reduction as input.
The reciprocal prices are free positive real variables. The sharp
upper bound and its equality criterion are proved without calculus.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Principal
open Finset

variable {J : Type*} {r : Finset J → ℝ} {S : Finset J} {x : J → ℝ}

/-- The upper bounds on twice the objective are tested against *all*
feasible vectors. Negative coordinates do not affect the maximum. -/
def trials (r : Finset J → ℝ) (S : Finset J) : Set ℝ :=
  {z | ∃ d : J → ℝ, (∀ i ∈ S, 0 < d i) ∧
    ∀ y, Feasible r S y → ∑ i ∈ S, (1 / d i * y i + d i) ≤ 2 * z}

theorem tangent {a d : ℝ} (ha : 0 ≤ a) (hd : 0 < d) :
    2 * Real.sqrt a ≤ 1/d*a + d := by
  have h := sq_nonneg (Real.sqrt a - d)
  rw [sub_sq,Real.sq_sqrt ha] at h
  field_simp
  nlinarith

theorem tangent_exact {a : ℝ} (ha : 0 < a) :
    1 / Real.sqrt a * a + Real.sqrt a = 2 * Real.sqrt a := by
  have h := Real.sqrt_pos_of_pos ha
  field_simp
  nlinarith [Real.sq_sqrt ha.le]

theorem Base.midpoint (hx : Base r S x) (hp : ∀ i ∈ S, 0 < x i) :
    IsLeast (trials r S) (∑ i ∈ S, Real.sqrt (x i)) := by
  let d := fun i => Real.sqrt (x i)
  have hd (i : J) (hi : i ∈ S) : 0 < d i := Real.sqrt_pos_of_pos (hp i hi)
  constructor
  · refine ⟨d,hd,?_⟩
    intro y hy
    have su := hx.support hy (fun i => 1 / d i)
      (fun i hi => (one_div_pos.mpr (hd i hi)).le)
      (fun i hi j _ h => one_div_le_one_div_of_le (hd i hi) (Real.sqrt_le_sqrt h))
    rw [sum_add_distrib]
    apply le_trans (add_le_add_left su _)
    rw [← sum_add_distrib,mul_sum]
    exact le_of_eq (sum_congr rfl fun i hi => tangent_exact (hp i hi))
  · rintro z ⟨p,hp',h⟩
    have ge : 2 * ∑ i ∈ S, Real.sqrt (x i) ≤ 2 * z := by
      rw [mul_sum]
      exact le_trans (sum_le_sum fun i hi => tangent (hp i hi).le (hp' i hi))
        (h x hx.feasible)
    linarith

/-- Exact Jensen gap expressed as a sum of squares. -/
theorem gap (S : Finset J) (x : J → ℝ) (hx : ∀ i ∈ S, 0 ≤ x i)
    {c : ℝ} (hc : 0 ≤ c) (h : ∑ i ∈ S, x i = (S.card : ℝ)*c) :
    (∑ i ∈ S, (Real.sqrt (x i) - Real.sqrt c)^2) =
      2 * Real.sqrt c * ((S.card : ℝ) * Real.sqrt c - ∑ i ∈ S, Real.sqrt (x i)) := by
  have eq : (∑ i ∈ S, (Real.sqrt (x i) - Real.sqrt c)^2) =
      ∑ i ∈ S, (x i + c - (2 * Real.sqrt c)*Real.sqrt (x i)) := by
    apply sum_congr rfl
    intro i hi
    rw [sub_sq, Real.sq_sqrt (hx i hi), Real.sq_sqrt hc]
    ring
  rw [eq, sum_sub_distrib,sum_add_distrib, sum_const, nsmul_eq_mul, h, ← mul_sum]
  linarith [congrArg (fun z : ℝ => (S.card : ℝ) * z) (Real.sq_sqrt hc)]

theorem Base.upper_midpoint (hx : Base r S x) (hp : ∀ i ∈ S, 0 < x i)
    {c : ℝ} (hc : 0 < c) (total : r S = (S.card : ℝ)*c)
    {z : ℝ} (hz : IsGLB (trials r S) z) :
    z ≤ (S.card : ℝ)*Real.sqrt c := by
  rw [hz.unique (hx.midpoint hp).isGLB]
  have eq := gap S x (fun i hi => (hp i hi).le) hc.le (hx.full.trans total)
  have hn : 0 ≤ 2 * Real.sqrt c *
      ((S.card : ℝ) * Real.sqrt c - ∑ i ∈ S, Real.sqrt (x i)) :=
    (sum_nonneg fun _ _ => sq_nonneg _).trans_eq eq
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hn (by positivity))

/-- A single equality tests all the uniform density inequalities. -/
theorem Base.equality (hx : Base r S x) (hp : ∀ i ∈ S, 0 < x i)
    {c : ℝ} (hc : 0 < c) (total : r S = (S.card : ℝ)*c)
    {z : ℝ} (hz : IsGLB (trials r S) z) :
    z = (S.card : ℝ)*Real.sqrt c ↔ ∀ T ⊆ S, (T.card : ℝ)*c ≤ r T := by
  rw [hz.unique (hx.midpoint hp).isGLB]
  constructor
  · intro he
    have eq := gap S x (fun i hi => (hp i hi).le) hc.le (hx.full.trans total)
    rw [he,sub_self,mul_zero] at eq
    have same := (sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)).mp eq
    intro T ht
    apply le_trans _ (hx.feasible T ht)
    rw [← nsmul_eq_mul,← sum_const]
    refine le_of_eq (sum_congr rfl fun i hi => ?_)
    have hi' := ht hi
    have e := sub_eq_zero.mp (sq_eq_zero_iff.mp (same i hi'))
    rw [← Real.sq_sqrt hc.le,← Real.sq_sqrt (hp i hi').le,e]
  · intro hb
    have lo : (S.card : ℝ)*Real.sqrt c ≤ ∑ i ∈ S, Real.sqrt (x i) := by
      rw [← nsmul_eq_mul,← sum_const]
      exact sum_le_sum fun i hi => Real.sqrt_le_sqrt (hx.lower hb i hi)
    apply le_antisymm _ lo
    exact hx.upper_midpoint hp hc total (hx.midpoint hp).isGLB

end DegreeInvariants.Principal

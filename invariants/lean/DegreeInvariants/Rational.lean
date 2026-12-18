module

public import DegreeInvariants.Constant
public import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# The rational-function field and the original torus equations
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Sheets
open Polynomial
variable {F E L I : Type*} [Field F] [Field E] [Field L] [Fintype I]
  {J : I → Type*} [∀ i, Fintype (J i)]

namespace Data

/-- Point of the lifted equations in a field carrying the marked
coefficients via f. The parameter z is supplied independently. -/
def point (D : Data F J) (w : ∀ i, J i → ℕ) (h : ℕ)
    (f : F →+* E) (z : E) (y : I → E) : Prop :=
  (∀ v, y v ≠ 0) ∧ ∀ i,
    ∑ j, f (D.c i j) * (z ^ w i j * ∏ v, y v ^ D.α i j v) ^ h = 0

variable {D : Data F J} {w : ∀ i, J i → ℕ} {h : ℕ} {f : F →+* E} {z : E} {y : I → E}

theorem point.map (sol : D.point w h f z y) (g : E →+* L) :
    D.point w h (g.comp f) (g z) (fun i => g (y i)) := by
  refine ⟨fun i e => sol.1 i (g.injective (e.trans (map_zero g).symm)), fun i => ?_⟩
  simpa only [RingHom.comp_apply,map_sum,map_mul,map_pow,map_prod,map_zero]
    using congrArg g (sol.2 i)

private theorem clear_one (y : RatFunc F) (a d : ℕ) (le : a ≤ d) :
    algebraMap F[X] (RatFunc F) (y.num ^ a * y.denom ^ (d-a)) =
      y ^ a * algebraMap F[X] (RatFunc F) y.denom ^ d := by
  let t := algebraMap F[X] (RatFunc F)
  have e : t y.num = y * t y.denom :=
    (div_eq_iff (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero y))).mp (RatFunc.num_div_denom y)
  change t _ = _ * t _ ^ _
  rw [map_mul,map_pow,map_pow,e,mul_pow,mul_assoc,← pow_add,Nat.add_sub_of_le le]

theorem point.clear {u : I → RatFunc F} (sol : D.point w h RatFunc.C RatFunc.X u) :
    D.cleared w h (fun v => (u v).num) (fun v => (u v).denom) := by
  let t := algebraMap F[X] (RatFunc F)
  let B := ∏ v, t (u v).denom ^ D.d v
  have e (i : I) (j : J i) :
      t (term (D.α i j) D.d (fun v => (u v).num) (fun v => (u v).denom)) =
      (∏ v, u v ^ D.α i j v) * B := by
    rw [term,map_prod]
    simp only [t,fun v => clear_one (u v) _ _ (D.bound i j v),Finset.prod_mul_distrib]
    rfl
  intro i
  apply RatFunc.algebraMap_injective F
  change t _ = t 0
  rw [map_sum,map_zero]
  calc
    _ = (∑ j, RatFunc.C (D.c i j) *
      (RatFunc.X ^ w i j * ∏ v, u v ^ D.α i j v) ^ h) * B ^ h := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul,map_pow,map_mul,e,map_pow,← mul_assoc,mul_pow]
      simp only [t,RatFunc.algebraMap_C,RatFunc.algebraMap_X,mul_assoc]
    _ = 0 := by rw [sol.2 i, zero_mul]

variable [∀ i, Nonempty (J i)] [CharZero F] [IsAlgClosed F]

/-- The obstruction for actual rational functions. The only genericity
hypothesis is algebraic independence over the rationals. -/
theorem point.rational {u : I → RatFunc F} (sol : D.point w h RatFunc.C RatFunc.X u)
    (gen : D.generic) (hh : 2 ≤ h) : D.rescalable w := by
  exact sol.clear.rigidity (vary_generic gen) hh
    (fun i => mt RatFunc.num_eq_zero_iff.mp (sol.1 i))
    (fun _ => RatFunc.denom_ne_zero _) (fun _ => RatFunc.isCoprime_num_denom _)

omit [∀ i, Fintype (J i)] [∀ i, Nonempty (J i)] [CharZero F] [IsAlgClosed F] in
private theorem exponent {a : I → ℕ} {w : ℕ} {b : ℤ} {v : I → ℤ}
    (hz : z ≠ 0) (e : (w : ℤ) = b + ∑ i, (a i:ℤ) * v i) (y : I → E) :
    z ^ w * ∏ i, y i ^ a i = z ^ b * ∏ i, (z ^ v i * y i) ^ a i := by
  have prod (s : Finset I) : z ^ (∑ i ∈ s, (a i : ℤ) * v i) =
      ∏ i ∈ s, (z ^ v i) ^ a i := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi,Finset.prod_insert hi,zpow_add₀ hz,ih,mul_comm (a i:ℤ),
        zpow_mul,zpow_natCast]
  rw [← zpow_natCast z w,e,zpow_add₀ hz,prod]
  simp only [mul_pow,Finset.prod_mul_distrib,mul_assoc]

/-- Conversely, if the weight is integral, *every* solution in any
extension is obtained by rescaling a constant solution. -/
theorem point.from_constants [CharZero E] [Algebra F E]
    (sol : D.point w h (algebraMap F E) z y) (gen : D.generic) (hh : 0 < h)
    (hz : z ≠ 0) (hw : D.rescalable w) :
    ∃ v : I → ℤ, ∀ i, ∃ a : F, z ^ v i * y i = algebraMap F E a := by
  obtain ⟨b,v,eq⟩ := hw
  let x := fun i => z ^ v i * y i
  have sys : (D.over (algebraMap F E)).constantSystem (fun i => x i ^ h) := by
    intro i
    apply mul_left_cancel₀ (pow_ne_zero h (zpow_ne_zero (b i) hz))
    rw [mul_zero, Finset.mul_sum, ← sol.2 i]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [exponent hz (eq i j), mul_pow]
    have he : (∏ k, (x k ^ h) ^ D.α i j k) = (∏ k, x k ^ D.α i j k) ^ h := by
      rw [← Finset.prod_pow]
      exact Finset.prod_congr rfl fun k _ => by rw [← pow_mul, Nat.mul_comm, pow_mul]
    change _ * (algebraMap F E (D.c i j) * ∏ k, (x k ^ h) ^ D.α i j k) =
      _ * (_ * (∏ k, x k ^ D.α i j k) ^ h)
    rw [he]
    ring
  have nz : ∀ i, x i ^ h ≠ 0 := fun i =>
    pow_ne_zero _ (mul_ne_zero (zpow_ne_zero _ hz) (sol.1 i))
  refine ⟨v,fun i => ?_⟩
  obtain ⟨a,ha⟩ := in_constants (IsAlgebraic.of_pow hh (constant_algebraic gen nz sys i))
  exact ⟨a,ha.symm⟩

end Data
end DegreeInvariants.Sheets

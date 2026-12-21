module

public import DegreeInvariants.Binary
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-!
# Recovering two named slopes from a doubled branch

A and B are the two weighted polynomials. At X=1 their values are
a square and twice a square. Eliminate the radical in an equality
of two squared readings. Its vanishing as a polynomial leaves no
spurious alternatives, including a reading supported on a wall.
-/

@[expose] public section
noncomputable section
open Polynomial
namespace DegreeInvariants.Doubled

theorem not_twice {b : ℤ} (hb : b ≠ 0) (z : ℤ) : z^2 ≠ 2*b^2 := by
  intro heq
  let x : ℚ := z / (b:ℚ)
  have px : x^2 = 2 := by
    dsimp [x]
    rw [div_pow, div_eq_iff (pow_ne_zero 2 (Int.cast_ne_zero.mpr hb))]
    exact_mod_cast heq
  obtain ⟨a,ha⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow
    (R := ℤ) (x := x) (n := 2) (by decide)
    (IsIntegrallyClosed.isIntegral_iff.mpr ⟨2, by simp [px]⟩)
  have ha' : (a:ℚ) = x := ha
  rw [← ha'] at px
  have pa : a^2 = 2 := by exact_mod_cast px
  by_cases h : a ≤ -2
  · nlinarith
  by_cases h' : 2 ≤ a
  · nlinarith
  interval_cases a <;> norm_num at pa

/-- A denominator is allowed to vanish at one. Integral closure removes it. -/
theorem clear {P N U : ℤ[X]} (hu : U ≠ 0) (h : N^2 = U^2 * P) :
    ∃ z : ℤ, z^2 = eval 1 P := by
  let f : Frac := inc N / inc U
  have uf := (map_ne_zero_iff inc inc_injective).mpr hu
  have hf : f^2 = inc P := by
    dsimp [f]
    rw [div_pow, ← map_pow, h, map_mul, map_pow, mul_comm]
    exact mul_div_cancel_right₀ _ (pow_ne_zero _ uf)
  obtain ⟨A,hA⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow
    (R := ℤ[X]) (x := f) (n := 2) (by decide)
    (IsIntegrallyClosed.isIntegral_iff.mpr ⟨P,hf.symm⟩)
  have hp : A^2 = P := inc_injective (by rw [map_pow,show inc A = f from hA,hf])
  exact ⟨eval 1 A, by rw [← hp,eval_pow]⟩

def gap (A B U V : ℤ[X]) := A+B-(U+V)

def elim (A B U V : ℤ[X]) :=
  (gap A B U V ^ 2 + 4*(A*B) - 4*(U*V))^2 - (4*gap A B U V)^2 * (A*B)

variable {A B U V : ℤ[X]} {e f : ℤ}

theorem sums (he : e ≠ 0) (hf : f ≠ 0)
    (ha : eval 1 A = e^2) (hb : eval 1 B = 2*f^2)
    (h : elim A B U V = 0) : A+B = U+V ∧ A*B = U*V := by
  unfold elim at h
  have h' := sub_eq_zero.mp h
  have g : gap A B U V = 0 := by
    by_contra hn
    obtain ⟨z,hz⟩ := clear (mul_ne_zero (by norm_num : (4:ℤ[X]) ≠ 0) hn) h'
    rw [eval_mul,ha,hb] at hz
    exact not_twice (mul_ne_zero he hf) z (by rw [hz]; ring)
  rw [g] at h'
  rw [show (0:ℤ[X])^2 = 0 by ring,zero_add,mul_zero,show (0:ℤ[X])^2=0 by ring,
    zero_mul,sq] at h'
  have hz := sub_eq_zero.mp (or_self_iff.mp (mul_eq_zero.mp h'))
  exact ⟨sub_eq_zero.mp g,mul_left_cancel₀ (by norm_num : (4:ℤ[X]) ≠ 0) hz⟩

theorem named (he : e ≠ 0) (hf : f ≠ 0)
    (ha : eval 1 A = e^2) (hb : eval 1 B = 2*f^2) (hv : eval 1 V = 2*f^2)
    (h : elim A B U V = 0) : A = U ∧ B = V := by
  obtain ⟨hs,hp⟩ := sums he hf ha hb h
  have H : (A-U)*(A-V) = 0 := by
    calc
      _ = A^2 - A*(U+V) + U*V := by ring
      _ = 0 := by rw [← hs,← hp]; ring
  rcases mul_eq_zero.mp H with hu|hv'
  · have hh := sub_eq_zero.mp hu
    rw [hh] at hs
    exact ⟨hh,add_left_cancel hs⟩
  exfalso
  exact not_twice hf e (by rw [← ha,sub_eq_zero.mp hv',hv])

theorem no_wall (he : e ≠ 0) (hf : f ≠ 0)
    (ha : eval 1 A = e^2) (hb : eval 1 B = 2*f^2)
    (U : ℤ[X]) : elim A B U 0 ≠ 0 := by
  intro eq
  have h := (sums he hf ha hb eq).2
  rw [mul_zero] at h
  have g := congrArg (eval 1) h
  rw [eval_mul, eval_zero, ha,hb] at g
  exact mul_ne_zero (pow_ne_zero 2 he) (mul_ne_zero (by decide) (pow_ne_zero 2 hf)) g

end DegreeInvariants.Doubled

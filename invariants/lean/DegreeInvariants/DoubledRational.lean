module

public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# A rational choice of scale for one copy versus two

The input is an arbitrary finite list of exponents on each branch.
The 2-adic valuation only distinguishes the two rational coefficients.
The observation and the auxiliary radical are real.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.DoubleRat
open Finset

def near (k : ℤ) (x : ℚ) : Prop := x = 0 ∨ k < padicValRat 2 x

theorem near_add {k : ℤ} {x y : ℚ} (hx : near k x) (hy : near k y) :
    near k (x+y) := by
  rcases hx with rfl|hx
  · simpa using hy
  rcases hy with rfl|hy
  · simpa [near] using Or.inr hx
  by_cases h : x+y = 0
  · exact .inl h
  exact .inr (lt_of_lt_of_le (lt_min hx hy) (padicValRat.min_le_padicValRat_add h))

variable {q : ℚ} {k : ℤ}

theorem near_pow (hq : 0 < q) (h : near k (q-1)) (hz : padicValRat 2 q = 0)
    (n : ℕ) : near k (q^n-1) := by
  induction n with
  | zero => exact .inl (by simp)
  | succ n ih =>
    rw [show q^(n+1)-1 = q*(q^n-1)+(q-1) by ring]
    refine near_add ?_ h
    rcases ih with e|hh
    · exact .inl (by rw [e,mul_zero])
    by_cases e : q^n - 1 = 0
    · exact .inl (by rw [e,mul_zero])
    right
    rwa [padicValRat.mul hq.ne' e,hz,zero_add]

def mass (q : ℚ) {I : Type*} (u : Finset I) (f : I → ℕ) := ∑ i ∈ u, q^(f i)

variable {I : Type*} {u : Finset I} {f : I → ℕ}

theorem near_mass (hq : 0 < q) (h : near k (q-1)) (hz : padicValRat 2 q = 0)
    (u : Finset I) (f : I → ℕ) : near k (mass q u f - u.card) := by
  classical
  induction u using Finset.induction_on with
  | empty => exact .inl (by simp [mass])
  | @insert j s hs ih =>
    rw [show mass q (insert j s) f - (↑(insert j s).card : ℚ) =
        (q^(f j)-1) + (mass q s f-s.card) by
           simp [mass, hs]; ring]
    exact near_add (near_pow hq h hz _) ih

theorem mass_val (hq : 0 < q) (hu : u.Nonempty)
    (h : near (padicValRat 2 u.card) (q-1)) (hz : padicValRat 2 q = 0)
    (f : I → ℕ) : padicValRat 2 (mass q u f) = padicValRat 2 u.card := by
  have hc : (0:ℚ) < u.card := Nat.cast_pos.mpr (card_pos.mpr hu)
  have hp : 0 < mass q u f := sum_pos (fun i _ ↦ pow_pos hq (f i)) hu
  have e : (u.card:ℚ) + (mass q u f-u.card) = mass q u f := by ring
  by_cases eq : mass q u f-u.card = 0
  · rw [sub_eq_zero.mp eq]
  have hh := (near_mass hq h hz u f).resolve_left eq
  have h₁ := padicValRat.add_eq_of_lt (p := 2) (by rw [e]; exact hp.ne')
    hc.ne' eq hh
  rwa [e] at h₁

def marked (q : ℚ) (u : Finset I) (f : I → ℕ) : ℚ := u.card * mass q u f

theorem marked_even (hq : 0 < q) (hu : u.Nonempty)
    (h : near (padicValRat 2 u.card) (q-1)) (hz : padicValRat 2 q = 0)
    (f : I → ℕ) : padicValRat 2 (marked q u f) = 2*padicValRat 2 u.card := by
  have hc : (0:ℚ) < u.card := Nat.cast_pos.mpr (card_pos.mpr hu)
  have hp : 0 < mass q u f := sum_pos (fun i _ ↦ pow_pos hq (f i)) hu
  rw [marked,padicValRat.mul hc.ne' hp.ne',mass_val hq hu h hz]
  ring


variable {a b c d : ℚ} {x y : ℝ} {j l : ℤ}

/-- If a and b have even valuations, the product a*(2b) has no rational root. -/
theorem irrational (ha : a ≠ 0) (hb : b ≠ 0)
    (he : padicValRat 2 a = 2*j) (hf : padicValRat 2 b = 2*l)
    (hx : x^2 = (↑(a*(2*b)) : ℝ)) (z : ℚ) : (z:ℝ) ≠ x := by
  intro h
  rw [← h] at hx
  have e : z^2 = a*(2*b) := by
    apply Rat.cast_injective (α := ℝ)
    rw [sq, Rat.cast_mul, ← sq]
    exact hx
  have v := congrArg (padicValRat 2) e
  have ht : padicValRat 2 2 = 1 := by simpa using
    (padicValRat.self (p := 2) (by decide))
  rw [padicValRat.pow,padicValRat.mul ha (mul_ne_zero (by decide) hb),
      padicValRat.mul (by decide : (2:ℚ) ≠ 0) hb,he,hf,ht] at v
  norm_num at v
  omega

/-- An interior value cannot be the rational value at a wall. -/
theorem no_wall (hi : ∀ z : ℚ, (z:ℝ) ≠ x) (s w : ℚ) :
    (s:ℝ)+2*x ≠ (w:ℝ) := by
  intro h
  apply hi ((w-s)/2)
  push_cast
  linarith

/-- Equality of interior squared readings recovers both rational slopes. -/
theorem named (hi : ∀ z : ℚ, (z:ℝ) ≠ x) (hs : a ≠ d)
    (hx : x^2 = (↑(a*b) : ℝ)) (hy : y^2 = (↑(c*d) : ℝ))
    (h : (↑(a+b) : ℝ)+2*x = (↑(c+d) : ℝ)+2*y) : a = c ∧ b = d := by
  let z : ℚ := (a+b-(c+d))/2
  have hh : y = x + (z:ℝ) := by
    dsimp only [z]
    push_cast at *
    linarith
  have hz : z = 0 := by
    by_contra hn
    have hp : (z:ℝ) ≠ 0 := by exact_mod_cast hn
    apply hi ((c*d-a*b-z^2)/(2*z))
    push_cast
    field_simp
    rw [hh] at hy
    push_cast at hx hy
    rw [sq z, Rat.cast_mul]
    nlinarith
  have he : a+b = c+d := by unfold z at hz; linarith
  rw [hz,Rat.cast_zero,add_zero] at hh
  have hp : a*b = c*d := by
    rw [hh, hx] at hy
    exact_mod_cast hy
  have h0 : (a-c)*(a-d) = 0 := by
    calc
      _ = a^2-a*(c+d)+c*d := by ring
      _ = 0 := by rw [← he,← hp]; ring
  have hd := sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right (sub_ne_zero.mpr hs))
  exact ⟨hd,by linarith⟩

end DegreeInvariants.DoubleRat

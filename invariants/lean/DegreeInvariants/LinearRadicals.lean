module

public import DegreeInvariants.ExactMultisets
public import Mathlib.Algebra.Polynomial.Derivative

/-!
# Rational slopes in a single exact midpoint

A slope b in [0,1] contributes sqrt(b + (1-b)q).
A simple root test separates two different linear polynomials, including
the endpoint cases. The earlier Galois argument then gives injectivity.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Density
open Polynomial

abbrev Slope := {b : ℚ // 0 ≤ b ∧ b ≤ 1}
abbrev F := FractionRing ℚ[X]
def ι : ℚ[X] →+* F := algebraMap ℚ[X] F

def line (b : ℚ) : ℚ[X] := C b + C (1-b) * X

private theorem eval_line (x b : ℚ) : eval x (line b) = b + (1-b)*x := by
  simp [line]

private theorem deriv_line (b : ℚ) : derivative (line b) = C (1-b) := by
  simp [line]

private theorem simple_root {u v m : ℚ} {P : ℚ[X]} (hm : m ≠ 0) (hu : u ≠ 1)
    (h : P^2 = C m * (line u * line v)) : u = v := by
  let x := -u / (1-u)
  have hn : 1-u ≠ 0 := sub_ne_zero.mpr (Ne.symm hu)
  have hx : eval x (line u) = 0 := by
    rw [eval_line]
    dsimp [x]
    rw [mul_div_cancel₀ _ hn, add_neg_cancel]
  have hp : eval x P = 0 := by
    have e := congrArg (eval x) h
    simpa [hx] using e
  have d := congrArg (fun Q => eval x (derivative Q)) h
  simp only [derivative_pow, derivative_mul, deriv_line,
    eval_mul, eval_add, eval_pow, eval_C, hp, hx] at d
  have hv : eval x (line v) = 0 := by
    norm_num at d
    exact (d.resolve_left hm).resolve_left hn
  rw [eval_line] at hv
  dsimp [x] at hv
  field_simp at hv
  linarith

/-- Separation in the rational function field, including constant factors. -/
theorem square_class {u v m : ℚ} (hm : m ≠ 0) (y : F)
    (hy : y ^ 2 = ι (C m * (line u * line v))) : u = v := by
  obtain ⟨P,hP⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow
    (R := ℚ[X]) (x := y) (n := 2) (by decide)
    (IsIntegrallyClosed.isIntegral_iff.mpr ⟨_, hy.symm⟩)
  have hp : P^2 = C m * (line u * line v) := by
    apply IsFractionRing.injective ℚ[X] F
    rw [map_pow,hP]
    exact hy
  by_cases hu : u = 1
  · by_cases hv : v = 1
    · exact hu.trans hv.symm
    · apply Eq.symm
      apply simple_root hm hv (P := P)
      rw [mul_comm (line v),hp]
  · exact simple_root hm hu hp

def part (q : ℝ) (b : Slope) : ℝ := Real.sqrt ((b.val : ℝ) + (1-(b.val : ℝ))*q)

def reading (q : ℝ) (L : Multiset Slope) : ℝ := (L.map (part q)).sum

theorem base_pos {q : ℝ} (hq : 0 < q) (b : Slope) :
    0 < (b.val : ℝ) + (1-(b.val : ℝ))*q := by
  have h₀ : 0 ≤ (b.val : ℝ) := by exact_mod_cast b.property.1
  have h₁ : (b.val : ℝ) ≤ 1 := by exact_mod_cast b.property.2
  rcases h₁.eq_or_lt with h|h
  · simp [h]
  exact add_pos_of_nonneg_of_pos h₀ (mul_pos (sub_pos.mpr h) hq)

theorem linear_independence {q : ℝ} (hq : 0 < q) (ht : Transcendental ℚ (q : ℂ))
    (s : Finset Slope) (hne : s.Nonempty) (c : Slope → ℤ)
    (hc : ∀ b ∈ s, c b ≠ 0) : ∑ b ∈ s, (c b : ℝ) * part q b ≠ 0 := by
  let g : ℚ[X] →+* ℂ := (aeval (q : ℂ) : ℚ[X] →ₐ[ℚ] ℂ).toRingHom
  have hg : Function.Injective g := transcendental_iff_injective.mp ht
  let φ : F →+* ℂ := IsFractionRing.lift hg
  let _ : Algebra F ℂ := φ.toAlgebra
  let _ : CharZero F := φ.charZero
  have ev (P : ℚ[X]) : φ (ι P) = (aeval (q : ℂ)) P :=
    IsFractionRing.lift_algebraMap hg P
  let a : Slope → ℂ := fun b => ((c b : ℝ) * part q b : ℝ)
  let m : Slope → ℚ := fun b => (c b : ℚ)^2
  have hm (b : Slope) (hb : b ∈ s) : m b ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast hc b hb)
  have hsq (b : Slope) : a b ^ 2 = φ (ι (C (m b) * line b.val)) := by
    rw [ev]
    dsimp only [a, m, part]
    rw [← Complex.ofReal_pow, mul_pow, Real.sq_sqrt (base_pos hq b).le]
    simp [line]
  have hnz (b : Slope) (hb : b ∈ s) : a b ≠ 0 := by
    have hmul := mul_ne_zero (Int.cast_ne_zero (α := ℝ) |>.mpr (hc b hb))
      (show 0 < part q b from Real.sqrt_pos_of_pos (base_pos hq b)).ne'
    dsimp only [a]
    exact_mod_cast hmul
  have hsep (b : Slope) (hb : b ∈ s) (d : Slope) (hd : d ∈ s) (hbd : b ≠ d) :
      a b * a d ∉ Set.range (algebraMap F ℂ) := by
    rintro ⟨y,hy⟩
    change φ y = a b * a d at hy
    apply hbd
    apply Subtype.ext
    apply square_class (mul_ne_zero (hm b hb) (hm d hd)) y
    apply φ.injective
    rw [map_pow, hy, mul_pow, hsq, hsq, ← map_mul φ, ← map_mul ι,
      map_mul C (m b) (m d)]
    congr 2
    ring
  intro rel
  apply no_radical_sum_closed F a s hne hnz
    (fun b => ⟨ι (C (m b) * line b.val), (hsq b).symm⟩) hsep
  change (∑ b ∈ s, (((c b : ℝ) * part q b : ℝ) : ℂ)) = 0
  rw [← Complex.ofReal_sum, rel, Complex.ofReal_zero]

theorem recover_on {q : ℝ} {A B : Multiset Slope} {P : Slope → Prop}
    (hA : ∀ b ∈ A, P b) (hB : ∀ b ∈ B, P b)
    (nz : ∀ (T : Finset Slope), T.Nonempty → (∀ b ∈ T, P b) →
      ∀ c : Slope → ℤ, (∀ b ∈ T, c b ≠ 0) → ∑ b ∈ T, (c b : ℝ) * part q b ≠ 0)
    (h : reading q A = reading q B) : A = B := by
  exact exact_multisets (part q) hA hB nz h

/-- An exact reading determines all rational slopes with multiplicities. -/
theorem recover {q : ℝ} (hq : 0 < q) (ht : Transcendental ℚ (q : ℂ)) :
    Function.Injective (reading q) := by
  intro A B
  exact recover_on (P := fun _ => True) (fun _ _ => trivial) (fun _ _ => trivial)
    (fun T hn _ => linear_independence hq ht T hn)

theorem scale_one : Function.Injective (reading (Real.exp (-2))) := by
  exact recover (Real.exp_pos _) scale_transcendental_rat

end DegreeInvariants.Density

module

public import DegreeInvariants.EulerRemainders
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.Data.ZMod.Basic

/-!
# Chebotarev's theorem on minors of a prime Fourier matrix

Nodes X^a are first indeterminate over the integers. The remainder
determinant at X=1 stays nonzero modulo p by Euler interpolation.
Vanishing at a primitive p-th root in characteristic zero would
instead force cyclotomic divisibility and make it zero modulo p.
This is the classical theorem used in the branch hierarchy.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Fourier
open Polynomial Matrix Finset

variable {p m : ℕ} [hp : Fact p.Prime] {K : Type*} [Field K] [CharZero K] {ζ : K}

def residue (p : ℕ) : ℤ[X] →+* ZMod p :=
  (Int.castRingHom (ZMod p)).comp (evalRingHom 1)

theorem cyclotomic_test (hζ : IsPrimitiveRoot ζ p) {P : ℤ[X]}
    (hp' : residue p P ≠ 0) : aeval ζ P ≠ 0 := by
  intro he
  have hd := minpoly.isIntegrallyClosed_dvd (hζ.isIntegral hp.out.pos) he
  rw [← cyclotomic_eq_minpoly hζ hp.out.pos] at hd
  obtain ⟨Q,hQ⟩ := hd
  apply hp'
  change (↑(eval 1 P) : ZMod p) = 0
  rw [hQ,eval_mul,eval_one_cyclotomic_prime,Int.cast_mul,Int.cast_natCast,
    CharP.cast_eq_zero (ZMod p) p,zero_mul]

theorem remainder_nonzero (hζ : IsPrimitiveRoot ζ p) (a b : Fin m → ℕ)
    (hb : Function.Injective b) (lt : ∀ i, b i < p) :
    (coefficients (fun i ↦ ζ^(a i)) b).det ≠ 0 := by
  let x : Fin m → ℤ[X] := fun i ↦ X^(a i)
  have h1 (i : Fin m) : residue p (x i) = 1 := by
    change (↑(eval 1 ((X:ℤ[X])^(a i))) : ZMod p) = 1
    simp
  have hinj : Function.Injective fun i ↦ (b i : ZMod p) := by
    intro i j hij
    exact hb (((ZMod.natCast_eq_natCast_iff _ _ _).mp hij).eq_of_lt_of_lt (lt i) (lt j))
  have h := cyclotomic_test hζ (reduce_det (residue p) x b h1 hinj)
  let φ := (aeval ζ : ℤ[X] →ₐ[ℤ] K).toRingHom
  change φ (coefficients x b).det ≠ 0 at h
  rw [RingHom.map_det,compatible] at h
  have he (i : Fin m) : φ (x i) = ζ^(a i) := by
    change aeval ζ ((X:ℤ[X])^(a i)) = _
    rw [map_pow,aeval_X]
  simpa only [he] using h

theorem chebotarev (hζ : IsPrimitiveRoot ζ p) (a b : Fin m → ℕ)
    (ha : Function.Injective a) (hb : Function.Injective b)
    (h₁ : ∀ i, a i < p) (h₂ : ∀ i, b i < p) :
    (of (fun i j ↦ ζ^(a i * b j))).det ≠ 0 := by
  have hinj : Function.Injective fun i ↦ ζ^(a i) :=
    fun i j he ↦ ha (hζ.pow_inj (h₁ i) (h₁ j) he)
  have h := mul_ne_zero (Matrix.det_vandermonde_ne_zero_iff.mpr hinj)
    (remainder_nonzero hζ a b hb h₂)
  rw [← Matrix.det_mul,interpolate] at h
  simpa only [pow_mul] using h

end DegreeInvariants.Fourier

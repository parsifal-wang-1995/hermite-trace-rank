module

public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Tactic.Ring

/-!
# An interpolation matrix at coalescing roots

Replace each monomial X^b by its remainder modulo the product
of the linear factors of the interpolation nodes. If all nodes
become one under a ring homomorphism, the coefficient matrix is
still nonsingular provided the exponents remain distinct in the
target. The proof uses powers of X d/dX on that residue field.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Fourier
open Polynomial Matrix Finset

variable {R : Type*} [CommRing R] {m : ℕ}

/-- The k-th Euler derivative, evaluated at one. -/
def jet : ℕ → R[X] →+ R
  | 0 => (evalRingHom 1).toAddMonoidHom
  | k+1 => {
    toFun := fun f ↦ jet k (X * derivative f)
    map_zero' := by simp
    map_add' := by intros; simp only [map_add,mul_add]
  }

theorem jet_zero (f : R[X]) : jet 0 f = eval 1 f := rfl

theorem jet_succ (k : ℕ) (f : R[X]) :
    jet (k+1) f = jet k (X * derivative f) := rfl

theorem jet_const (k : ℕ) (c : R) (f : R[X]) :
    jet k (C c*f) = c * jet k f := by
  induction k generalizing f with
  | zero => simp [jet_zero]
  | succ k ih =>
    rw [jet_succ,derivative_C_mul,mul_left_comm,ih,jet_succ]

theorem jet_power (k n : ℕ) : jet k (X^n : R[X]) = (n:R)^k := by
  induction k with
  | zero => simp [jet_zero]
  | succ k ih =>
    cases n with
    | zero => simp [jet_succ]
    | succ n =>
      have he : (X:R[X])*derivative (X^(n+1)) = C (↑(n+1):R) * X^(n+1) := by
        rw [derivative_pow,derivative_X,mul_one,Nat.add_sub_cancel,pow_succ]
        ring
      rw [jet_succ,he,jet_const,ih,pow_succ,mul_comm]

theorem jet_vanish (k : ℕ) (f : R[X]) :
    jet k ((X-C 1)^(k+1) * f) = 0 := by
  induction k generalizing f with
  | zero => simp [jet_zero]
  | succ k ih =>
    let t : R[X] := X-C 1
    have he : X * derivative (t^(k+1+1) * f) =
        t^(k+1) * (X * (C ((k+1+1:ℕ):R) * f + t * derivative f)) := by
      rw [derivative_mul,derivative_pow,show derivative t = 1 from derivative_X_sub_C _,
        Nat.add_sub_cancel,pow_succ t (k+1)]
      ring
    rw [jet_succ,he]
    exact ih _

theorem jet_trunc {k : ℕ} (hk : k < m) (n : ℕ) :
    jet k ((X:R[X])^n %ₘ (X-C 1)^m) = (n:R)^k := by
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hk
  rw [modByMonic_eq_sub_mul_div,map_sub,jet_power,hd,
    pow_add (X-C 1 : R[X]),mul_assoc,jet_vanish,sub_zero]

def divisor (x : Fin m → R) : R[X] := ∏ i, (X-C (x i))

def reduced (x : Fin m → R) (n : ℕ) : R[X] := X^n %ₘ divisor x

def coefficients (x : Fin m → R) (b : Fin m → ℕ) : Matrix (Fin m) (Fin m) R :=
  of fun i j ↦ (reduced x (b j)).coeff i

theorem divisor_monic (x : Fin m → R) : (divisor x).Monic :=
  monic_prod_X_sub_C x _

theorem degree_divisor [Nontrivial R] (x : Fin m → R) : (divisor x).natDegree = m := by
  rw [divisor,natDegree_prod_of_monic _ _ (fun i _ ↦ monic_X_sub_C _)]
  simp

theorem reduce_degree [Nontrivial R] (x : Fin m → R) (n : ℕ) (hm : 0 < m) :
    (reduced x n).natDegree < m := by
  have ne : divisor x ≠ 1 := by
    intro h
    have := degree_divisor x
    rw [h,natDegree_one] at this
    omega
  simpa only [reduced,degree_divisor] using
    natDegree_modByMonic_lt (X^n) (divisor_monic x) ne

theorem interpolate [Nontrivial R] (x : Fin m → R) (b : Fin m → ℕ) :
    vandermonde x * coefficients x b = of (fun i j ↦ x i ^ b j) := by
  ext i j
  let P := reduced x (b j)
  have he : eval (x i) P = x i ^ b j := by
    have hd : eval (x i) (divisor x) = 0 := by
      rw [divisor,eval_prod]
      exact prod_eq_zero (mem_univ i) (by simp)
    simp only [P,reduced,modByMonic_eq_sub_mul_div,eval_sub,eval_mul,hd,zero_mul,sub_zero,
      eval_pow,eval_X]
  simp only [Matrix.mul_apply,coefficients,of_apply,vandermonde_apply]
  have hs : P = ∑ k : Fin m, C (P.coeff k)*X^(k:ℕ) := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ C (P.coeff k)*X^k)]
    exact P.as_sum_range_C_mul_X_pow' (reduce_degree x _ i.pos)
  rw [← he,hs]
  simp only [eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]
  exact sum_congr rfl fun k _ ↦ mul_comm _ _

theorem coalesced [Nontrivial R] (b : Fin m → ℕ) :
    (vandermonde (fun i : Fin m ↦ ((i:ℕ):R)))ᵀ * coefficients (fun _ ↦ (1:R)) b =
      (vandermonde (fun i ↦ (b i:R)))ᵀ := by
  ext i j
  let P := reduced (fun _ : Fin m ↦ (1:R)) (b j)
  have hs : P = ∑ k : Fin m, C (P.coeff k)*X^(k:ℕ) := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ C (P.coeff k)*X^k)]
    exact P.as_sum_range_C_mul_X_pow' (reduce_degree _ _ i.pos)
  have he : jet i P = (b j:R)^(i:ℕ) := by
    have hd : divisor (fun _ : Fin m ↦ (1:R)) = (X-C 1)^m := by simp [divisor]
    unfold P reduced
    rw [hd]
    exact jet_trunc i.isLt _
  simp only [Matrix.mul_apply,coefficients,of_apply,vandermonde_apply,transpose_apply]
  rw [← he,hs,map_sum]
  refine sum_congr rfl (fun k _ ↦ ?_)
  rw [jet_const,jet_power,mul_comm]

theorem compatible {F : Type*} [CommRing F] (φ : R →+* F) (x : Fin m → R) (b : Fin m → ℕ) :
    φ.mapMatrix (coefficients x b) = coefficients (fun i ↦ φ (x i)) b := by
  have hd : Polynomial.map φ (divisor x) = divisor (fun i ↦ φ (x i)) := by
    simp only [divisor,Polynomial.map_prod,Polynomial.map_sub,map_X,map_C]
  ext i j
  simp only [RingHom.mapMatrix_apply,Matrix.map_apply,coefficients,of_apply,reduced,
    ← coeff_map, map_modByMonic φ (divisor_monic x), Polynomial.map_pow,map_X,hd]

theorem reduce_det {F : Type*} [CommRing F] [IsDomain F] (φ : R →+* F)
    (x : Fin m → R) (b : Fin m → ℕ) (hx : ∀ i, φ (x i) = 1)
    (hb : Function.Injective fun i ↦ (b i:F)) :
    φ (coefficients x b).det ≠ 0 := by
  have h := congrArg Matrix.det (coalesced (R := F) b)
  rw [Matrix.det_mul,Matrix.det_transpose,Matrix.det_transpose] at h
  rw [RingHom.map_det,compatible]
  simp only [hx]
  intro he
  rw [he,mul_zero] at h
  exact (Matrix.det_vandermonde_ne_zero_iff.mpr hb) h.symm

end DegreeInvariants.Fourier

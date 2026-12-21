module

public import DegreeInvariants.SturmCompute

/-!
# Evaluating integer coefficient lists over a general commutative ring

All operations in the certificate checker use integers and ascending
coefficient lists. Correctness is independent of any implementation
of polynomial division in the program producing the certificates.
-/

@[expose] public section
namespace DegreeInvariants.Eliminant
open Polynomial Mathlib.Tactic.RealRootCount

abbrev U := List ℤ
abbrev B := List U

def add := @coeffAddSmul ℤ _ 1
def sub (p q : U) := coeffAddSmul (-1) q p
def mul := @coeffMul ℤ _
def scale (a : ℤ) (p : U) := coeffAddSmul a p []

def power (p : U) : ℕ → U
  | 0 => [1]
  | n+1 => mul p (power p n)

def isZero (p : U) : Bool := p.all (· == 0)

noncomputable section
variable {K : Type*} [CommRing K]

def poly (K : Type*) [CommRing K] (p : U) : K[X] := (ofCoeffList p).map (Int.castRingHom K)
def val (z : K) (p : U) := eval z (poly K p)

@[simp] theorem poly_nil : poly K [] = 0 := by simp [poly]

theorem poly_cons (x : ℤ) (p : U) : poly K (x::p) = C (x:K) + X * poly K p := by
  simp [poly, ofCoeffList_cons]

theorem poly_scaled (a : ℤ) (p q : U) :
    poly K (coeffAddSmul a p q) = C (a:K) * poly K p + poly K q := by
  induction p generalizing q with
  | nil => simp [coeffAddSmul]
  | cons x p ih =>
    cases q <;> simp only [coeffAddSmul,poly_cons,ih,poly_nil,Int.cast_mul,Int.cast_add,
      map_add,map_mul] <;> ring

theorem poly_mul (p q : U) : poly K (mul p q) = poly K p * poly K q := by
  induction p with
  | nil => simp [mul,coeffMul]
  | cons x p ih =>
    rw [show mul (x::p) q = coeffAddSmul x q (0::mul p q) from rfl,
      poly_scaled,poly_cons,ih,poly_cons]
    simp only [Int.cast_zero,map_zero]
    ring

theorem poly_deriv (p : U) : poly K (coeffDerivative p) = derivative (poly K p) := by
  ext i
  have entry (q : U) (j : ℕ) : (poly K q).coeff j = (q[j]?.getD 0:ℤ) := by
    simp [poly, coeff_map, List.getD_eq_getElem?_getD]
  rw [entry, coeff_derivative, entry]
  simp only [coeffDerivative, List.getElem?_map, List.getElem?_zipIdx, List.getElem?_tail]
  cases p[i+1]? <;> simp
  ring

theorem poly_zero {p : U} (h : isZero p) : poly K p = 0 := by
  induction p with
  | nil => exact poly_nil
  | cons x p ih =>
    simp only [isZero,List.all_cons,Bool.and_eq_true,beq_iff_eq] at h
    simp [poly_cons,h.1,ih h.2]

@[simp] theorem val_nil (z : K) : val z [] = 0 := by simp [val]

theorem val_cons (z : K) (x : ℤ) (p : U) :
    val z (x::p) = (x : K) + z * val z p := by simp [val,poly_cons]

@[simp] theorem val_one (z : K) (x : ℤ) : val z [x] = (x : K) := by simp [val_cons]

theorem val_sm (z : K) (a : ℤ) (p q : U) :
    val z (coeffAddSmul a p q) = (a:K) * val z p + val z q := by simp [val,poly_scaled]

theorem val_add (z : K) (p q : U) :
    val z (add p q) = val z p + val z q := by simp [add,val_sm]

theorem val_sub (z : K) (p q : U) :
    val z (sub p q) = val z p - val z q := by
  rw [sub,val_sm,Int.cast_neg,Int.cast_one]
  ring

theorem val_scale (z : K) (a : ℤ) (p : U) :
    val z (scale a p) = (a:K) * val z p := by simp [scale,val_sm]

theorem val_mul (z : K) (p q : U) :
    val z (mul p q) = val z p * val z q := by simp [val,poly_mul]

theorem val_pow (z : K) (p : U) (n : ℕ) :
    val z (power p n) = val z p ^ n := by
  induction n with
  | zero => simp [power]
  | succ n ih => rw [power,val_mul,ih,pow_succ']

theorem val_zero (z : K) {p : U} (h : isZero p) : val z p = 0 := by
  simp [val,poly_zero h]

theorem poly_length {p : U} (h : coeffLead p ≠ 0) :
    (ofCoeffList p).natDegree = p.length - 1 ∧
    (ofCoeffList p).leadingCoeff = coeffLead p := by
  have e : (ofCoeffList p).coeff (p.length-1) = coeffLead p := by
    rw [coeff_ofCoeffList,List.getD_eq_getElem?_getD,coeffLead,List.getLastD_eq_getLast?,
      List.getLast?_eq_getElem?]
  have hD : (ofCoeffList p).natDegree = p.length - 1 := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · apply natDegree_le_iff_coeff_eq_zero.mpr
      intro n hn
      simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none (show p.length ≤ n by omega)]
    rwa [e]
  exact ⟨hD,by rw [← coeff_natDegree,hD,e]⟩

end
end DegreeInvariants.Eliminant

module

public import Mathlib.Analysis.Polynomial.Sturm
public import Mathlib.Algebra.Polynomial.CoeffList
public import Mathlib.Tactic.RealRootCount.SturmCertificate
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Integer Sturm certificates and real polynomials

Interpret Mathlib's integer certificate computations in the real polynomial
ring. The lists put the constant term first. The next file transfers
sign variations to the mathematical Sturm sequence.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Sturm
open Polynomial Mathlib.Tactic.RealRootCount

def interpret (p : List ℤ) : ℝ[X] := (ofCoeffList p).map (Int.castRingHom ℝ)

@[simp] theorem nil : interpret [] = 0 := by simp [interpret]

theorem cons (x : ℤ) (p : List ℤ) :
    interpret (x :: p) = C (x:ℝ) + X * interpret p := by
  simp [interpret, ofCoeffList_cons]

theorem entry (p : List ℤ) (i : ℕ) : (interpret p).coeff i = (p[i]?.getD 0:ℤ) := by
  simp [interpret, coeff_map, List.getD_eq_getElem?_getD]

theorem diff (p : List ℤ) :
    interpret (coeffDerivative p) = derivative (interpret p) := by
  ext i
  rw [entry, coeff_derivative, entry]
  simp only [coeffDerivative, List.getElem?_map, List.getElem?_zipIdx, List.getElem?_tail]
  cases p[i+1]? <;> simp
  ring

theorem scaled (a : ℤ) (p q : List ℤ) :
    interpret (coeffAddSmul a p q) = C (a:ℝ) * interpret p + interpret q := by
  induction p generalizing q with
  | nil => simp [coeffAddSmul]
  | cons x p ih =>
    cases q <;> simp only [coeffAddSmul,cons,ih,nil,Int.cast_mul,Int.cast_add,
      map_add,map_mul] <;> ring

theorem product (p q : List ℤ) :
    interpret (coeffMul p q) = interpret p * interpret q := by
  induction p with
  | nil => simp [coeffMul]
  | cons x p ih =>
    rw [show coeffMul (x::p) q = coeffAddSmul x q (0::coeffMul p q) from rfl,
      scaled,cons,ih,cons]
    simp only [Int.cast_zero,map_zero]
    ring

variable {p q : List ℤ}

theorem zero_list (h : p.all (· == 0) = true) : interpret p = 0 := by
  induction p with
  | nil => exact nil
  | cons x p ih =>
    simp only [List.all_cons, Bool.and_eq_true,beq_iff_eq] at h
    simp [cons,h.1,ih h.2]

theorem bound (p : List ℤ) : (interpret p).degree < p.length := by
  apply (degree_lt_iff_coeff_zero _ _).mpr
  intro j hj
  simp [entry, List.getElem?_eq_none hj]

theorem top (p : List ℤ) : (interpret p).coeff (p.length-1) = ((coeffLead p:ℤ):ℝ) := by
  rw [entry,coeffLead,List.getLastD_eq_getLast?,List.getLast?_eq_getElem?]

theorem regular (h : coeffLead p ≠ 0) : interpret p ≠ 0 := by
  intro H
  have ht := top p
  rw [H,coeff_zero] at ht
  exact h (Int.cast_eq_zero.mp ht.symm)

theorem height (h : coeffLead p ≠ 0) : (interpret p).natDegree = p.length-1 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    simp [entry,List.getElem?_eq_none (show p.length ≤ n by omega)]
  rw [top]
  exact Int.cast_ne_zero.mpr h

theorem lead (h : coeffLead p ≠ 0) :
    (interpret p).leadingCoeff = ((coeffLead p:ℤ):ℝ) := by
  rw [← coeff_natDegree,height h, top]

theorem scaled_lead (h : coeffLead p ≠ 0) {x : ℝ} :
    (C x * interpret p).leadingCoeff = x * ((coeffLead p:ℤ):ℝ) := by
  rw [leadingCoeff_mul,leadingCoeff_C,lead h]

theorem scaled_height (h : coeffLead p ≠ 0) {x : ℝ} (hx : 0 < x) :
    (C x * interpret p).natDegree = p.length-1 := by
  rw [natDegree_C_mul_of_isUnit (isUnit_iff_ne_zero.mpr hx.ne'),height h]

end DegreeInvariants.Sturm

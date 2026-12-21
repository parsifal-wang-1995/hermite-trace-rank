module

public import DegreeInvariants.Binary
public import Mathlib.Tactic.NormNum

/-!
# A gap permits arbitrary multiplicities

The marked polynomial is 1 + X^D P with deg P < D. If the product
of two marked polynomials is a square up to a constant, the two
polynomials agree. No binary coefficient hypothesis is needed.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Gap
open Polynomial

abbrev ListOfOrders (D : ℕ) := Fin D → ℕ

variable {D : ℕ}

def series (v : ListOfOrders D) : ℤ[X] :=
  ∑ i : Fin D, C (v i : ℤ) * X ^ (i : ℕ)

def marked (v : ListOfOrders D) : ℤ[X] := 1 + X^D * series v

theorem series_coeff (v : ListOfOrders D) (i : Fin D) :
    (series v).coeff i = v i := by
  rw [series,finsetSum_coeff]
  simp [Fin.val_inj]

theorem marked_injective : Function.Injective (marked (D := D)) := by
  intro v w h
  have he : series v = series w :=
    mul_left_cancel₀ (pow_ne_zero D (X_ne_zero (R := ℤ))) (add_left_cancel h)
  funext i
  exact Nat.cast_injective (by rw [← series_coeff v i,← series_coeff w i,he])

@[simp] theorem marked_zero (hD : 0 < D) (v : ListOfOrders D) :
    (marked v).coeff 0 = 1 := by
  rw [marked,coeff_add,coeff_X_pow_mul',ite_eq_right (Nat.not_le_of_lt hD)]
  simp

theorem marked_degree (hD : 0 < D) (v : ListOfOrders D) :
    (marked v).natDegree < 2*D := by
  have h : (series v).natDegree ≤ D-1 := by
    apply natDegree_sum_le_of_forall_le
    intro i _
    exact (natDegree_C_mul_le _ _).trans
      ((natDegree_X_pow _).trans_le (by omega))
  have h' := natDegree_mul_le (p := (X : ℤ[X])^D) (q := series v)
  rw [natDegree_X_pow] at h'
  apply (natDegree_add_le _ _).trans_lt
  rw [natDegree_one]
  omega

private theorem normalized {A B W : ℤ[X]} (ha : A.coeff 0 = 1)
    (hb : B.coeff 0 = 1) (hw : W.coeff 0 = 1)
    (h₁ : A.natDegree < 2*D) (h₂ : B.natDegree < 2*D)
    (hd : X^D ∣ A-B) (he : W^2 = A*B) : A = B := by
  have h₃ : W.natDegree < 2*D := by
    have t := natDegree_mul_le (p := A) (q := B)
    rw [← he,natDegree_pow] at t
    omega
  have hmul : (A+B+(W+W)) * (A+B-(W+W)) = (A-B)^2 := by
    calc
      _ = (A+B)^2 - 4*W^2 := by ring
      _ = _ := by rw [he]; ring
  have hz : ¬ X ∣ A+B+(W+W) := by
    rw [X_dvd_iff]
    norm_num [coeff_add,ha,hb,hw]
  have hv : X^(2*D) ∣ A+B-(W+W) := by
    apply prime_X.pow_dvd_of_dvd_mul_left _ hz
    rw [hmul,mul_comm 2 D,pow_mul]
    exact pow_dvd_pow_of_dvd hd _
  have hzero : A+B-(W+W) = 0 := by
    by_contra ne
    have h := natDegree_le_of_dvd hv ne
    rw [natDegree_X_pow] at h
    have hle := h.trans (natDegree_sub_le _ _)
    have t₁ := natDegree_add_le A B
    have t₂ := natDegree_add_le W W
    omega
  rw [hzero,mul_zero] at hmul
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hmul.symm)

private theorem from_square (hD : 0 < D) {v w : ListOfOrders D} {W : ℤ[X]}
    (he : W^2 = marked v * marked w) : v = w := by
  have hc := congrArg constantCoeff he
  rw [map_pow,map_mul,constantCoeff_apply,constantCoeff_apply,constantCoeff_apply,
    marked_zero hD,marked_zero hD,one_mul] at hc
  have hd : X^D ∣ marked v - marked w := by
    rw [marked,marked,add_sub_add_left_eq_sub,← mul_sub]
    exact dvd_mul_right _ _
  apply marked_injective
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hc.trans (one_pow 2).symm) with h|h
  · exact normalized (marked_zero hD v) (marked_zero hD w) h (marked_degree hD v)
      (marked_degree hD w) hd he
  · apply normalized (W := -W) (marked_zero hD v) (marked_zero hD w) _
      (marked_degree hD v) (marked_degree hD w) hd
    · simpa using he
    · simp [h]

private theorem polynomial_root {y : Frac} {P : ℤ[X]} (hy : y ^ 2 = inc P) :
    ∃ A : ℤ[X], A ^ 2 = P := by
  obtain ⟨A,hA⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow
    (R := ℤ[X]) (x := y) (n := 2) (by decide)
    (IsIntegrallyClosed.isIntegral_iff.mpr ⟨P, hy.symm⟩)
  exact ⟨A,inc_injective (by rw [map_pow, show inc A = y from hA, hy])⟩

/-- A common root of the weighted product in the rational function field
forces the entire lists of multiplicities to agree. -/
theorem gap_separation (hD : 0 < D) {v w : ListOfOrders D} {m : ℤ} (hm : m ≠ 0)
    (y : Frac) (hy : y ^ 2 = inc (C m * (marked v * marked w))) : v = w := by
  obtain ⟨A,hA⟩ := polynomial_root hy
  have hc := congrArg constantCoeff hA
  simp only [map_pow,map_mul,constantCoeff_apply,coeff_C,ite_true,
    marked_zero hD, mul_one] at hc
  let B := C (A.coeff 0)
  have hB : B ^ 2 = C m := by rw [← hc, map_pow]
  have hn : inc B ≠ 0 := by
    have hcm : C m ≠ 0 := by simpa using hm
    exact (map_ne_zero_iff inc inc_injective).mpr (fun h => hcm (hB.symm.trans (by simp [h])))
  have hpow : (y / inc B)^2 = inc (marked v * marked w) := by
    rw [div_pow,hy,← hB,map_mul,map_pow,mul_comm]
    exact mul_div_cancel_right₀ _ (pow_ne_zero _ hn)
  obtain ⟨p,hp⟩ := polynomial_root hpow
  exact from_square hD hp

end DegreeInvariants.Gap

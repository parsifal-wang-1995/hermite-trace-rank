module

public import DegreeInvariants.SubsetMatrices

/-!
# Moving a local transform across the incidence table

Rows are equation sets or submodels, columns are outcome labels.
The transform on each row is equivalent to the transpose on each
membership-pattern variable. The statements hold over an arbitrary
commutative ring.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Overlap
open Finset MvPolynomial

variable {I E R : Type} [Fintype I] [DecidableEq I]
    [Fintype E] [DecidableEq E] [CommRing R]

def switch (I E : Type) [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E] :
    Tuple I E ≃ Tuple E I where
  toFun := label
  invFun := label
  left_inv A := by funext i; ext x; simp
  right_inv B := by funext e; ext j; simp

omit [Fintype E] in
@[simp]
theorem bit_label (A : Tuple I E) (i : I) (e : E) : bit (label A e) i = bit (A i) e := by
  simp [bit]

def mix (x : Finset I → R) (w : I → Finset E → R) : R :=
  ∑ A : Tuple I E, (∏ e, x (label A e)) * ∏ i, w i (A i)

theorem rows_columns (m : Two R) (A B : Tuple I E) :
    (∏ i, entry m (A i) (B i)) =
      ∏ e, entry (transpose m) (label B e) (label A e) := by
  simp only [entry,bit_label,transpose]
  rw [prod_comm]

/-- This is the general weighted identity, including signed measures. -/
theorem transpose_transform (m : Two R) (x : Finset I → R) (w : I → Finset E → R) :
    mix x (fun i ↦ change m (w i)) = mix (change (transpose m) x) w := by
  unfold mix
  simp only [change,Fintype.prod_sum,mul_sum,sum_mul,prod_mul_distrib]
  rw [sum_comm]
  refine sum_congr rfl fun B _ ↦ ?_
  refine Fintype.sum_equiv (switch I E) _ _ fun A ↦ ?_
  rw [rows_columns m A B]
  simp only [switch,Equiv.coe_fn_mk]
  ring

theorem complements (x : Finset I → R) (w : I → Finset E → R) :
    mix x (fun i ↦ change avoid (w i)) =
      mix (change (transpose alternating) x) (fun i ↦ change zeta (w i)) := by
  simp_rw [← avoid_eq,← compose,transpose_transform alternating]

theorem intersections (x : Finset I → R) (w : I → Finset E → R) :
    mix x (fun i ↦ change zeta (w i)) =
      mix (change (transpose alternating) x) (fun i ↦ change avoid (w i)) := by
  rw [complements,compose,transpose_multiply,alternating_square,transpose_delta,unchanged]

/-- If w gives exact zero-pattern weights, the right-hand side uses
their aggregated intersections. The inverse is obtained by zeta. -/
theorem patterns (x : Finset I → R) (w : I → Finset E → R) :
    mix x w = mix (change (transpose undo) x) (fun i ↦ change zeta (w i)) := by
  rw [transpose_transform,compose,transpose_multiply,undo_zeta,transpose_delta,unchanged]

def signedPower (r : Finset E → ℕ) (d : R) (A : Finset E) :=
  ∑ B ∈ A.powerset, (-1:R)^B.card * d^(r B)

def experiments (x : Finset I → R) (d : I → R) (r : Finset E → ℕ) :=
  mix x (fun i ↦ signedPower r (d i))

theorem overlap_eval (x : Finset I → R) (d : I → R) (r : Finset E → ℕ) :
    aeval (Sum.elim x d) (poly I r) = mix x (fun i S ↦ d i ^ r S) := by
  rw [poly,map_sum,mix]
  refine sum_congr rfl fun A _ ↦ ?_
  rw [aeval_monomial,map_one,one_mul,Finsupp.prod_fintype _ _ (by simp),
    Fintype.prod_sum_type]
  simp only [profile,Finsupp.equivFunOnFinite_symm_apply_apply,Sum.elim_inl,Sum.elim_inr,cells]
  congr 1
  rw [← prod_fiberwise univ (label A) (fun e ↦ x (label A e))]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [← prod_const]
  exact prod_congr rfl fun e he ↦ by rw [(mem_filter.mp he).2]

theorem power_polynomial (x : Finset I → R) (d : I → R) (r : Finset E → ℕ) :
    experiments x d r =
      aeval (Sum.elim (change (transpose alternating) x) d) (poly I r) := by
  rw [overlap_eval,← transpose_transform,experiments]
  congr 1
  funext i S
  exact (subset_form _ _).symm

theorem polynomial_from_powers (x : Finset I → R) (d : I → R) (r : Finset E → ℕ) :
    experiments (change (transpose alternating) x) d r =
      aeval (Sum.elim x d) (poly I r) := by
  rw [power_polynomial,compose,transpose_multiply,alternating_square,transpose_delta,unchanged]

def degreePolynomial (I : Type) [Fintype I] [DecidableEq I] (r : Finset E → ℕ) :
    MvPolynomial (Vars I) ℤ :=
  experiments (fun j ↦ X (.inl j)) (fun i ↦ X (.inr i)) r

theorem experiment_eval (x : Finset I → R) (d : I → R) (r : Finset E → ℕ) :
    aeval (Sum.elim x d) (degreePolynomial I r) = experiments x d r := by
  simp [degreePolynomial,experiments,mix,signedPower,map_sum,map_prod]

theorem degrees_iff_overlap {F : Type} [Fintype F] [DecidableEq F]
    {r : Finset E → ℕ} {s : Finset F → ℕ} :
    degreePolynomial I r = degreePolynomial I s ↔ poly I r = poly I s := by
  constructor
  · intro h
    let x : Finset I → MvPolynomial (Vars I) ℤ := fun j ↦ X (.inl j)
    let d : I → MvPolynomial (Vars I) ℤ := fun i ↦ X (.inr i)
    have he : Sum.elim x d = X := by funext i; cases i <;> rfl
    have ha := congrArg (aeval (Sum.elim (change (transpose alternating) x) d) :
      MvPolynomial (Vars I) ℤ →ₐ[ℤ] MvPolynomial (Vars I) ℤ) h
    erw [experiment_eval (change (transpose alternating) x) d r,
      experiment_eval (change (transpose alternating) x) d s,
      polynomial_from_powers,polynomial_from_powers,he] at ha
    exact (aeval_X_left_apply (poly I r)).symm.trans
      (ha.trans (aeval_X_left_apply (poly I s)))
  intro h
  rw [degreePolynomial,degreePolynomial,power_polynomial,power_polynomial,h]

end DegreeInvariants.Overlap

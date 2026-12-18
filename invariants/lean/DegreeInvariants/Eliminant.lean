module

public import DegreeInvariants.SignProduct

/-!
# An integer eliminant with a degree-independent coefficient bound

For polynomials Q_i with nonnegative integer coefficients and
Q_i(1) = w_i^2, the sign product of their radicals is an integer
polynomial whose coefficients have absolute value at most
(∑ w_i)^(2^m). No bound on the degrees of the Q_i is used.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.SignProduct
open Polynomial Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  (q : ι → ℕ[X]) (w : ι → ℕ)

def piece (f : Choices ι) : ℕ[X] := ∏ i, q i ^ (multiplicity f i / 2)

def eliminant : ℤ[X] :=
  ∑ f : Choices ι, if ∀ i, Even (multiplicity f i) then
    C (unitSign f) * (piece q f).map (algebraMap ℕ ℤ) else 0

theorem evaluate (x : ℝ) (y : ι → ℝ) (h : ∀ i, aeval x (q i) = y i ^ 2) :
    aeval x (eliminant q) = product y := by
  rw [eliminant,map_sum,even_part]
  refine Finset.sum_congr rfl fun f _ => ?_
  split
  next hf =>
    rw [map_mul,aeval_C,aeval_map_algebraMap,piece,map_prod,monomial,eq_intCast]
    refine congrArg (_ * ·) (Finset.prod_congr rfl fun i _ => ?_)
    rw [map_pow,h,← pow_mul,Nat.two_mul_div_two_of_even (hf i)]
  next => exact map_zero _

private theorem single_coeff (p : ℕ[X]) (k : ℕ) : p.coeff k ≤ eval 1 p := by
  rw [eval_eq_sum_range]
  by_cases h : k ≤ p.natDegree
  · simpa using Finset.single_le_sum (f := fun i => p.coeff i * 1 ^ i)
      (fun i _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
  · rw [coeff_eq_zero_of_natDegree_lt (lt_of_not_ge h)]
    exact Nat.zero_le _

theorem coeff_bound (hw : ∀ i, eval 1 (q i) = w i ^ 2) (k : ℕ) :
    ((eliminant q).coeff k).natAbs ≤ (∑ i, w i) ^ (2 ^ Fintype.card ι) := by
  have hsum : (∑ f : Choices ι, ∏ i, w i ^ multiplicity f i) =
      (∑ i, w i) ^ (2 ^ Fintype.card ι) := by
    have e := Fintype.prod_sum (ι := Signs ι) (κ := fun _ => ι) (fun _ i => w i)
    simp only [powers]
    rw [← e, Finset.prod_const,Finset.card_univ]
    simp [Signs]
  rw [← hsum,eliminant,finsetSum_coeff]
  refine (Int.natAbs_sum_le ..).trans (Finset.sum_le_sum (fun f _ => ?_))
  split
  next he =>
    rw [coeff_C_mul,Int.natAbs_mul,sign_abs,one_mul,coeff_map]
    change Int.natAbs (((piece q f).coeff k:ℕ):ℤ) ≤ _
    rw [Int.natAbs_natCast]
    have v : eval 1 (piece q f) = ∏ i, w i ^ multiplicity f i := by
      rw [piece,eval_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [eval_pow,hw,← pow_mul,Nat.two_mul_div_two_of_even (he i)]
    simpa [v] using single_coeff (piece q f) k
  next => simp

end DegreeInvariants.SignProduct

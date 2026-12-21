module

public import DegreeInvariants.VarianceSeven
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# From the rational equations to the log likelihood and its negative indices

All four coordinates at every real stationary point are positive.
The index is measured in the linear model of dimension three.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Variance
open DegreeInvariants.Eliminant Finset QuadraticMap Filter

def entries : Direction →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun x := ![x 0,x 1,x 2,total x]
  map_add' x y := by funext i; fin_cases i <;> simp [total]; ring
  map_smul' c x := by funext i; fin_cases i <;> simp [total]; ring

def sample : Fin 4 → ℝ := ![1,1,1,14]
def positive (x : Direction) := ∀ i, 0 < entries x i

theorem all_positive {x : Direction} (h : good x) : positive x := by
  obtain ⟨i,rfl⟩ := complete h
  intro j
  fin_cases i <;> fin_cases j <;> norm_num [entries,point,total]

def curvature (s y : ℝ) := (2*s-y)/y^3

def form (x : Direction) : QuadraticForm ℝ Direction :=
  (weightedSumSquares ℝ (fun i ↦ curvature (sample i) (entries x i))).comp entries

def matrix (x : Direction) : Hessian ℝ :=
  let t := curvature 14 (total x)
  ⟨curvature 1 (x 0)+t,t,t,curvature 1 (x 1)+t,t,curvature 1 (x 2)+t⟩

theorem form_eq (x v : Direction) : form x v = (matrix x).value v := by
  rw [form,comp_apply,weightedSumSquares_apply,Fin.sum_univ_four]
  simp [smul_eq_mul,matrix,Hessian.value,sample,entries,total]
  ring

def predicted (i : Fin 7) := if i.val < 4 then 0 else 1

theorem signs (i : Fin 7) :
    (matrix (point ℝ i)).regular ∧ (matrix (point ℝ i)).index = predicted i := by
  fin_cases i <;> norm_num [Hessian.regular,Hessian.index,Hessian.second,Hessian.third,
    variation,matrix,point,curvature,total,predicted]

theorem actual_index (i : Fin 7) : sigNeg (form (point ℝ i)) = predicted i :=
  (Hessian.negative_index (signs i).1 (form_eq (point ℝ i))).trans (signs i).2

def count (k : ℕ) := Nat.card {x : {x : Direction // good x} // sigNeg (form x.val) = k}

theorem count_eq (k : ℕ) : count k = (univ.filter (fun i ↦ predicted i = k)).card := by
  let g : {i // predicted i = k} ≃
      {x : {x : Direction // good x} // sigNeg (form x.val) = k} :=
    (solutions ℝ).subtypeEquiv fun i ↦ by
      change predicted i = k ↔ sigNeg (form (point ℝ i)) = k
      rw [actual_index]
  rw [count,← Nat.card_congr g,Nat.card_eq_fintype_card,Fintype.card_subtype]

theorem indices : count 0 = 4 ∧ count 1 = 3 ∧ count 2 = 0 := by
  rw [count_eq,count_eq,count_eq]
  decide +kernel

def line (x v : Direction) (i : Fin 4) (t : ℝ) := entries x i+t*entries v i

def objective (x v : Direction) (t : ℝ) :=
  ∑ i, (Real.log (line x v i t) + sample i*(line x v i t)⁻¹)

def change (x v : Direction) (t : ℝ) :=
  ∑ i, (entries v i / line x v i t + sample i*(-entries v i / (line x v i t)^2))

variable {x : Direction} (v : Direction)

theorem slope (x : Direction) (i : Fin 4) (t : ℝ) :
    HasDerivAt (line x v i) (entries v i) t := by
  have h := (((hasDerivAt_id' t).mul_const (entries v i)).const_add (entries x i))
  rw [one_mul] at h
  exact h

theorem rate {t : ℝ} (ht : ∀ i, line x v i t ≠ 0) :
    HasDerivAt (objective x v) (change x v t) t := by
  unfold objective change
  apply HasDerivAt.fun_sum
  intro i _
  exact ((slope v x i t).log (ht i)).fun_add
    (((slope v x i t).fun_inv (ht i)).const_mul _)

theorem not_zero (hx : positive x) (v : Direction) (i) : line x v i 0 ≠ 0 := by
  simpa [line] using (hx i).ne'

theorem stationary (hx : good x) : HasDerivAt (objective x v) 0 0 := by
  have ho := rate v (not_zero (all_positive hx) v)
  suffices change x v 0 = 0 by rwa [this] at ho
  obtain ⟨i,rfl⟩ := complete hx
  fin_cases i <;> norm_num [change,Fin.sum_univ_four,line,entries,point,sample,total] <;> ring

private theorem scalar (hx : positive x) (i) :
    HasDerivAt (fun t ↦ entries v i / line x v i t + sample i*(-entries v i / (line x v i t)^2))
      (curvature (sample i) (entries x i) * (entries v i*entries v i)) 0 := by
  have h := slope v x i 0
  have hn := not_zero hx v i
  have h₁ := (hasDerivAt_const 0 (entries v i)).fun_div h hn
  have h₂ := (hasDerivAt_const 0 (-entries v i)).fun_div (h.pow 2) (pow_ne_zero _ hn)
  convert h₁.fun_add (h₂.const_mul (sample i)) using 1
  simp only [Pi.pow_apply,line,zero_mul,add_zero,curvature]
  have ne := (hx i).ne'
  field_simp
  ring

theorem second (hx : positive x) :
    HasDerivAt (deriv (objective x v)) (form x v) 0 := by
  have h : HasDerivAt (change x v) (form x v) 0 := by
    rw [form,comp_apply,weightedSumSquares_apply]
    simp only [smul_eq_mul]
    exact HasDerivAt.fun_sum (u := univ) fun i _ ↦ scalar v hx i
  apply h.congr_of_eventuallyEq
  apply Filter.Eventually.mono (eventually_all.mpr
    (fun i ↦ (slope v x i 0).continuousAt.eventually_ne (not_zero hx v i)))
  exact fun _ ht ↦ (rate v ht).deriv

theorem stationary_iff (hx : positive x) :
    (∀ v, HasDerivAt (objective x v) 0 0) ↔ good x := by
  refine ⟨fun h ↦ ?_,fun hg v ↦ stationary v hg⟩
  let l := (14-total x)/(total x)^2
  have ht : total x ≠ 0 := (hx 3).ne'
  have hu (i : Fin 3) : x i ≠ 0 := by
    fin_cases i
    · exact (hx 0).ne'
    · exact (hx 1).ne'
    · exact (hx 2).ne'
  have e (i : Fin 3) : (x i-1)/(x i)^2 - l = 0 := by
    let u : Direction := fun j ↦ if i = j then 1 else 0
    have hm := (rate u (not_zero hx u)).unique (h u)
    refine Eq.trans ?_ hm
    have hn := hu i
    fin_cases i <;>
      norm_num [u,l,change,line,entries,Fin.sum_univ_four,sample,total] at hn ht ⊢ <;>
      field_simp <;> ring
  refine ⟨l,fun i ↦ ?_,div_mul_cancel₀ _ (pow_ne_zero _ ht)⟩
  exact ((div_eq_iff (pow_ne_zero 2 (hu i))).mp (sub_eq_zero.mp (e i))).symm

end DegreeInvariants.Variance

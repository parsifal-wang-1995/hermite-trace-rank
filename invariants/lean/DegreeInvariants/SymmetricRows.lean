module

public import Mathlib.Data.Sym.Card
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Products of n linear observations on a common vector space

A matrix row is obtained by evaluating homogeneous products on a
d-dimensional vector. Independent rows imply at most binom(d+n-1,n)
vectors. Both row and column multipliers are allowed.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Tropical
open Module Finset
open scoped Classical

variable {K I J P D : Type} [Field K] [Fintype I] [Fintype P]

def indices (u : I → D) : Sym D (Fintype.card I) :=
  Sym.mk (univ.val.map u) (by simp)

def monomial (x : D → K) {n : ℕ} (m : Sym D n) : K := (m.toMultiset.map x).prod

theorem monomial_indices (x : D → K) (u : I → D) :
    monomial x (indices u) = ∏ i, x (u i) := by
  change ((univ.val.map u).map x).prod = _
  rw [Multiset.map_map,prod_eq_multiset_prod]
  rfl

variable [Fintype D]

theorem expansion (x : D → K) (L : I → D → K) :
    (∏ i, ∑ j, L i j * x j) =
      ∑ u : I → D, (∏ i, L i (u i)) * monomial x (indices u) := by
  classical
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [monomial_indices,prod_mul_distrib]

theorem symmetric_bound (x : P → D → K) (L : P → I → D → K) (a b : P → K)
    (h : LinearIndependent K (fun p : P ↦ fun q : P ↦
      a p * b q * ∏ i, ∑ j, L q i j * x p j)) :
    Fintype.card P ≤ (Fintype.card D + Fintype.card I - 1).choose (Fintype.card I) := by
  classical
  let z (p : P) (m : Sym D (Fintype.card I)) := a p * monomial (x p) m
  have hz : LinearIndependent K z := by
    rw [Fintype.linearIndependent_iff] at h ⊢
    intro c hc
    apply h
    funext q
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply,Pi.zero_apply,smul_eq_mul,expansion]
    simp_rw [Finset.mul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun u _ ↦ ?_
    have hx := congrFun hc (indices u)
    rw [Finset.sum_apply] at hx
    simp only [Pi.smul_apply,Pi.zero_apply,smul_eq_mul,z] at hx
    rw [← mul_zero (b q * (∏ i, L q i (u i))),← hx,Finset.mul_sum]
    exact sum_congr rfl fun p _ ↦ by ac_rfl
  have hd := hz.fintype_card_le_finrank
  rwa [finrank_pi,Sym.card_sym_eq_choose] at hd

variable [Fintype J]

theorem subspace_bound (V : Submodule K (J → K)) (x : P → J → K)
    (hx : ∀ p, x p ∈ V) (w : P → I → J) (a b : P → K)
    (h : LinearIndependent K (fun p : P ↦ fun q : P ↦ a p * b q * ∏ i, x p (w q i))) :
    Fintype.card P ≤ (finrank K V + Fintype.card I - 1).choose (Fintype.card I) := by
  let B := Module.finBasis K V
  let y (p : P) : V := ⟨x p,hx p⟩
  let z (p : P) (j : Fin (finrank K V)) := B.repr (y p) j
  let L (q : P) (i : I) (j : Fin (finrank K V)) := (B j).val (w q i)
  have he (p q : P) (i : I) : ∑ j, L q i j * z p j = x p (w q i) := by
    have ht := congrArg (fun v : V ↦ v.val (w q i)) (B.sum_repr (y p))
    rw [Submodule.coe_sum,Finset.sum_apply] at ht
    refine Eq.trans ?_ ht
    exact sum_congr rfl fun j _ ↦ mul_comm _ _
  have hl : LinearIndependent K (fun p : P ↦ fun q : P ↦
      a p * b q * ∏ i, ∑ j, L q i j * z p j) := by
    simp_rw [he]
    exact h
  simpa only [Fintype.card_fin] using symmetric_bound z L a b hl

end DegreeInvariants.Tropical

module

public import DegreeInvariants.NilReduction

/-!
# Minimal rank of a cubic trace tensor

The three linear factors in a rank-one summand are independent.
The tensor is symmetric, but no equality of factors is imposed.
Only the multiplication on the reduced algebra is used in the comparison.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Cubic
open Module

def tensor (K A : Type) [Field K] [CommRing A] [Algebra K A] (x y z : A) :=
  Algebra.trace K A (x*y*z)

def Decomposes (K A : Type) [Field K] [CommRing A] [Algebra K A] (r : ℕ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (u v w : J → Dual K A),
    Fintype.card J ≤ r ∧ ∀ x y z : A, tensor K A x y z = ∑ j, u j x * v j y * w j z

def Exact (K A : Type) [Field K] [CommRing A] [Algebra K A] (r : ℕ) : Prop :=
  Decomposes K A r ∧ ∀ k, Decomposes K A k → r ≤ k

variable {K A B : Type} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
  {π : A →ₐ[K] B} {r : ℕ}

def NilMap.pair (h : NilMap π) : B →ₗ[K] Dual K B :=
  ((Algebra.lmul K B).toLinearMap).compr₂ h.weight

theorem NilMap.apply_pair (h : NilMap π) (x y : B) : h.pair x y = h.weight (x*y) := rfl

attribute [local instance] IsArtinianRing.fieldOfSubtypeIsMaximal in
theorem support [IsReduced B] [IsArtinianRing B] {x : B} (hx : x ≠ 0) :
    ∃ y, IsIdempotentElem (x*y) ∧ x*y ≠ 0 := by
  let e := IsArtinianRing.equivPi B
  let y := e.symm (fun i ↦ (e x i)⁻¹)
  have eh : (x*y)*x = x := by
    apply e.injective
    rw [map_mul,map_mul,show e y = _ from e.apply_symm_apply _]
    funext i
    exact mul_inv_mul_cancel _
  refine ⟨y,?_,?_⟩
  · rw [IsIdempotentElem,← mul_assoc,eh]
  intro he
  exact hx (by rw [← eh,he,zero_mul])

theorem NilMap.injective [CharZero K] [FiniteDimensional K A] [IsReduced B]
    (h : NilMap π) : Function.Injective h.pair := by
  have : FiniteDimensional K B := Module.Finite.of_surjective π.toLinearMap h.onto
  have : IsArtinianRing B := .of_finite K B
  apply (injective_iff_map_eq_zero _).mpr
  intro x he
  by_contra hx
  obtain ⟨y,hi,hn⟩ := support hx
  exact h.faithful hi hn (DFunLike.congr_fun he y)

theorem NilMap.pullback (h : NilMap π) (x y z : A) :
    tensor K A x y z = h.pair (π x * π y) (π z) := by
  rw [apply_pair,← map_mul,← map_mul,h.eval,tensor]

theorem NilMap.upper (h : NilMap π) (a : HasAlgorithm K B r) : Decomposes K A r := by
  obtain ⟨J,_,u,v,w,hr,he⟩ := a
  refine ⟨J,inferInstance,fun i ↦ (u i).comp π.toLinearMap,fun i ↦ (v i).comp π.toLinearMap,
    fun i ↦ (h.pair (w i)).comp π.toLinearMap,hr,fun x y z ↦ ?_⟩
  rw [h.pullback,he]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,
    LinearMap.comp_apply,AlgHom.toLinearMap_apply]

theorem NilMap.lower [CharZero K] [FiniteDimensional K A] [IsReduced B]
    (h : NilMap π) (a : Decomposes K A r) : HasAlgorithm K B r := by
  obtain ⟨J,_,u,v,w,hr,he⟩ := a
  let s := h.sectionMap
  obtain ⟨g,hg⟩ := h.pair.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr h.injective)
  refine ⟨J,inferInstance,fun i ↦ (u i).comp s,fun i ↦ (v i).comp s,
    fun i ↦ g ((w i).comp s),hr,fun x y ↦ ?_⟩
  have eq : h.pair (x*y) = ∑ i, (u i (s x) * v i (s y)) • (w i).comp s := by
    apply LinearMap.ext
    intro z
    have e := he (s x) (s y) (s z)
    rw [h.pullback,h.right,h.right,h.right] at e
    simpa only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,
      LinearMap.comp_apply] using e
  have e := congrArg g eq
  rw [show g (h.pair (x*y)) = x*y from DFunLike.congr_fun hg _,map_sum] at e
  simpa only [map_smul,LinearMap.comp_apply] using e

theorem NilMap.comparison [CharZero K] [FiniteDimensional K A] [IsReduced B]
    (h : NilMap π) : Exact K A r ↔ ExactRank K B r :=
  ⟨fun a ↦ ⟨h.lower a.1,fun _ c ↦ a.2 _ (h.upper c)⟩,
   fun a ↦ ⟨h.upper a.1,fun _ c ↦ a.2 _ (h.lower c)⟩⟩

theorem reduction_iff [CharZero K] [FiniteDimensional K A] :
    Exact K A r ↔ ExactRank K (Red A) r := by
  have := red_reduced A
  exact (reduction K A).comparison

theorem reduced_iff [CharZero K] [FiniteDimensional K A] [IsReduced A] :
    Exact K A r ↔ ExactRank K A r :=
  (show NilMap (AlgHom.id K A) from
    ⟨Function.surjective_id,fun x hx ↦ (show x = 0 from hx) ▸ IsNilpotent.zero⟩).comparison

end DegreeInvariants.Cubic

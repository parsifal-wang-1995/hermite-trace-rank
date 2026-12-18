module

public import DegreeInvariants.Torus
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Base change of the torus quotient

The quotient is defined by explicit equations in coordinates and
inverses. Its universal property supplies both maps in the scalar
extension isomorphism. Generic dimensions are therefore independent
of the coefficient realization.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Sheets.Data
open Algebra Module MvPolynomial
open scoped TensorProduct

variable {K L I : Type*} [Field K] [Field L] [Fintype I]
  {J : I → Type*} [∀ i, Fintype (J i)] (D : Data K J)

section Universal
variable {A : Type*} [CommRing A] [Algebra K A]

theorem torus_hom {y u : I → A} (inv : ∀ i, y i * u i = 1)
    (sol : (D.over (algebraMap K A)).constantSystem y) :
    ∃ f : D.Torus →ₐ[K] A, (∀ i, f (D.coord i) = y i) ∧ ∀ i, f (D.recip i) = u i := by
  let p : MvPolynomial (I ⊕ I) K →ₐ[K] A := aeval (Sum.elim y u)
  have le : D.relations ≤ RingHom.ker p.toRingHom := by
    rw [relations,Ideal.span_le]
    rintro _ (⟨i,rfl⟩ | ⟨i,rfl⟩)
    · change p (D.row i) = 0
      simpa only [p,row,map_sum,map_mul,map_prod,map_pow,aeval_C,aeval_X,Sum.elim_inl,over]
        using sol i
    · apply RingHom.mem_ker.mpr
      simp only [map_sub,map_mul,map_one,sub_eq_zero]
      have he (j : I ⊕ I) : p.toRingHom (X j) = Sum.elim y u j := aeval_X _ _
      rw [he,he]
      exact inv i
  let f := Ideal.Quotient.liftₐ D.relations p (fun _ h => le h)
  have x (i : I ⊕ I) : f (Ideal.Quotient.mk _ (X i)) = Sum.elim y u i := by
    change p (X i) = _
    exact aeval_X _ _
  exact ⟨f,fun i => x (.inl i),fun i => x (.inr i)⟩

theorem torus_ext {f g : D.Torus →ₐ[K] A} (coord : ∀ i, f (D.coord i) = g (D.coord i))
    (recip : ∀ i, f (D.recip i) = g (D.recip i)) : f = g := by
  apply AlgHom.ext_of_adjoin_eq_top D.presentation.gen
  rintro _ (⟨i,rfl⟩ | ⟨i,rfl⟩)
  · exact coord i
  · exact recip i

end Universal

set_option backward.isDefEq.respectTransparency false in
theorem finrank_over [Algebra K L] :
    finrank L (D.over (algebraMap K L)).Torus = finrank K D.Torus := by
  let P := D.over (algebraMap K L)
  let ι : D.Torus →ₐ[K] L ⊗[K] D.Torus := Algebra.TensorProduct.includeRight
  have e : (D.over (algebraMap K P.Torus)).constantSystem P.coord := by
    intro i
    change ∑ j, algebraMap K P.Torus (D.c i j) * ∏ v, P.coord v ^ D.α i j v = 0
    simp_rw [IsScalarTower.algebraMap_apply K L P.Torus]
    exact P.presentation.sol i
  obtain ⟨f,fy,fu⟩ := D.torus_hom P.presentation.inv e
  have sol : (P.over (algebraMap L (L ⊗[K] D.Torus))).constantSystem
      (fun i => ι (D.coord i)) := by
    intro i
    have a := D.presentation.sol.map (A := L ⊗[K] D.Torus) ι.toRingHom i
    have comm (x : K) : ι.toRingHom (algebraMap K D.Torus x) =
        algebraMap L (L ⊗[K] D.Torus) (algebraMap K L x) :=
      (ι.commutes _).trans (IsScalarTower.algebraMap_apply _ _ _ _)
    simp only [over,comm] at a
    exact a
  obtain ⟨g,gy,gu⟩ := P.torus_hom
    (u := fun i => ι (D.recip i)) (fun i => by rw [← map_mul,D.presentation.inv]; exact ι.map_one) sol
  let k : L ⊗[K] D.Torus →ₐ[L] P.Torus := AlgHom.liftEquiv K L D.Torus P.Torus f
  have kι (a : D.Torus) : k (ι a) = f a := by
    change AlgHom.liftEquiv K L D.Torus P.Torus f (1 ⊗ₜ[K] a) = _
    rw [AlgHom.liftEquiv_tmul,one_smul]
  have kg : k.comp g = AlgHom.id L P.Torus := by
    apply P.torus_ext
    · intro i
      rw [AlgHom.comp_apply,gy,kι,fy,AlgHom.id_apply]
    · intro i
      rw [AlgHom.comp_apply,gu,kι,fu,AlgHom.id_apply]
  have gk : g.comp k = AlgHom.id L (L ⊗[K] D.Torus) := by
    apply Algebra.TensorProduct.ext_ring
    apply D.torus_ext (A := L ⊗[K] D.Torus)
    · intro i
      change g (k (ι _)) = ι _
      rw [kι,fy,gy]
    · intro i
      change g (k (ι _)) = ι _
      rw [kι,fu,gu]
  exact (AlgEquiv.ofAlgHom g k gk kg).toLinearEquiv.finrank_eq.trans finrank_baseChange

/-- One field of universal independent coefficients realizes the common
dimension. The right-hand side depends only on the marked exponents. -/
theorem generic_dimension [CharZero K] (gen : D.generic) :
    let R := MvPolynomial (Σ i, J i) ℚ
    let H := FractionRing R
    let U : Data H J := ⟨fun i j => algebraMap R H (X ⟨i,j⟩),D.α,D.d,D.bound⟩
    finrank K D.Torus = finrank H U.Torus := by
  let R := MvPolynomial (Σ i, J i) ℚ
  let H := FractionRing R
  let U : Data H J := ⟨fun i j => algebraMap R H (X ⟨i,j⟩),D.α,D.d,D.bound⟩
  let c := fun t : Σ i, J i => D.c t.1 t.2
  let a : R →+* K := (aeval c).toRingHom
  have inj : Function.Injective a := gen
  let f : H →+* K := IsFractionRing.lift inj
  let : Algebra H K := f.toAlgebra
  have hc : ∀ i j, f (U.c i j) = D.c i j := by
    intro i j
    change IsFractionRing.lift inj (algebraMap R H (X ⟨i,j⟩)) = _
    rw [IsFractionRing.lift_algebraMap]
    exact aeval_X c _
  have eq : U.over (algebraMap H K) = D := by
    have he : (fun i j => f (U.c i j)) = D.c := funext fun i => funext (hc i)
    change Data.mk (fun i j => f (U.c i j)) D.α D.d D.bound = D
    rw [he]
  have d := U.finrank_over (L := K)
  rw [eq] at d
  exact d

end DegreeInvariants.Sheets.Data

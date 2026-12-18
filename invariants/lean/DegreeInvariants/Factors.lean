module

public import DegreeInvariants.Torus
public import DegreeInvariants.Multiplication

/-!
# Field factors and multiplication rank for generic systems
-/

@[expose] public section
noncomputable section
open Module
namespace DegreeInvariants

theorem HasAlgorithm.transport {K A B : Type*} [Field K] [Ring A] [Ring B]
    [Algebra K A] [Algebra K B] {r : ℕ} (alg : HasAlgorithm K A r) (e : A ≃ₐ[K] B) :
    HasAlgorithm K B r := by
  obtain ⟨J,_,l,m,v,hr,h⟩ := alg
  refine ⟨J,_,fun j => (l j).comp e.symm.toLinearMap,
    fun j => (m j).comp e.symm.toLinearMap,fun j => e (v j),hr,?_⟩
  intro x y
  simpa only [map_mul,map_sum,map_smul,AlgEquiv.apply_symm_apply,
    LinearMap.comp_apply,AlgEquiv.toLinearMap_apply] using congrArg e (h (e.symm x) (e.symm y))

theorem ExactRank.transport {K A B : Type*} [Field K] [Ring A] [Ring B]
    [Algebra K A] [Algebra K B] {r : ℕ} (alg : ExactRank K A r) (e : A ≃ₐ[K] B) :
    ExactRank K B r :=
  ⟨alg.1.transport e,fun r' a => alg.2 r' (a.transport e.symm)⟩

/-- Splitting is the existence of an algebra isomorphism with a product
of exactly N copies of the ground field. -/
def Split (K A : Type*) [Field K] [CommRing A] [Algebra K A] : Prop :=
  Nonempty (A ≃ₐ[K] (Fin (finrank K A) → K))

theorem Split.rank {K A : Type*} [Field K] [Infinite K] [CommRing A] [Algebra K A]
    (s : Split K A) : ExactRank K A (finrank K A) := by
  obtain ⟨e⟩ := s
  have d := e.toLinearEquiv.finrank_eq
  have p := split_exact_rank (K := K) (I := Fin (finrank K A)) (F := fun _ => K)
    (d.symm.trans (Fintype.card_fin _).symm)
  rw [← d] at p
  exact p.transport e.symm

namespace Sheets
open Data
variable {F I : Type*} [Field F] [CharZero F] [IsAlgClosed F] [Fintype I]
  {J : I → Type*} [∀ i, Fintype (J i)] [∀ i, Nonempty (J i)]
  {D : Data F J} {w : ∀ i, J i → ℕ} {h : ℕ}

namespace Generated
variable {E : Type*} [Field E] [Algebra (RatFunc F) E] {y u : I → E}

omit [CharZero F] [IsAlgClosed F] [∀ i, Nonempty (J i)] in
theorem point_of_field (a : Generated (D.twist w h) y u) :
    D.point w h ((algebraMap (RatFunc F) E).comp RatFunc.C)
      (algebraMap (RatFunc F) E RatFunc.X) y :=
  untwist (a.nz (RingHom.id _)) a.sol

theorem degree_one (a : Generated (D.twist w h) y u) (gen : D.generic) (hh : 2 ≤ h) :
    finrank (RatFunc F) E = 1 ↔ D.rescalable w := by
  constructor
  · intro d
    obtain ⟨e⟩ := nonempty_algEquiv_iff_finrank_eq_one.mpr d
    have r := a.point_of_field.map e.symm.toRingEquiv.toRingHom
    have comp : e.symm.toRingEquiv.toRingHom.comp ((algebraMap (RatFunc F) E).comp RatFunc.C)
        = RatFunc.C := RingHom.ext fun t => e.symm.commutes (RatFunc.C t)
    have par : e.symm.toRingEquiv.toRingHom (algebraMap (RatFunc F) E RatFunc.X) =
        RatFunc.X := e.symm.commutes _
    rw [comp,par] at r
    exact r.rational gen hh
  intro hw
  let f := algebraMap (RatFunc F) E
  let : Algebra F E := (f.comp RatFunc.C).toAlgebra
  let : CharZero E := charZero_of_injective_algebraMap f.injective
  have hz : f RatFunc.X ≠ 0 := fun e => RatFunc.X_ne_zero
    (f.injective (e.trans (map_zero f).symm))
  obtain ⟨v,hv⟩ := point.from_constants (F := F) (z := f RatFunc.X) (y := y)
    a.point_of_field gen (by omega) hz hw
  have pre (i : I) : ∃ t, f t = y i := by
    obtain ⟨c,hc⟩ := hv i
    change f RatFunc.X ^ v i * y i = f (RatFunc.C c) at hc
    refine ⟨(RatFunc.X ^ v i)⁻¹ * RatFunc.C c, ?_⟩
    rw [map_mul,map_inv₀,map_zpow₀,← hc,inv_mul_cancel_left₀ (zpow_ne_zero _ hz)]
  rw [Algebra.finrank_eq_one_iff_bijective_algebraMap]
  refine ⟨f.injective,?_⟩
  change Function.Surjective (Algebra.ofId (RatFunc F) E)
  rw [← AlgHom.range_eq_top,eq_top_iff,← a.gen,Algebra.adjoin_le_iff]
  rintro _ (⟨i,rfl⟩ | ⟨i,rfl⟩)
  · exact pre i
  · obtain ⟨t,ht⟩ := pre i
    refine ⟨t⁻¹,?_⟩
    change f t⁻¹ = u i
    rw [map_inv₀,ht]
    exact inv_eq_of_mul_eq_one_right (a.inv i)

end Generated
end Sheets
end DegreeInvariants

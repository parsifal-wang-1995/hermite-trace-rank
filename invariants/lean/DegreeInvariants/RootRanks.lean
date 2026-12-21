module

public import DegreeInvariants.HermiteIdentity
public import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Polynomial equations, distinct roots and the cubic trace tensor

The coefficient algebra is the original quotient. Its length is finite.
Repeated zeros and the zero algebra are permitted.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Cubic
open MvPolynomial RealBlocks
open scoped TensorProduct

variable {ι : Type} (I : Ideal (MvPolynomial ι ℝ))

abbrev Coordinate := MvPolynomial ι ℝ ⧸ I
abbrev Roots (L : Type) [Field L] [Algebra ℝ L] :=
  {x : ι → L // ∀ p ∈ I, aeval x p = 0}

def points (L : Type) [Field L] [Algebra ℝ L] : Roots I L ≃ (Coordinate I →ₐ[ℝ] L) := by
  let q := Ideal.Quotient.mkₐ ℝ I
  let f : Roots I L → (Coordinate I →ₐ[ℝ] L) :=
    fun x ↦ Ideal.Quotient.liftₐ I (aeval x.val) x.property
  have e (x : Roots I L) (p : MvPolynomial ι ℝ) : f x (q p) = aeval x.val p := rfl
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro x y he
    apply Subtype.ext
    funext i
    have h := DFunLike.congr_fun he (q (X i))
    rwa [e,e,aeval_X,aeval_X] at h
  intro g
  let z := fun i ↦ g (q (X i))
  have eq : aeval z = g.comp q := MvPolynomial.algHom_ext fun i ↦ aeval_X _ i
  have hz (p : MvPolynomial ι ℝ) (hp : p ∈ I) : aeval z p = 0 := by
    have h : q p = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hp
    rw [eq,AlgHom.comp_apply,h,map_zero]
  refine ⟨⟨z,hz⟩,AlgHom.ext fun u ↦ ?_⟩
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mkₐ_surjective ℝ I u
  exact DFunLike.congr_fun eq p

variable [FiniteDimensional ℝ (Coordinate I)]

theorem finite_roots (L : Type) [Field L] [Algebra ℝ L] : Finite (Roots I L) := by
  let A := Coordinate I
  have : IsReduced (Red A) := red_reduced A
  have : FiniteDimensional ℝ (Red A) :=
    Module.Finite.of_surjective (quotient ℝ A).toLinearMap (reduction ℝ A).onto
  obtain ⟨U,V,_,_,⟨e⟩⟩ := RealBlocks.decomposition (Red A)
  let a := e.trans (RealBlocks.group U V).symm
  let b := ((points I L).trans (characters ℝ A L).symm).trans
    (a.arrowCongr (AlgEquiv.refl : L ≃ₐ[ℝ] L))
  let c := b.trans (Characters.equiv (F := RealBlocks.Factor U V)).symm
  exact Finite.of_equiv _ c.symm

theorem root_ranks :
    Exact ℝ (Coordinate I) (sigPos (hermite (Coordinate I)) + 2*sigNeg (hermite (Coordinate I))) ∧
    Exact ℂ (ℂ ⊗[ℝ] Coordinate I) (Nat.card (Roots I ℂ)) ∧
    signature (Coordinate I) = (Nat.card (Roots I ℝ):ℤ) := by
  rw [Nat.card_congr (points I ℂ),Nat.card_congr (points I ℝ)]
  exact ⟨(ranks _).1,complex_identity _,(real_identity _).1⟩

theorem hermite {r d : ℕ} (hr : Exact ℝ (Coordinate I) r)
    (hd : Exact ℂ (ℂ ⊗[ℝ] Coordinate I) d) :
    (Nat.card (Roots I ℝ):ℤ) = 3*(d:ℤ)-2*r ∧
    signature (Coordinate I) = (Nat.card (Roots I ℝ):ℤ) ∧
    Nat.card (Roots I ℂ) = d := by
  obtain ⟨e,_,c,_⟩ := recover _ hr hd
  rw [Nat.card_congr (points I ℝ),Nat.card_congr (points I ℂ)]
  exact ⟨(real_identity _).1.symm.trans e,(real_identity _).1,c⟩

end DegreeInvariants.Cubic

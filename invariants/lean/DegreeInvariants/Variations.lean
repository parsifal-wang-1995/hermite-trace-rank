module

public import Mathlib.RingTheory.Smooth.Field
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.Tactic.Ring

/-!
# Varying generic coefficients while keeping the parameter fixed

Over a characteristic-zero field any extension is formally smooth.
First prescribe independent infinitesimal changes on a polynomial
subalgebra, then extend them to the ambient field. This takes account
of constants, such as candidate poles, depending on the coefficients.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Sheets
open TrivSqZeroExt MvPolynomial

variable {F : Type*} [Field F] {I : Type*} {J : I → Type*}

private theorem smooth (K L : Type*) [Field K] [Field L] [CharZero K] [Algebra K L] :
    Algebra.FormallySmooth K L := by
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis K L
  have := hs.isAlgebraic_field
  exact Algebra.FormallySmooth.of_algebraicIndependent_of_isSeparable hs.1

private theorem lift {R : Type*} [CommRing R] [Algebra R F] [Algebra.FormallySmooth R F]
    (d : R →+* TrivSqZeroExt F F) (e : ∀ r, (d r).fst = algebraMap R F r) :
    ∃ φ : F →+* TrivSqZeroExt F F, (∀ x, (φ x).fst = x) ∧ ∀ r, φ (algebraMap R F r) = d r := by
  let : Algebra R (TrivSqZeroExt F F) := d.toAlgebra
  let g : TrivSqZeroExt F F →ₐ[R] F :=
    { (fstHom ℤ F F).toRingHom with commutes' := e }
  have onto : Function.Surjective g := fst_surjective
  have nil : IsNilpotent (RingHom.ker g.toRingHom) := by
    refine ⟨2, ?_⟩
    change RingHom.ker g.toRingHom ^ 2 = ⊥
    refine (sq (RingHom.ker g.toRingHom)).trans (eq_bot_iff.mpr (Ideal.mul_le.mpr ?_))
    intro x hx y hy
    change x.fst = 0 at hx
    change y.fst = 0 at hy
    apply Ideal.mem_bot.mpr
    ext <;> simp [hx,hy]
  let f := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id R F) g onto nil
  exact ⟨f.toRingHom, fun x => Algebra.FormallySmooth.liftOfSurjective_apply
    (AlgHom.id R F) g onto nil x, f.commutes⟩

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem vary_independent {K : Type*} [Field K] [CharZero K] [Algebra K F]
    {c : I → F} (hc : AlgebraicIndependent K c) (b : I → F) :
    ∃ φ : F →+* TrivSqZeroExt F F, (∀ x, (φ x).fst = x) ∧
      (∀ y, (φ (algebraMap K F y)).snd = 0) ∧ ∀ i, (φ (c i)).snd = b i := by
  let A := Algebra.adjoin K (Set.range c)
  let L := IntermediateField.adjoin K (Set.range c)
  have : Algebra.FormallySmooth A L :=
    Algebra.FormallySmooth.of_isLocalization (nonZeroDivisors A)
  have := smooth L F
  have := Algebra.FormallySmooth.comp A L F
  let a := (inlHom F F).comp (algebraMap K F)
  let v : I → TrivSqZeroExt F F := fun i => ⟨c i,b i⟩
  let d := eval₂Hom a v
  have e : (fstHom ℤ F F).toRingHom.comp d = (aeval c : MvPolynomial I K →ₐ[K] F).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · change (d (C r)).fst = aeval c (C r)
      rw [show d (C r) = a r from eval₂Hom_C _ _ _, aeval_C]
      rfl
    · change (d (X i)).fst = aeval c (X i)
      rw [show d (X i) = v i from eval₂Hom_X' _ _ _, aeval_X]
      rfl
  let f : A →+* TrivSqZeroExt F F := d.comp hc.aevalEquiv.symm.toRingHom
  have comm : ∀ r, (f r).fst = algebraMap A F r := by
    intro r
    obtain ⟨p,rfl⟩ := hc.aevalEquiv.surjective r
    change (d (hc.aevalEquiv.symm (hc.aevalEquiv p))).fst =
      algebraMap (Algebra.adjoin K (Set.range c)) F (hc.aevalEquiv p)
    rw [AlgEquiv.symm_apply_apply,hc.algebraMap_aevalEquiv]
    exact DFunLike.congr_fun e p
  obtain ⟨φ,base,he⟩ := lift f comm
  have act (p : MvPolynomial I K) : φ (aeval c p) = d p := by
    rw [← hc.algebraMap_aevalEquiv, he]
    change d (hc.aevalEquiv.symm (hc.aevalEquiv p)) = _
    rw [AlgEquiv.symm_apply_apply]
  refine ⟨φ,base,fun y => ?_,fun i => ?_⟩
  · rw [← aeval_C (f := c) y,act,show d (C y) = a y from eval₂Hom_C _ _ _]
    rfl
  · rw [← aeval_X (R := K) c i,act,show d (X i) = v i from eval₂Hom_X' _ _ _]
    rfl

/-- A marked family admits arbitrary independent infinitesimal changes. -/
def Vary (c : ∀ i, J i → F) : Prop :=
  ∀ b : ∀ i, J i → F, ∃ φ : F →+* TrivSqZeroExt F F,
    (∀ x, (φ x).fst = x) ∧ ∀ i j, (φ (c i j)).snd = b i j

theorem vary_generic [CharZero F] {c : ∀ i, J i → F}
    (gen : AlgebraicIndependent ℚ (fun t : Σ i, J i => c t.1 t.2)) : Vary c := by
  intro b
  obtain ⟨φ,base,_,act⟩ := vary_independent gen (fun t => b t.1 t.2)
  exact ⟨φ,base,fun i j => act ⟨i,j⟩⟩

end DegreeInvariants.Sheets

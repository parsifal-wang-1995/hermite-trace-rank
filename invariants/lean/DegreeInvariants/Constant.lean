module

public import DegreeInvariants.Monomial

/-!
# Constants of a generic torus system

At a solution in an arbitrary extension field, the ordinary logarithmic
Jacobian is invertible, by independent changes of the coefficients.
If a coordinate were transcendental over the coefficient field, it could
move infinitesimally while keeping the coefficients fixed. Its tangent
would give a nonzero kernel vector.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Sheets
open TrivSqZeroExt

variable {F E I : Type*} [Field F] [CharZero F] [Field E] [CharZero E]
  [Fintype I] {J : I → Type*}

namespace Data

def generic (D : Data F J) : Prop :=
  AlgebraicIndependent ℚ (fun t : Σ i, J i => D.c t.1 t.2)

def over {R A : Type*} [CommRing R] [CommRing A] (D : Data R J) (f : R →+* A) :
    Data A J where
  c i j := f (D.c i j)
  α := D.α
  d := D.d
  bound := D.bound

variable [∀ i, Fintype (J i)] {D : Data F J} {y : I → E}

/-- The ordinary equations with no varying parameter. -/
def constantSystem {R : Type*} [CommRing R] (D : Data R J) (y : I → R) : Prop :=
  ∀ i, ∑ j, D.c i j * ∏ v, y v ^ D.α i j v = 0

theorem constantSystem.map {R A : Type*} [CommRing R] [CommRing A] {C : Data R J}
    {x : I → R} (sol : C.constantSystem x) (g : R →+* A) :
    (C.over g).constantSystem (fun i => g (x i)) := by
  intro i
  simpa only [over,map_sum,map_mul,map_prod,map_pow,map_zero] using congrArg g (sol i)

omit [CharZero E] in
private theorem const_lift {A : Data E J} (sol : A.constantSystem y)
    (φ : E →+* TrivSqZeroExt E E) :
    A.lifted (fun _ => Finset.univ) (fun _ _ => 1) φ (fun i => φ (y i)) (fun _ => 1) := by
  intro i
  have h := congrArg φ (sol i)
  simpa only [map_sum,map_mul,map_prod,map_pow,map_zero,inl_one,mul_one,term,one_pow] using h

variable [∀ i, Nonempty (J i)] [Algebra F E]

omit [CharZero F] [Algebra F E] in
theorem constant_simple {A : Data E J} (g : A.generic) (nz : ∀ i, y i ≠ 0)
    (sol : A.constantSystem y) :
    let T := A.value y (fun _ => 1) (fun _ _ => 1)
    (∀ i, ∑ j, T i j = 0) ∧ Function.Injective (A.jacobian (fun _ => Finset.univ) T) :=
  simple (D := A) (vary_generic g) nz (fun _ => one_ne_zero)
    (fun _ _ => one_ne_zero) (fun _ => Finset.univ_nonempty)
    (fun φ base => ⟨_,_,fun i => base (y i),fun _ => fst_one, const_lift sol φ⟩)

omit [CharZero F] [Algebra F E] in
theorem no_tangent {A : Data E J} (g : A.generic) (nz : ∀ i, y i ≠ 0)
    (sol : A.constantSystem y) {u : I → TrivSqZeroExt E E} (hu : ∀ i, (u i).fst = y i)
    (zero : (A.over (inlHom E E)).constantSystem u) (k : I) :
    (u k).snd = 0 := by
  have one : ∀ _i : I, (1 : E) ≠ 0 := fun _ => one_ne_zero
  have inj := (constant_simple g nz sol).2
  have l : A.lifted (fun _ => Finset.univ) (fun _ _ => 1) (inlHom E E) u (fun _ => 1) := by
    intro i
    simpa only [over,term,inl_one,one_pow,mul_one] using zero i
  have e : slope u - slope (fun _ : I => (1 : TrivSqZeroExt E E)) = 0 := by
    apply inj
    rw [map_zero]
    funext i
    have h := (linearize nz one (fun _ => rfl) hu (fun _ => fst_one) l i).2
    have he : ∀ t : E, (inlHom E E t).snd = 0 := fun _ => rfl
    simpa only [he,zero_mul,Finset.sum_const_zero,zero_add,Pi.zero_apply] using h
  have h := congrFun e k
  simp only [Pi.sub_apply,Pi.zero_apply,slope,hu,snd_one,fst_one,zero_div,sub_zero] at h
  exact (div_eq_zero_iff.mp h).resolve_right (nz k)

theorem constant_algebraic (gen : D.generic) (nz : ∀ i, y i ≠ 0)
    (sol : (D.over (algebraMap F E)).constantSystem y) (k : I) : IsAlgebraic F (y k) := by
  let A := D.over (algebraMap F E)
  have g : A.generic := gen.map' (f := IsScalarTower.toAlgHom ℚ F E)
    (IsScalarTower.toAlgHom ℚ F E).injective
  by_contra tr
  have ind : AlgebraicIndependent F (fun _ : Unit => y k) :=
    (algebraicIndependent_singleton_iff ()).mpr tr
  obtain ⟨φ,base,fixed,move⟩ := vary_independent ind (fun _ => 1)
  have hfixed (i : I) (j : J i) : φ (A.c i j) = inlHom E E (A.c i j) :=
    TrivSqZeroExt.ext (base _) (fixed _)
  have sys : (A.over (inlHom E E)).constantSystem (fun i => φ (y i)) := by
    intro i
    change ∑ j, inlHom E E (A.c i j) * ∏ v, φ (y v) ^ A.α i j v = 0
    simp_rw [← hfixed]
    exact sol.map φ i
  exact zero_ne_one ((no_tangent g nz sol (fun i => base (y i)) sys k).symm.trans (move ()))

end Data

omit [CharZero F] [CharZero E] in
theorem in_constants [IsAlgClosed F] [Algebra F E] {x : E} (alg : IsAlgebraic F x) :
    ∃ a : F, algebraMap F E a = x := by
  have := IntermediateField.isAlgebraic_adjoin_simple alg.isIntegral
  apply IntermediateField.mem_bot.mp
  rw [← IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic
    (IntermediateField.adjoin F {x})]
  exact IntermediateField.mem_adjoin_simple_self F x

end DegreeInvariants.Sheets

module

public import DegreeInvariants.ProjectionBijection

/-!
# Keeping nilpotents in the projection argument

Work in a commutative algebra, including the coordinate ring before
taking its radical. The reciprocal equations supply all required
inverses except three univariate denominators. For those, the modular
exclusion tests give genuine Bézout inverses in the projected subalgebra.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Eliminant
open Polynomial

variable {A : Type*} [CommRing A] {s : Input} {X : Raw A} {z r t a b : A}
  {d : Plan} {m : ℕ}

theorem Input.raw.normalizes (hs : s.Valid A) (h : s.raw X) :
    ∃ a b : A, s.fits X.project X.other X.size a b := by
  obtain ⟨i,j,hij⟩ := (hs.gale _).mp h.2
  refine ⟨-i*X.u^s.j,-j*X.u^s.j,fun k ↦ ?_⟩
  have e := hij k
  have aux : (s.c k*i + s.e k*j) * s.form X.project X.other k ^ (s.j+1) * X.u^s.j =
      (s.h k * X.size - s.l k * s.form X.project X.other k) := by
    rw [← e,score,pow_succ]
    calc
      _ = (s.h k * (X.x k * s.form X.project X.other k) -
          s.l k * s.form X.project X.other k) *
          (X.x k * s.form X.project X.other k * X.u)^s.j := by rw [mul_pow,mul_pow]; ring
      _ = _ := by rw [h.link hs k,h.base hs,one_pow,mul_one]
  simp only [row,Row.holds]
  linear_combination -aux

theorem Plan.cleared_holds (hr : r * val z d.den = val z d.num)
    (h : s.fits z r t a b) {v : A} (hv : v * val z d.den = 1)
    (i : I) : (d.data s z i).holds
      (val z d.den * t) (a * v^s.j) (b * v^s.j) := by
  rw [homogeneous hr]
  specialize h i
  simp only [Input.row,Row.holds,mul_pow] at h ⊢
  have aux : val z d.den ^ (s.j + 1) * v ^ s.j = val z d.den := by
    rw [pow_succ',mul_assoc,← mul_pow,mul_comm (val z d.den) v,hv,one_pow,mul_one]
  linear_combination val z d.den * h +
    ((s.c i : A)*a + s.e i*b) * s.form z r i^(s.j+1) * aux

section
variable (F : Type*) [Field F] [CharZero F] [Algebra F A]

omit [CharZero F] in
theorem val_aeval (z : A) (p : U) : aeval z (poly F p) = val z p := by
  induction p with
  | nil => simp
  | cons x p ih =>
    rw [poly_cons,map_add,map_mul,aeval_X,aeval_C,map_intCast,ih,val_cons]

include F in
theorem unit_cast {u : ℤ} (hu : u ≠ 0) : IsUnit (u:A) := by
  have h : IsUnit (u:F) := isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr hu)
  simpa using h.map (algebraMap F A)

include F in
theorem Forward.ring {w : Forward} (hw : w.test s d) (h : s.fits z r t a b) :
    val z d.p = 0 ∧ r * val z d.den = val z d.num := by
  obtain ⟨he,hr⟩ := identity hw h
  simp only [test,Bool.and_eq_true,bne_iff_ne] at hw
  exact ⟨(unit_cast F hw.1.1).mul_right_eq_zero.mp he,hr⟩

omit [CharZero F] in
theorem val_in (z : A) (p : U) : val z p ∈ (aeval (R := F) z).range :=
  ⟨_,val_aeval F z p⟩

theorem Exclusion.inverse [Fact (Nat.Prime m)] {w : Exclusion} {p q : U}
    (h : w.test m p q) (hz : val z p = 0) :
    ∃ v ∈ (aeval (R := F) z).range, v * val z q = 1 := by
  obtain ⟨x,y,e⟩ := coprime (K := F) h
  refine ⟨aeval z y,⟨y,rfl⟩,?_⟩
  have hh := congrArg (aeval z) e
  simpa only [map_add,map_mul,map_one,val_aeval,hz,mul_zero,zero_add] using hh

end

theorem cancel_in {F : Type*} [Field F] [Algebra F A] {S : Subalgebra F A}
    {v q x y : A} (hv : v ∈ S) (he : v*q = 1) (hm : y ∈ S) (h : q*x = y) : x ∈ S := by
  have e : x = v * y := by rw [← h,← mul_assoc,he,one_mul]
  rw [e]
  exact S.mul_mem hv hm

theorem divide_int {F : Type*} [Field F] [CharZero F] [Algebra F A] {S : Subalgebra F A}
    {k : ℤ} {x y : A} (hk : k ≠ 0) (hy : y ∈ S) (h : (k:A)*x = y) : x ∈ S := by
  apply cancel_in (S.algebraMap_mem (k:F)⁻¹) _ hy h
  rw [← map_intCast (algebraMap F A),← map_mul,inv_mul_cancel₀
    (Int.cast_ne_zero.mpr hk),map_one]

end DegreeInvariants.Eliminant

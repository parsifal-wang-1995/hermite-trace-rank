module

public import DegreeInvariants.ChartMinors
public import Mathlib.Data.Fin.VecNotation

/-!
# Two polynomial identities that force a projection

Four signed maximal minors exclude spurious projected coordinates.
The first identity forces p(z) = 0 and the second forces r Q(z) = R(z).
The coefficients of the identities can come from any source.
-/

@[expose] public section
namespace DegreeInvariants.Eliminant

abbrev I := Fin 5

structure Input where
  x : I → ℤ
  y : I → ℤ
  h : I → ℤ
  l : I → ℤ
  c : I → ℤ
  e : I → ℤ
  j : ℕ

structure Plan where
  p : U
  den : U
  num : U

structure Four (R : Type*) where
  a : R
  b : R
  c : R
  d : R

def Four.dot (f g : Four B) : B :=
  bAdd (bAdd (bMul f.a g.a) (bMul f.b g.b)) (bAdd (bMul f.c g.c) (bMul f.d g.d))

def Input.symbolic (s : Input) (i : I) : Row B :=
  let f := [[1,s.x i],[s.y i]]
  let u := bPow f (s.j+1)
  ⟨[[s.h i]],bMul [[s.c i]] u,bMul [[s.e i]] u,bMul [[s.l i]] f⟩

/-- Cofactors in the order 1234, 1235, 1245, 1345, with one fixed sign. -/
def Input.equations (s : Input) : Four B :=
  let a := s.symbolic
  ⟨plane.residual (a 0) (a 1) (a 2) (a 3),
   plane.residual (a 0) (a 1) (a 2) (a 4),
   plane.residual (a 0) (a 1) (a 3) (a 4),
   plane.residual (a 0) (a 2) (a 3) (a 4)⟩

structure Forward where
  projection : Four B
  chart : Four B
  weight : ℤ

def Forward.test (w : Forward) (s : Input) (d : Plan) :=
  w.weight != 0 &&
  bZero (bSub (w.projection.dot s.equations) [scale w.weight d.p]) &&
  bZero (bSub (w.chart.dot s.equations) [scale (-1) d.num,d.den])

noncomputable section
variable {K : Type*} [CommRing K]

def Input.form (s : Input) (z r : K) (i : I) := 1 + z * s.x i + r * s.y i
def Input.row (s : Input) (f : K) (i : I) : Row K :=
  ⟨s.h i,s.c i * f^(s.j+1),s.e i * f^(s.j+1),s.l i * f⟩

def Input.fits (s : Input) (z r t a b : K) :=
  ∀ i, (s.row (s.form z r i) i).holds t a b

theorem Input.chart_row (s : Input) (z r : K) (i : I) :
    (s.symbolic i).send (bv z r) = s.row (s.form z r i) i := by
  simp [symbolic,Row.send,row,bv_mul,bv_pow,bv,val_cons,form]

theorem Input.constraint {s : Input} {z r t a b : K} (h : s.fits z r t a b) (f : Four B) :
    bv z r (f.dot s.equations) = 0 := by
  have van (i j k l : I) := residual_zero (h i) (h j) (h k) (h l)
  simp only [Four.dot,equations,bv_add,bv_mul,bv_residual,chart_row,van,mul_zero,add_zero]

variable {s : Input} {d : Plan} {z r t a b : K}

theorem Forward.identity {w : Forward} (hw : w.test s d) (h : s.fits z r t a b) :
    (w.weight:K) * val z d.p = 0 ∧ r * val z d.den = val z d.num := by
  simp only [test,Bool.and_eq_true,bne_iff_ne] at hw
  have hp := bv_zero z r hw.1.2
  have hr := bv_zero z r hw.2
  rw [bv_sub,Input.constraint h,bv,bv,val_scale,mul_zero,add_zero,
    zero_sub,neg_eq_zero] at hp
  rw [bv_sub,Input.constraint h,bv,bv,bv,val_scale,Int.cast_neg,Int.cast_one,
    mul_zero,add_zero,zero_sub,neg_eq_zero,neg_one_mul,neg_add_eq_zero] at hr
  exact ⟨hp,hr.symm⟩

theorem Forward.force {K : Type*} [Field K] [CharZero K] {z r t a b : K}
    {w : Forward} (hw : w.test s d) (h : s.fits z r t a b) :
    val z d.p = 0 ∧ r * val z d.den = val z d.num := by
  obtain ⟨hp,hr⟩ := identity hw h
  simp only [test,Bool.and_eq_true,bne_iff_ne] at hw
  have hn : (w.weight:K) ≠ 0 := Int.cast_ne_zero.mpr hw.1.1
  exact ⟨(mul_eq_zero.mp hp).resolve_left hn,hr⟩

end
end DegreeInvariants.Eliminant

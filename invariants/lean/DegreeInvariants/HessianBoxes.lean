module

public import DegreeInvariants.CovarianceBoxes

/-!
# Three principal minors at a covariance critical point

For the rows (1,aᵢ,bᵢ) and inverse coordinates xᵢ the matrix here is
the sum of the outer products of the rows with weights
(2 hᵢ xᵢ - 1) xᵢ². It is the Hessian of the negative log likelihood.
-/

@[expose] public section
namespace DegreeInvariants.Eliminant

structure Hessian (R : Type) where
  a : R
  b : R
  c : R
  d : R
  e : R
  f : R

namespace Hessian
variable {R : Type} [Mul R] [Sub R]

def second (h : Hessian R) := h.a*h.d-h.b*h.b
def third [Add R] (h : Hessian R) :=
  h.a*(h.d*h.f-h.e*h.e) - h.b*(h.b*h.f-h.c*h.e) + h.c*(h.b*h.e-h.c*h.d)

end Hessian

def slope (s : Input) (i : I) (j : Fin 3) : ℤ := ![1,s.x i,s.y i] j

def assemble {R : Type} (q : Fin 3 → Fin 3 → R) : Hessian R :=
  ⟨q 0 0,q 0 1,q 0 2,q 1 1,q 1 2,q 2 2⟩

noncomputable def Input.hessian (s : Input) (X : Raw ℝ) : Hessian ℝ :=
  assemble fun j k ↦ ∑ i,
    (2 * (s.h i:ℝ) * X.x i - 1) * X.x i * X.x i * (slope s i j:ℝ) * slope s i k

def Box.hessian (s : Input) (Y : I → Box) : Hessian Box :=
  assemble fun j k ↦ Box.total fun i ↦
    (Box.lift (2 * s.h i) * Y i - Box.lift 1) * Y i * Y i *
      Box.lift (slope s i j) * Box.lift (slope s i k)

def Hessian.bounds (c : Hessian Box) (h : Hessian ℝ) :=
  c.a.holds h.a ∧ c.b.holds h.b ∧ c.c.holds h.c ∧
  c.d.holds h.d ∧ c.e.holds h.e ∧ c.f.holds h.f

theorem Box.hessian_ok {X : Raw ℝ} {Y : I → Box} (s : Input)
    (hy : ∀ i, (Y i).holds (X.x i)) : (Box.hessian s Y).bounds (s.hessian X) := by
  have ok (j k : Fin 3) :
      (Box.total (fun i ↦
        (Box.lift (2 * s.h i) * Y i - Box.lift 1) * Y i * Y i *
          Box.lift (slope s i j) * Box.lift (slope s i k))).holds
        (∑ i, (2 * (s.h i:ℝ) * X.x i - 1) * X.x i * X.x i * (slope s i j:ℝ) *
          slope s i k) := by
    apply total_ok
    intro i
    have h₁ := Box.lift_ok 1
    have h₂ := Box.lift_ok (2 * s.h i)
    rw [Int.cast_one] at h₁
    rw [Int.cast_mul,Int.cast_ofNat] at h₂
    exact (((((h₂.mul (hy i)).sub h₁).mul (hy i)).mul (hy i)).mul
      (Box.lift_ok _)).mul (Box.lift_ok _)
  exact ⟨ok 0 0,ok 0 1,ok 0 2,ok 1 1,ok 1 2,ok 2 2⟩

theorem Hessian.det_bounds {c : Hessian Box} {h : Hessian ℝ} (hc : c.bounds h) :
    c.a.holds h.a ∧ c.second.holds h.second ∧ c.third.holds h.third := by
  obtain ⟨a,b,c,d,e,f⟩ := hc
  exact ⟨a,(a.mul d).sub (b.mul b),((a.mul ((d.mul f).sub (e.mul e))).sub
    (b.mul ((b.mul f).sub (c.mul e)))).plus (c.mul ((b.mul e).sub (c.mul d)))⟩

def variation (a b c : Bool) : ℕ :=
  (!a).toNat + (a != b).toNat + (b != c).toNat

noncomputable def Hessian.index (h : Hessian ℝ) :=
  @variation (decide (0 < h.a)) (decide (0 < h.second)) (decide (0 < h.third))

def Hessian.regular (h : Hessian ℝ) := h.a ≠ 0 ∧ h.second ≠ 0 ∧ h.third ≠ 0

def Hessian.check (h : Hessian Box) (i : ℕ) : Bool :=
  h.a.apart && h.second.apart && h.third.apart &&
    decide (variation h.a.positive h.second.positive h.third.positive = i)

theorem Box.holds.sign {b : Box} {x : ℝ} (h : b.holds x) (he : b.apart) :
    decide (0 < x) = b.positive := by
  by_cases hx : b.positive
  · rw [hx,decide_eq_true (h.pos hx)]
  rw [Bool.eq_false_iff.mpr hx,decide_eq_false (not_lt.mpr (h.neg he hx).le)]

theorem Hessian.checked {c : Hessian Box} {h : Hessian ℝ} (hc : c.bounds h)
    {i : ℕ} (ok : c.check i) : h.regular ∧ h.index = i := by
  obtain ⟨ha,hb,hd⟩ := det_bounds hc
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨a,b⟩,d⟩,hi⟩ := ok
  refine ⟨⟨ha.ne a,hb.ne b,hd.ne d⟩,?_⟩
  rw [index,ha.sign a,hb.sign b,hd.sign d,hi]

end DegreeInvariants.Eliminant

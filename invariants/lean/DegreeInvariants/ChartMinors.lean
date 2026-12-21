module

public import DegreeInvariants.PlaneLists

/-!
# The four-row consistency equations and the three-row inverse

A row is [H,C,E,L]. The last entry is the right hand side.
Use the same determinant expressions over a field and in both lists.
-/

@[expose] public section
namespace DegreeInvariants.Eliminant

structure Row (R : Type*) where
  h : R
  c : R
  e : R
  l : R

def Row.send {R S : Type*} (f : R → S) (p : Row R) : Row S :=
  ⟨f p.h,f p.c,f p.e,f p.l⟩

structure Ops (R : Type*) where
  plus : R → R → R
  minus : R → R → R
  times : R → R → R

def uni : Ops U := ⟨add,sub,mul⟩
def plane : Ops B := ⟨bAdd,bSub,bMul⟩
def ops {R : Type*} [CommRing R] : Ops R := ⟨(·+·),(·-·),(·*·)⟩

section
variable {R : Type*} (o : Ops R)

def Ops.det (x y z u v w i j k : R) :=
  o.plus (o.minus (o.times x (o.minus (o.times v k) (o.times w j)))
    (o.times y (o.minus (o.times u k) (o.times w i))))
    (o.times z (o.minus (o.times u j) (o.times v i)))

def Ops.pivot (a b c : Row R) :=
  o.det a.h a.c a.e b.h b.c b.e c.h c.c c.e
def Ops.first (a b c : Row R) :=
  o.det a.l a.c a.e b.l b.c b.e c.l c.c c.e
def Ops.second (a b c : Row R) :=
  o.det a.h a.l a.e b.h b.l b.e c.h c.l c.e
def Ops.third (a b c : Row R) :=
  o.det a.h a.c a.l b.h b.c b.l c.h c.c c.l

/-- The negative determinant of the four rows in this order. -/
def Ops.residual (a b c d : Row R) :=
  o.minus
    (o.plus (o.plus (o.times d.h (o.first a b c)) (o.times d.c (o.second a b c)))
            (o.times d.e (o.third a b c)))
    (o.times d.l (o.pivot a b c))
end

noncomputable section
variable {K : Type*} [CommRing K] {a b c d : Row K} {t i j : K}

def Row.holds (a : Row K) (t i j : K) : Prop := a.h*t + a.c*i + a.e*j = a.l

theorem linear_cramer (ha : a.holds t i j) (hb : b.holds t i j)
    (hc : c.holds t i j) : ops.first a b c = ops.pivot a b c*t ∧
      ops.second a b c = ops.pivot a b c*i ∧ ops.third a b c = ops.pivot a b c*j := by
  unfold Row.holds at *
  simp only [Ops.pivot,Ops.first,Ops.second,Ops.third,Ops.det,ops,← ha,← hb,← hc]
  exact ⟨by ring,by ring,by ring⟩

theorem residual_zero (ha : a.holds t i j) (hb : b.holds t i j)
    (hc : c.holds t i j) (hd : d.holds t i j) : ops.residual a b c d = 0 := by
  obtain ⟨h₁,h₂,h₃⟩ := linear_cramer ha hb hc
  unfold Row.holds at hd
  rw [Ops.residual,h₁,h₂,h₃,← hd]
  change d.h * _ + d.c * _ + d.e * _ - _ * _ = (0:K)
  ring

theorem inverse_row {K : Type*} [Field K] {a b c d : Row K}
    (hn : ops.pivot a b c ≠ 0) (hd : ops.residual a b c d = 0) :
    d.holds (ops.first a b c / ops.pivot a b c) (ops.second a b c / ops.pivot a b c)
      (ops.third a b c / ops.pivot a b c) := by
  change d.h * ops.first a b c + d.c * ops.second a b c + d.e * ops.third a b c -
    d.l * ops.pivot a b c = 0 at hd
  unfold Row.holds
  rw [← mul_div_assoc,← mul_div_assoc,← mul_div_assoc,← add_div,← add_div,div_eq_iff hn]
  exact sub_eq_zero.mp hd

theorem pivot_residuals (a b c : Row K) :
    ops.residual a b c a = 0 ∧ ops.residual a b c b = 0 ∧ ops.residual a b c c = 0 := by
  simp only [Ops.residual,Ops.pivot,Ops.first,Ops.second,Ops.third,Ops.det,ops]
  exact ⟨by ring,by ring,by ring⟩

theorem val_pivot (z : K) (a b c : Row U) :
    val z (uni.pivot a b c) = ops.pivot (a.send (val z)) (b.send (val z)) (c.send (val z)) := by
  simp only [Ops.pivot,Ops.det,uni,ops,Row.send,val_sub,val_add,val_mul]

theorem val_first (z : K) (a b c : Row U) :
    val z (uni.first a b c) = ops.first (a.send (val z)) (b.send (val z)) (c.send (val z)) := by
  simp only [Ops.first,Ops.det,uni,ops,Row.send,val_sub,val_add,val_mul]

theorem val_residual (z : K) (a b c d : Row U) :
    val z (uni.residual a b c d) = ops.residual
      (a.send (val z)) (b.send (val z)) (c.send (val z)) (d.send (val z)) := by
  simp only [Ops.residual,Ops.first,Ops.second,Ops.third,Ops.pivot,Ops.det,uni,ops,
    Row.send,val_sub,val_add,val_mul]

theorem bv_residual (z r : K) (a b c d : Row B) :
    bv z r (plane.residual a b c d) = ops.residual
      (a.send (bv z r)) (b.send (bv z r)) (c.send (bv z r)) (d.send (bv z r)) := by
  simp only [Ops.residual,Ops.first,Ops.second,Ops.third,Ops.pivot,Ops.det,plane,ops,
    Row.send,bv_sub,bv_add,bv_mul]

end
end DegreeInvariants.Eliminant

module

public import DegreeInvariants.TenRoots
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

/-!
# Rational lift from the decic to the three-variable section

All polynomial identities are checked by the ring tactic, including
a Bezout identity for the denominator. The two polynomials after
clearing denominators are multiples of the decic.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.LocalSparse

def numer (u : ℝ) := -21*u^6 + 1974*u^5 - 50380*u^4 + 354470*u^3 +
  304400*u^2 - 481400*u + 39600

def denom (u : ℝ) := -56*u^5 + 5110*u^4 - 128110*u^3 + 947100*u^2 -
  699800*u + 25200

def prodXZ (u y : ℝ) := 5-6*y-u^2/4+u*y-y^2/2

def fifth (u y : ℝ) := u^3/20-u*y^2/2+(y+13)*prodXZ u y+27*u

def sixth (u y : ℝ) := u*(-u^3/30+u^2*y/4-u*y^2/2+y^3/6+2-3*y)+(prodXZ u y)^2/2

set_option maxHeartbeats 2400000 in
theorem safe_denominator {u : ℝ} (h : decic u = 0) : denom u ≠ 0 := by
  let a : ℝ :=
    -69429404641667219244527416059097910392579*u^9
    +29105614351626581030995281542226467049135222*u^8
    -4255293986977060002726174486416661318703301430*u^7
    +281153043197990602595010810526802003943873604660*u^6
    -9063653007968275552363654491922899829078663860630*u^5
    +142504370431182901314532614866122475395663354470900*u^4
    -965856832183783271778631277168149884845215067322100*u^3
    +1790395888838884757089843997845301025735937086675000*u^2
    -940421813922756754039983301803137787056624710344000*u
    +33218656447412046829111906026216295713326113792000
  let b : ℝ :=
    -3888046659933364277693535299309482981984424*u^4
    +351719064237995031443986036716689624424193042*u^3
    -8617311471119356680518286626981330160817875670*u^2
    +58962376972930897949985533889283195890261332940*u
    -2087515413256693081038368503691202649626138980
  have e : a*denom u + b*decic u = 2938983337409024910687977785646073185212931150400000 := by
    unfold a b denom decic
    ring
  intro he
  rw [h,he] at e
  norm_num at e

def clearF (u n d : ℝ) := u^3*d^3/20-u*n^2*d/2+
  (n+13*d)*((5-u^2/4)*d^2+(u-6)*n*d-n^2/2)+27*u*d^3

def clearG (u n d : ℝ) := u*(-u^3*d^4/30+u^2*n*d^3/4-u*n^2*d^2/2+n^3*d/6+
  2*d^4-3*n*d^3)+((5-u^2/4)*d^2+(u-6)*n*d-n^2/2)^2/2

set_option maxHeartbeats 4800000 in
theorem identityF (u : ℝ) : clearF u (numer u) (denom u) = decic u *
    (-343*u^8/10+2744*u^7-6419*u^6-3350914*u^5+79164330*u^4-530009900*u^3+
      284534700*u^2+70660800*u-3304800) := by
  unfold clearF numer denom decic
  ring

set_option maxHeartbeats 8000000 in
theorem identityG (u : ℝ) : clearG u (numer u) (denom u) = decic u *
    (458591*u^14/120-4751579*u^13/6+200169655*u^12/3-8941406663*u^11/3+
     309630566007*u^10/4-3602204089330*u^9/3+32799994452085*u^8/3-
     164358347488300*u^7/3+397163188163675*u^6/3-128892260583800*u^5+
     118481210146000*u^4/3+6306740454000*u^3-2880076770000*u^2-
     293365800000*u+16183800000) := by
  unfold clearG numer denom decic
  ring

theorem rational_y {u : ℝ} (h : decic u = 0) :
    fifth u (numer u / denom u) = 0 ∧ sixth u (numer u / denom u) = 0 := by
  have hf (n d : ℝ) (hd : d ≠ 0) : fifth u (n/d) * d^3 = clearF u n d := by
    unfold fifth prodXZ clearF
    field_simp
    ring
  have hg (n d : ℝ) (hd : d ≠ 0) : sixth u (n/d) * d^4 = clearG u n d := by
    unfold sixth prodXZ clearG
    field_simp
    ring
  have hd := safe_denominator h
  constructor
  · apply mul_right_cancel₀ (pow_ne_zero 3 hd)
    rw [hf _ _ hd,identityF,h,zero_mul,zero_mul]
  apply mul_right_cancel₀ (pow_ne_zero 4 hd)
  rw [hg _ _ hd,identityG,h,zero_mul,zero_mul]

end DegreeInvariants.LocalSparse

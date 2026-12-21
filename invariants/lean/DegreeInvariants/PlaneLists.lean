module

public import DegreeInvariants.IntegerLists

/-!
# Arithmetic in two variables for certificates of elimination

The outer list is in the second coordinate. Each coefficient is
an integer list in the first coordinate. No normalization is assumed.
-/

@[expose] public section
namespace DegreeInvariants.Eliminant

def bSm (a : U) : B → B → B
  | [], q => q
  | x::p, [] => mul x a :: bSm a p []
  | x::p, y::q => add (mul x a) y :: bSm a p q

def bAdd (p q : B) := bSm [1] p q
def bSub (p q : B) := bSm [-1] q p
def bMul (p q : B) := p.foldr (fun c acc ↦ bSm c q ([]::acc)) []
def bPow (p : B) : ℕ → B
  | 0 => [[1]]
  | n+1 => bMul p (bPow p n)

def bZero (p : B) := p.all isZero

noncomputable section
variable {K : Type*} [CommRing K] (z r : K)

def bv : B → K
  | [] => 0
  | x::p => val z x + r * bv p

theorem bv_sm (a : U) (p q : B) :
    bv z r (bSm a p q) = val z a * bv z r p + bv z r q := by
  induction p generalizing q with
  | nil => simp [bv,bSm]
  | cons x p ih =>
    cases q <;> simp only [bSm,bv,val_mul,val_add,ih] <;> ring

theorem bv_add (p q : B) : bv z r (bAdd p q) = bv z r p + bv z r q := by
  simp [bAdd,bv_sm]

theorem bv_sub (p q : B) : bv z r (bSub p q) = bv z r p - bv z r q := by
  simp only [bSub,bv_sm,val_one,Int.cast_neg,Int.cast_one]
  ring

theorem bv_mul (p q : B) : bv z r (bMul p q) = bv z r p * bv z r q := by
  induction p with
  | nil => simp [bMul,bv]
  | cons x p ih =>
    rw [show bMul (x::p) q = bSm x q ([]::bMul p q) from rfl,
      bv_sm,bv,ih,bv,val_nil]
    ring

theorem bv_pow (p : B) (n : ℕ) : bv z r (bPow p n) = bv z r p ^ n := by
  induction n with
  | zero => simp [bPow,bv]
  | succ n ih => rw [bPow,bv_mul,ih,pow_succ']

theorem bv_zero {p : B} (h : bZero p) : bv z r p = 0 := by
  induction p with
  | nil => simp [bv]
  | cons x p ih =>
    simp only [bZero,List.all_cons,Bool.and_eq_true] at h
    simp [bv,val_zero z h.1,ih h.2]

end
end DegreeInvariants.Eliminant

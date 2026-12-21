module

public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith

/-!
# Two reflection centers separate two summands

The profiles here are finite histograms on the integers. Subtract
two decompositions. Their signed differences are reflected in both
centers. Distinct centers would make the finite support periodic.
-/

@[expose] public section
namespace DegreeInvariants.PairProfiles

def Mirror (f : ℤ → ℤ) (D : ℤ) : Prop :=
    (∀ x, f (D-x) = f x) ∧ ∀ x, x < 0 → f x = 0

variable {f g p q : ℤ → ℤ} {A B : ℤ}

theorem periodic_zero {u : ℤ → ℤ} {t : ℤ} (ht : 0 < t)
    (low : ∀ x, x < 0 → u x = 0) (h : ∀ x, u (x+t) = u x) :
    ∀ x, u x = 0 := by
  have hh (i : ℕ) (x : ℤ) : u (x-i*t) = u x := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [← h (x-↑(i+1)*t),show x-↑(i+1)*t+t=x-↑i*t by
        push_cast
        rw [add_mul,one_mul]
        omega]
      exact ih
  intro x
  rw [← hh (x.toNat+1) x]
  apply low
  push_cast
  have hn : x ≤ (x.toNat : ℤ) := by omega
  have := mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ t by omega)
      (show (0:ℤ) ≤ x.toNat+1 by omega)
  linarith

theorem two_centers (fA : Mirror f A) (pA : Mirror p A)
    (gB : Mirror g B) (qB : Mirror q B) (ne : A ≠ B)
    (h : ∀ x, f x+g x=p x+q x) : f=p ∧ g=q := by
  let u := fun x ↦ f x-p x
  have hf (x : ℤ) : u (A-x) = u x := by
    simp only [u,fA.1,pA.1]
  have hg (x : ℤ) : u (B-x) = u x := by
    have ht := h (B-x)
    rw [gB.1,qB.1] at ht
    unfold u
    linarith [h x]
  have hz (x : ℤ) (hx : x < 0) : u x = 0 := by simp [u,fA.2 x hx,pA.2 x hx]
  have zero : ∀ x, u x = 0 := by
    rcases lt_or_gt_of_ne ne with e|e
    · apply periodic_zero (sub_pos.mpr e) hz
      intro x
      rw [show x+(B-A)=B-(A-x) by omega,hg,hf]
    apply periodic_zero (sub_pos.mpr e) hz
    intro x
    rw [show x+(A-B)=A-(B-x) by omega,hf,hg]
  have he : f=p := funext fun x ↦ sub_eq_zero.mp (zero x)
  exact ⟨he,funext fun x ↦ by linarith [h x,congrFun he x]⟩

/-- The last even radix contributes the only odd term to the
normalized top degree. All preceding generators are even at that
point since their indices leave an even quotient. -/
theorem top_step {d q b : ℕ} (hq : q % 2 = 0 → b%2=1)
    (hd : q%2=0 → d%2=0) (hp : 0 < q) :
    (d+(q-1)*b)%2 = if q%2=0 then 1 else d%2 := by
  by_cases he : q%2=0
  · rw [ite_eq_left he,Nat.add_mod,Nat.mul_mod,hd he,hq he]
    omega
  rw [ite_eq_right he,Nat.add_mod,Nat.mul_mod,show (q-1)%2=0 by omega]
  simp

end DegreeInvariants.PairProfiles

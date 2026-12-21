module

public import DegreeInvariants.FiberTable
public import Mathlib.Tactic.Linarith

/-!
# Two exceptional rows

Below the proposed cutoff only the rows k = 1,2 can contain
multipliers m > 1. The only possible m = 3 occurs for k = 1,
v = 2. The midpoint arithmetic then has five variables per table.
-/

@[expose] public section
namespace DegreeInvariants.FiberPowers
open Finset

variable {u v k : ℕ} {S M : Finset ℕ} {x y : Counts}

structure Frame (v : ℕ) (S M : Finset ℕ) : Prop where
  classes : ∀ k ∈ S, Free v k
  basic : ({1,2} : Finset ℕ) ⊆ S
  positive : ∀ m ∈ M, 0 < m
  first : ({1,2,3} : Finset ℕ) ⊆ M

theorem Frame.one (F : Frame v S M) : 1 ∈ S := F.basic (by simp)
theorem Frame.two (F : Frame v S M) : 2 ∈ S := F.basic (by simp)
theorem Frame.initial (F : Frame v S M) : 1 ∈ M := F.first (by simp)
theorem Frame.second (F : Frame v S M) : 2 ∈ M := F.first (by simp)
theorem Frame.third (F : Frame v S M) : 3 ∈ M := F.first (by simp)

theorem ordinary {m : ℕ} (hv : u < v) (hn : size v S M x < threshold u v)
    (hk : k ∈ S) (hb : 3 ≤ k) (hm : m ∈ M) (h : 2 ≤ m) : x k m = 0 := by
  by_contra! he
  have ht := (size_bound hk hm (Nat.pos_of_ne_zero he)).trans_lt (hn.trans_le (threshold_le hv))
  exact ht.not_ge (Nat.mul_le_mul hb (Nat.pow_le_pow_left h v))

theorem ordinary_row (F : Frame v S M) (hv : u < v)
    (hn : size v S M x < threshold u v) (hk : k ∈ S) (hb : 3 ≤ k) (i : ℕ) :
    row i M x k = x k 1 := by
  rw [row,sum_eq_single_of_mem 1 F.initial,one_pow,one_mul]
  intro m hm h
  have := F.positive m hm
  rw [ordinary hv hn hk hb hm (by omega),mul_zero]

theorem small_row (F : Frame v S M) (hu : 0 < u) (hv : u < v)
    (hn : size v S M x < threshold u v) (hk : k ∈ S) (i : ℕ) :
    row i M x k = x k 1 + 2^i*x k 2 + 3^i*x k 3 := by
  have ht : ∑ m ∈ ({1,2,3} : Finset ℕ), m^i*x k m = row i M x k := by
    refine sum_subset F.first fun m hm hn' ↦ ?_
    have hp := F.positive m hm
    simp only [mem_insert,mem_singleton,not_or] at hn'
    rw [large_vanish hu hv hn hk (F.classes _ hk).1 hm (by omega) (by omega),mul_zero]
  rw [← ht]
  simp [add_assoc]

private theorem forced_order {A B a b c d g h i : ℕ}
    (e₂ : c+A*d=h+A*i) (e₃ : b+2*d=g+2*i)
    (hn : a+B*b+2*(c+B*d)<2*(B+A)) : i ≤ d := by
  by_contra! he
  have hb : 2 ≤ b := by omega
  have hd := Nat.mul_le_mul_left A (show d+1 ≤ i from he)
  have hc : A ≤ c := by rw [Nat.mul_succ] at hd; omega
  have := Nat.mul_le_mul_left B hb
  omega

theorem two_rows {A B a b c d e f g h : ℕ} (hab : A < B)
    (e₁ : a+A*b=e+A*f) (e₂ : c+A*d=g+A*h)
    (e₃ : a+B*b+2*(c+B*d)=e+B*f+2*(g+B*h))
    (hn : a+B*b+2*(c+B*d)<2*(B+A)) :
    a=e ∧ b=f ∧ c=g ∧ d=h := by
  have eq : b+2*d=f+2*h := by
    obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_lt hab
    apply Nat.mul_left_cancel (n := z+1) (by omega)
    rw [hz] at e₃
    nlinarith only [e₁,e₂,e₃]
  have hd : d=h := Nat.le_antisymm
    (forced_order e₂.symm eq.symm (e₃ ▸ hn))
    (forced_order e₂ eq hn)
  have hb : b=f := by omega
  rw [hb] at e₁
  rw [hd] at e₂
  exact ⟨Nat.add_right_cancel e₁,hb,Nat.add_right_cancel e₂,hd⟩

theorem midpoint_rows {a b c d e f g h i j : ℕ}
    (e₁ : a+2*b+3*c=f+2*g+3*h) (e₂ : d+2*e=i+2*j)
    (e₃ : a+4*b+9*c+2*(d+4*e)=f+4*g+9*h+2*(i+4*j))
    (hn : a+4*b+9*c+2*(d+4*e)<12) :
    a=f ∧ b=g ∧ c=h ∧ d=i ∧ e=j := by
  have hc : c=0 ∨ c=1 := by omega
  have hh : h=0 ∨ h=1 := by omega
  have he : e=0 ∨ e=1 := by omega
  have hj : j=0 ∨ j=1 := by omega
  rcases hc with h₁|h₁ <;> rcases hh with h₂|h₂ <;>
    rcases he with h₃|h₃ <;> rcases hj with h₄|h₄ <;> omega

end DegreeInvariants.FiberPowers

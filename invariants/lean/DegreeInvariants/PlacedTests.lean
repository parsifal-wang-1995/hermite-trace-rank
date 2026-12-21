module

public import DegreeInvariants.RatioTrace
public import Mathlib.Tactic.Linarith

/-!
# Descending by index and exponent saves one monomial

The limiting price is the sum of index times the 1/q power
of the represented fraction. The hypothesis on a Smith test says
that the first n-1 generators see one class. At the same index d,
an accepted quotient has order at most (d/e) times its exponent,
and ties at e force equality. The geometric justification is
on page 13 of Counting mixed cells by tensor rank.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Dictionaries
open Finset
open scoped Classical

variable {T M C : Type} [Fintype T] [DecidableEq C]

def count (f : T → M → C) (B : Finset M) (t : T) := (B.image (f t)).card

def fraction (f : T → M → C) (d : T → ℕ) (B : Finset M) (t : T) :=
  (count f B t : ℝ) / d t

def price (f : T → M → C) (d : T → ℕ) (q : ℕ) (x : T → ℤ) (B : Finset M) :=
  value q (fraction f d B) fun t ↦ x t * (d t:ℤ)

/-- A block has at most d classes. The test for block t meets one
class of t. The integers e and k encode its largest invariant factor
and the product of the other invariant factors, respectively. -/
structure SmithTests (f : T → M → C) (d e k : T → ℕ) (B : T → Finset M) (n D : ℕ) : Prop where
  positive : ∀ t, 0 < d t
  upper : ∀ t, d t ≤ D
  capacity : ∀ A t, count f A t ≤ d t
  factor : ∀ t, d t = k t * e t
  allowed : ∀ t, (B t).Nonempty ∧ (B t).card ≤ n
  single : ∀ t, count f (B t) t = 1
  quota : ∀ t j, d j = d t → count f (B t) j = 1 → d j ≤ k t * e j
  tie : ∀ t j, d j = d t → count f (B t) j = 1 → e j = e t → j = t

namespace SmithTests

variable {f : T → M → C} {d e k : T → ℕ} {B : T → Finset M} {n D q : ℕ}
    (st : SmithTests f d e k B n D)

def order (D : ℕ) (d e : T → ℕ) (t : T) := (D - d t)*(D+1)+(D - e t)

include st

omit [Fintype T] in
theorem nonempty (t j : T) : 0 < count f (B t) j :=
  card_pos.mpr ((st.allowed t).1.image _)

omit [Fintype T] in
theorem exponent (t : T) : e t ≤ d t := by
  have h := st.positive t
  rw [st.factor] at *
  exact Nat.le_mul_of_pos_left _ (Nat.pos_of_mul_pos_right h)

omit [Fintype T] in
theorem first (t j : T) (h : fraction f d (B t) j = 1 / (d t : ℝ)) (hne : j ≠ t) :
    order D d e j < order D d e t := by
  have hj := st.positive j
  have ht := st.positive t
  have hp := st.nonempty t j
  have he : count f (B t) j * d t = d j := by
    rw [fraction,div_eq_div_iff (by exact_mod_cast hj.ne') (by exact_mod_cast ht.ne'),
      one_mul] at h
    exact_mod_cast h
  have hle : d t ≤ d j := (Nat.le_mul_of_pos_left _ hp).trans_eq he
  have hu := st.upper j
  have hv := st.upper t
  have hw := (st.exponent j).trans hu
  unfold order
  rcases hle.eq_or_lt with eq|lt
  · have hc : count f (B t) j = 1 :=
      Nat.mul_right_cancel ht (he.trans (eq.symm.trans (one_mul _).symm))
    have h₁ := st.quota t j eq.symm hc
    rw [← eq,st.factor t] at h₁
    have h₂ : 0 < k t := Nat.pos_of_mul_pos_right ((st.factor t) ▸ ht)
    have h₃ := Nat.le_of_mul_le_mul_left h₁ h₂
    have h₄ : e j ≠ e t := fun heq ↦ hne (st.tie t j eq.symm hc heq)
    rw [eq]
    omega
  have h₁ := Nat.mul_le_mul_right (D+1) (show D-d j+1 ≤ D-d t by omega)
  rw [Nat.succ_mul] at h₁
  omega

theorem recovery (hq : 0 < q) (hb : D^2 < 2^q) {x y : T → ℤ}
    (h : ∀ A : Finset M, A.Nonempty → A.card ≤ n → price f d q x A = price f d q y A) :
    x = y := by
  have hw : (fun j ↦ x j * (d j:ℤ)) = (fun j ↦ y j * (d j:ℤ)) := by
    apply eliminate (order D d e) (fun t j ↦ fraction f d (B t) j = 1/(d t:ℝ)) _ st.first
    · intro t
      have hs : ∀ j, Small D (fraction f d (B t) j) := fun j ↦
        ⟨_,_,st.nonempty t j,(st.capacity (B t) j).trans (st.upper j),
          st.positive j,st.upper j,rfl⟩
      exact ratio_recovery hq hb hs (h _ (st.allowed t).1 (st.allowed t).2) _
    intro t
    rw [fraction,st.single,Nat.cast_one]
  funext t
  exact mul_right_cancel₀ (show (d t:ℤ) ≠ 0 by exact_mod_cast (st.positive t).ne') (congrFun hw t)

end SmithTests
end DegreeInvariants.Dictionaries

module

public import DegreeInvariants.SmoothContacts
public import Mathlib.Tactic.Linarith

/-!
# Eliminating the two-vertex ambiguity by prime-power counts

For a fixed prime, log means the additive valuation. The log of a
within-group weight is u_i + u_j + p and the log of a cross-group
weight is u_i + v_j + r. The two candidates differ by constants on
each of the three rectangles. Subtract u_i from the histogram of row
i. This leaves one omitted entry, the diagonal.
-/

@[expose] public section
namespace DegreeInvariants.Poincare.TwoGroups
open Finset

variable {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]

def mark (t x : ℤ) : ℤ := if x = t then 1 else 0

def row (u : U → ℤ) (v : V → ℤ) (p r : ℤ) (i : U) (t : ℤ) :=
    (∑ j ∈ univ.erase i, mark t (u j + p)) + ∑ j, mark t (v j + r)

def total (u : U → ℤ) (v : V → ℤ) (p r t : ℤ) :=
    (∑ j, mark t (u j + p)) + ∑ j, mark t (v j + r)

omit [DecidableEq V] in
theorem fill (u : U → ℤ) (v : V → ℤ) (p r t : ℤ) (i : U) :
    total u v p r t = row u v p r i t + mark t (u i+p) := by
  unfold total row
  rw [← sum_erase_add (s := univ) (fun j ↦ mark t (u j+p)) (mem_univ i)]
  omega

variable {u : U → ℤ} {v : V → ℤ} {p q r x y z : ℤ}

omit [DecidableEq V] in
theorem flat (hh : row u v p r = row u v (p+x) (r+z)) (hx : x ≠ 0)
    (i j : U) : u i = u j := by
  let t := u i+p
  have eq (a : U) : total u v p r t - total u v (p+x) (r+z) t =
      mark t (u a+p)-mark t (u a+(p+x)) := by
    rw [fill u v p r t a,fill u v (p+x) (r+z) t a,hh]
    omega
  have hf := (eq i).symm.trans (eq j)
  simp only [mark,t] at hf
  split_ifs at hf <;> omega

omit [DecidableEq V] in
theorem flat_row (u0 v0 : ℤ)
    (hu : ∀ i, u i = u0) (hv : ∀ i, v i = v0) (a b t : ℤ) (i : U) :
    row u v a b i t = ((Fintype.card U : ℤ)-1)*mark t (u0+a) +
        (Fintype.card V : ℤ)*mark t (v0+b) := by
  have h : 1 ≤ Fintype.card U := Fintype.card_pos_iff.mpr ⟨i⟩
  simp only [row,hu,hv,sum_const,card_erase_of_mem (mem_univ i),
    card_univ,Nat.cast_sub h,Nat.cast_one,nsmul_eq_mul]

omit [DecidableEq V] in
theorem size_le (hh : row u v p r = row u v (p+x) (r+z)) (hx : x ≠ 0)
    (hv : ∀ i j, v i = v j) (i : U) (j : V) :
    Fintype.card U ≤ Fintype.card V + 1 := by
  have ha := congrFun (congrFun hh i) (u i+p)
  rw [flat_row (u i) (v j) (fun k ↦ flat hh hx k i) (fun k ↦ hv k j),
    flat_row (u i) (v j) (fun k ↦ flat hh hx k i) (fun k ↦ hv k j)] at ha
  simp only [mark] at ha
  split_ifs at ha <;> simp only [mul_one,mul_zero] at ha <;> omega

omit [DecidableEq V] in
theorem size_eq (hh : row u v p r = row u v (p+x) (r+z)) (hx : x ≠ 0) (hz : z ≠ 0)
    (hv : ∀ i j, v i = v j) (i : U) (j : V) :
    Fintype.card U = Fintype.card V + 1 := by
  have ha := congrFun (congrFun hh i) (v j+r)
  rw [flat_row (u i) (v j) (fun k ↦ flat hh hx k i) (fun k ↦ hv k j),
    flat_row (u i) (v j) (fun k ↦ flat hh hx k i) (fun k ↦ hv k j)] at ha
  have hl := size_le hh hx hv i j
  have : 1 ≤ Fintype.card U := Fintype.card_pos_iff.mpr ⟨i⟩
  simp only [mark] at ha
  split_ifs at ha <;> simp only [mul_one,mul_zero] at ha <;> omega

theorem rigid [Nonempty U] [Nonempty V]
    (hu : 2 ≤ Fintype.card U) (hv : 2 ≤ Fintype.card V)
    (hh : row u v p r = row u v (p+x) (r+z))
    (hk : row v u q r = row v u (q+y) (r+z))
    (hs : ((Fintype.card U:ℤ)-1)*x + (Fintype.card V:ℤ)*z = 0)
    (ht : ((Fintype.card V:ℤ)-1)*y + (Fintype.card U:ℤ)*z = 0) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  have h1 : 0 < (Fintype.card U : ℤ) - 1 := by omega
  have h2 : 0 < (Fintype.card V : ℤ) - 1 := by omega
  have hz : z = 0 := by
    by_contra hn
    have hx : x ≠ 0 := by
      intro e
      rw [e,mul_zero,zero_add] at hs
      exact (mul_ne_zero (by omega) hn) hs
    have hy : y ≠ 0 := by
      intro e
      rw [e,mul_zero,zero_add] at ht
      exact (mul_ne_zero (by omega) hn) ht
    obtain ⟨i⟩ := ‹Nonempty U›
    obtain ⟨j⟩ := ‹Nonempty V›
    have h3 := size_eq hh hx hn (flat hk hy) i j
    have h4 := size_eq hk hy hn (flat hh hx) j i
    omega
  rw [hz,mul_zero,add_zero] at hs ht
  exact ⟨(mul_eq_zero.mp hs).resolve_left h1.ne',
    (mul_eq_zero.mp ht).resolve_left h2.ne',hz⟩

end DegreeInvariants.Poincare.TwoGroups

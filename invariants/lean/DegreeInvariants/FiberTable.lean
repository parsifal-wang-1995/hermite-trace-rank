module

public import DegreeInvariants.PowerClasses

/-!
# The information in one rational placement

A histogram is indexed by pairs (k,m). The corresponding fiber has
size k*m^v, with k positive and v-th-power-free. The measurement
uses the exponent u/v. The row statistic is a sum weighted by m^u.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.FiberPowers
open Finset

abbrev Counts := ℕ → ℕ → ℕ

def row (u : ℕ) (M : Finset ℕ) (x : Counts) (k : ℕ) := ∑ m ∈ M, m^u*x k m

def size (v : ℕ) (S M : Finset ℕ) (x : Counts) := ∑ k ∈ S, k*row v M x k

def reading (u v : ℕ) (S M : Finset ℕ) (x : Counts) :=
  ∑ k ∈ S, ∑ m ∈ M, (x k m:ℝ) * weight u v (k*m^v)

def threshold (u v : ℕ) := 2*(2^v+2^u)

variable {u v : ℕ} {S M : Finset ℕ} {x y : Counts}

theorem formula (hv : 0 < v) (u : ℕ) (S M : Finset ℕ) (x : Counts) :
    reading u v S M x = ∑ i : S, (row u M x i : ℚ) • weight u v i := by
  rw [reading,← sum_attach]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [Rat.smul_def,Rat.cast_natCast,row,Nat.cast_sum,sum_mul]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [weight_class hv,Nat.cast_mul,Nat.cast_pow]
  ring

theorem rows_iff (hv : 0 < v) (hc : u.Coprime v) (hf : ∀ i ∈ S, Free v i) :
    reading u v S M x = reading u v S M y ↔ ∀ k ∈ S, row u M x k = row u M y k := by
  rw [formula hv,formula hv]
  constructor
  · intro h k hk
    have e := (Fintype.linearIndependent_iff.mp (weight_independent hv hc S hf))
      (fun i ↦ (row u M x i : ℚ) - (row u M y i : ℚ)) (by
        simp only [sub_smul,sum_sub_distrib,h,sub_self]) ⟨k,hk⟩
    exact Nat.cast_injective (sub_eq_zero.mp e)
  intro h
  exact sum_congr rfl fun i _ ↦ by rw [h i i.property]

theorem size_bound {k m : ℕ} (hk : k ∈ S) (hm : m ∈ M) (ha : 0 < x k m) :
    k*m^v ≤ size v S M x := by
  have h : m^v ≤ row v M x k :=
    (Nat.le_mul_of_pos_right _ ha).trans (single_le_sum (f := fun j ↦ j^v*x k j)
      (fun _ _ ↦ Nat.zero_le _) hm)
  exact (Nat.mul_le_mul_left k h).trans (single_le_sum (f := fun i ↦ i*row v M x i)
    (fun _ _ ↦ Nat.zero_le _) hk)

theorem threshold_le (h : u < v) : threshold u v ≤ 3 * 2^v := by
  have e := Nat.pow_le_pow_right (by decide : 0 < 2) h
  rw [pow_succ] at e
  unfold threshold
  omega

theorem cube_bound (h : 3 ≤ v) : 3 * 2^v ≤ 3^v := by
  induction v, h using Nat.le_induction with
  | base => decide
  | succ n _ ih =>
    rw [pow_succ, pow_succ]
    omega

theorem large_vanish {k m : ℕ} (hu : 0 < u) (hv : u < v) (hn : size v S M x < threshold u v)
    (hk : k ∈ S) (hkp : 0 < k) (hm : m ∈ M) (hb : 3 ≤ m) (he : 3 ≤ v ∨ 2 ≤ k ∨ 4 ≤ m) :
    x k m = 0 := by
  by_contra! h
  have hsize := (size_bound hk hm (Nat.pos_of_ne_zero h)).trans_lt (hn.trans_le (threshold_le hv))
  have hg := (Nat.pow_le_pow_left hb v).trans (Nat.le_mul_of_pos_left _ hkp)
  rcases he with e|e|e
  · exact hsize.not_ge ((cube_bound e).trans hg)
  · by_cases h₃ : 3 ≤ v
    · exact hsize.not_ge ((cube_bound h₃).trans hg)
    have h₂ : v = 2 := by omega
    rw [h₂] at hsize
    exact hsize.not_ge ((by decide : 3*2^2 ≤ 2*3^2).trans
      (Nat.mul_le_mul e (Nat.pow_le_pow_left hb 2)))
  · by_cases h₃ : 3 ≤ v
    · exact hsize.not_ge ((cube_bound h₃).trans hg)
    have h₂ : v = 2 := by omega
    rw [h₂] at hsize
    have ht := (Nat.pow_le_pow_left e 2).trans (Nat.le_mul_of_pos_left (m^2) hkp)
    omega

end DegreeInvariants.FiberPowers

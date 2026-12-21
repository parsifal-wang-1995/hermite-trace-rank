module

public import DegreeInvariants.PrimeWindows
public import Mathlib.NumberTheory.Chebyshev

/-!
# A polynomial-size prime avoiding every exceptional equation

A coarse explicit exponent suffices. The proof uses the lower bound
on prime counting obtained from the central binomial coefficient.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Windows
open Finset

/-- The weak estimate 2^k ≤ k π(2^k) + k + 1. -/
theorem prime_lower {k : ℕ} (hk : 0 < k) :
    2^k ≤ k * Nat.primeCounting (2^k) + (k+1) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have he : Real.log ((2^k : ℕ) : ℝ) = (k : ℝ) * Real.log 2 := by
    simp [Real.log_pow]
  have hp : 0 < Real.log ((2^k : ℕ) : ℝ) := by rw [he]; positivity
  have h := (div_le_iff₀ hp).mp (Chebyshev.pi_ge (2^k))
  have ht : (1:ℝ) ≤ ((2^k : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_two_pow (n := k)
  have h' : Real.log (((2^k : ℕ) : ℝ) + 1) ≤ ((k : ℝ) + 1) * Real.log 2 := by
    have hlt : ((2^k : ℕ) : ℝ) + 1 ≤ 2^(k+1) := by
      rw [pow_succ]; push_cast at *; linarith
    have le := Real.log_le_log (by positivity) hlt
    rw [Real.log_pow, Nat.cast_add,Nat.cast_one] at le
    exact le
  rw [he] at h
  have v : ((2^k : ℕ) : ℝ) ≤ (k : ℝ) * (Nat.primeCounting (2^k) : ℝ) + ((k : ℝ)+1) := by
    apply le_of_mul_le_mul_right _ hlog
    linarith
  exact_mod_cast v

def bits (n : ℕ) := 10 + 8 * (Nat.log 2 n + 1)

theorem bit_bounds {n : ℕ} (hn : 0 < n) :
    bits n ≤ 18*n ∧ 1024*n^8 ≤ 2^(bits n) ∧ 2^(bits n) ≤ 2^18*n^8 := by
  have loglt := Nat.log_lt_self 2 hn.ne'
  have lo := Nat.lt_pow_succ_log_self (by decide : 1 < (2:ℕ)) n
  have hi := Nat.pow_log_le_self 2 hn.ne'
  have hi' : 2^(Nat.log 2 n+1) ≤ 2*n := by rw [pow_succ']; omega
  unfold bits
  refine ⟨by omega,?_⟩
  rw [pow_add,Nat.mul_comm 8,pow_mul]
  constructor
  · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left lo.le _)
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hi' 8)).trans_eq (by ring)

theorem more_primes {n : ℕ} (hn : 0 < n) :
    (excluded n (bits n)).card < Nat.primeCounting (2^(bits n)) := by
  obtain ⟨hk,hpow,_⟩ := bit_bounds hn
  have hp : 0 < bits n := by unfold bits; omega
  have h1 : bits n + 1 ≤ 19*n := by omega
  have h2 : n ≤ n^7 := by simpa using Nat.pow_le_pow_right hn (by decide : 1 ≤ 7)
  have h3 : n ≤ n^8 := by simpa using Nat.pow_le_pow_right hn (by decide : 1 ≤ 8)
  have cap : (excluded n (bits n)).card ≤ 40*n^7 := by
    apply (card_excluded n (bits n)).trans
    have t := Nat.mul_le_mul_right (2*n^6) h1
    linarith
  by_contra! h
  have hmul := Nat.mul_le_mul hk (h.trans cap)
  have hmain := prime_lower hp
  have hpos : 0 < n^8 := by positivity
  linarith

/-- One prime works for every slope with denominator at most n. The
arithmetic separation result is in the companion module. -/
theorem polynomial_prime {n : ℕ} (hn : 0 < n) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p ≤ 2^18*n^8 ∧ ¬ Exceptional n p := by
  have h := more_primes hn
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range] at h
  obtain ⟨p,hp,hout⟩ := exists_mem_notMem_of_card_lt_card h
  obtain ⟨hp,hprime⟩ := mem_filter.mp hp
  have le := Nat.le_of_lt_succ (mem_range.mp hp)
  exact ⟨p,hprime,lt_of_not_ge (fun hle => hout (mem_excluded le (Or.inl hle))),
    le.trans (bit_bounds hn).2.2,fun e => hout (mem_excluded le (Or.inr e))⟩

end DegreeInvariants.Windows

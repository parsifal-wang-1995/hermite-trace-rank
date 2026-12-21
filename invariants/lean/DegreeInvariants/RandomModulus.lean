module

public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# The probability of divisibility by one random scalar

d h is the number of finite Smith orders no larger than h.
The event already holds if the scalar is a unit. Otherwise
conditioning on the first digit costs q^(-1-d 0) and shifts
the sequence. The final value assumes d is constant from N on.
-/

@[expose] public section
namespace DegreeInvariants.RandomModulus

def rep (q : ℕ) : ℕ → ℕ
  | 0 => 1
  | r+1 => 1 + q * rep q r

def shift (d : ℕ → ℕ) : ℕ → ℕ := fun h ↦ d (h+1)

def unitMass (q : ℕ) : ℚ := ((q:ℚ)-1)/q

def next (q a : ℕ) (x : ℚ) : ℚ := unitMass q + x/(q:ℚ)^(a+1)

def base (q r : ℕ) : ℚ := (q:ℚ)^r / rep q r

def prob (q : ℕ) (d : ℕ → ℕ) : ℕ → ℚ
  | 0 => base q (d 0)
  | n+1 => next q (d 0) (prob q (shift d) n)

def Stable (d : ℕ → ℕ) (N : ℕ) : Prop := ∀ j, N ≤ j → d j = d N

variable {q n m : ℕ} {d e : ℕ → ℕ}

theorem rep_pos (q r : ℕ) : 0 < rep q r := by
  cases r <;> rw [rep] <;> omega

theorem rep_mul (q r : ℕ) : ((q:ℚ)-1)*rep q r + 1 = (q:ℚ)^(r+1) := by
  induction r with
  | zero => simp [rep]
  | succ r ih =>
    rw [rep,Nat.cast_add,Nat.cast_one,Nat.cast_mul,pow_succ _ (r+1),← ih]
    ring

theorem base_step (hq : 2 ≤ q) (r : ℕ) : base q r = next q r (base q r) := by
  have h : (0:ℚ) < q := by exact_mod_cast (show 0 < q by omega)
  have hp : (0:ℚ) < rep q r := by exact_mod_cast rep_pos q r
  unfold next unitMass base
  have he := rep_mul q r
  rw [pow_succ] at he ⊢
  field_simp
  linarith

theorem rep_ge (q r : ℕ) : q^r ≤ rep q r := by
  induction r with
  | zero => simp [rep]
  | succ r ih =>
    rw [pow_succ',rep]
    exact (Nat.mul_le_mul_left _ ih).trans (Nat.le_add_left _ _)

theorem bounds (hq : 2 ≤ q) (d : ℕ → ℕ) (n : ℕ) :
    unitMass q < prob q d n ∧ prob q d n ≤ 1 := by
  have h : (2:ℚ) ≤ q := by exact_mod_cast hq
  have ht : (0:ℚ) < q := by linarith
  induction n generalizing d with
  | zero =>
    rw [prob]
    have hp : (0:ℚ) < rep q (d 0) := by exact_mod_cast rep_pos q (d 0)
    constructor
    · rw [base_step hq]
      unfold next base
      exact lt_add_of_pos_right _ (by positivity)
    rw [base,div_le_iff₀ hp,one_mul]
    exact_mod_cast rep_ge q (d 0)
  | succ n ih =>
    obtain ⟨h1,h2⟩ := ih (shift d)
    rw [prob,next]
    constructor
    · have hh : 0 < unitMass q := by
        unfold unitMass
        exact div_pos (by linarith) ht
      exact lt_add_of_pos_right _ (div_pos (hh.trans h1) (by positivity))
    have he : (q:ℚ) ≤ (q:ℚ)^(d 0+1) :=
      le_self_pow₀ (by linarith) (by omega)
    refine le_trans (add_le_add_right (div_le_div₀ zero_le_one h2 ht he) _) ?_
    rw [unitMass,← add_div,sub_add_cancel,div_self ht.ne']

theorem next_lt (hq : 2 ≤ q) {a b : ℕ} (hab : a < b) {x y : ℚ}
    (hx : x ≤ 1) (hy : unitMass q < y) : next q b x < next q a y := by
  have ht : (2:ℚ) ≤ q := by exact_mod_cast hq
  have hp : (0:ℚ) < q := by linarith
  unfold next
  apply add_lt_add_right
  have he : 1/(q:ℚ) < y :=
    lt_of_le_of_lt ((div_le_div_iff_of_pos_right hp).mpr (by linarith : (1:ℚ) ≤ q-1)) hy
  have hs := pow_le_pow_right₀ (by linarith : (1:ℚ) ≤ q)
    (by omega : a+1+1 ≤ b+1)
  refine lt_of_le_of_lt (div_le_div₀ zero_le_one hx (by positivity) hs) ?_
  rw [pow_succ, mul_comm,div_mul_eq_div_div]
  exact (div_lt_div_iff_of_pos_right (by positivity)).mpr he

theorem unroll (hq : 2 ≤ q) (hd : Stable d n) :
    prob q d n = next q (d 0) (prob q (shift d) (n-1)) := by
  cases n with
  | zero =>
    have h : shift d 0 = d 0 := hd _ (Nat.zero_le _)
    simp only [Nat.zero_sub,prob,h]
    exact base_step hq _
  | succ n => rfl

theorem Stable.shifted (h : Stable d n) : Stable (shift d) (n-1) := by
  intro j hj
  exact (h _ (by omega : n ≤ j+1)).trans (h _ (by omega : n ≤ n-1+1)).symm

theorem peel (hq : 2 ≤ q) (hd : Stable d n) (he : Stable e m)
    (h : prob q d n = prob q e m) :
    d 0 = e 0 ∧ prob q (shift d) (n-1) = prob q (shift e) (m-1) := by
  rw [unroll hq hd,unroll hq he] at h
  have a := bounds hq (shift d) (n-1)
  have b := bounds hq (shift e) (m-1)
  rcases lt_trichotomy (d 0) (e 0) with hl|hl|hl
  · exact (h.symm.not_lt (next_lt hq hl b.2 a.1)).elim
  · refine ⟨hl,?_⟩
    rw [hl,next,next] at h
    have : (0:ℚ) < q := by exact_mod_cast (show 0 < q by omega)
    exact (div_left_inj₀ (by positivity)).mp (add_left_cancel h)
  exact (h.not_lt (next_lt hq hl a.2 b.1)).elim

/-- Cutoffs need not agree. This includes residue cardinality two. -/
theorem probability_injective (hq : 2 ≤ q) (hd : Stable d n) (he : Stable e m)
    (h : prob q d n = prob q e m) : d = e := by
  funext j
  induction j generalizing d e n m with
  | zero => exact (peel hq hd he h).1
  | succ j ih => exact ih hd.shifted he.shifted (peel hq hd he h).2

end DegreeInvariants.RandomModulus

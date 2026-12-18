module

public import DegreeInvariants.Contacts

/-!
# Counts of earlier labels in a homogeneous hierarchy

Index m in δ refers to m+1 classes. If a level is absent, δ m = 0.
For residue labels, the new label j has the fewest predecessors in
its class at every level simultaneously.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Three

/-- The initial incomplete cycle contributes at most one additional label. -/
theorem count_residue (j k : ℕ) {m : ℕ} (hm : 0 < m) :
    (∑ i ∈ Finset.range j, if i % m = k % m then 1 else 0) =
      j / m + if k % m < j % m then 1 else 0 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ,ih]
    have a := Nat.mod_add_div j m
    have b := Nat.mod_add_div (j+1) m
    have c := Nat.mod_lt j hm
    have d := Nat.mod_lt k hm
    by_cases h : m ∣ j+1
    · rw [Nat.mod_eq_zero_of_dvd h,Nat.succ_div_of_dvd h,mul_add,mul_one] at b
      rw [Nat.mod_eq_zero_of_dvd h,Nat.succ_div_of_dvd h]
      split_ifs <;> omega
    · rw [Nat.succ_div_of_not_dvd h] at b ⊢
      split_ifs <;> omega

def depth (n : ℕ) (δ : ℕ → ℕ) (i k : ℕ) : ℕ :=
  ∑ m ∈ Finset.range n, if i % (m+1) = k % (m+1) then δ m else 0

def newtonOrder (n : ℕ) (δ : ℕ → ℕ) (j : ℕ) : ℕ :=
  ∑ m ∈ Finset.range n, δ m * (j / (m+1))

theorem earlier (n : ℕ) (δ : ℕ → ℕ) (j k : ℕ) :
    ∑ i ∈ Finset.range j, depth n δ i k =
      newtonOrder n δ j +
        ∑ m ∈ Finset.range n, if k % (m+1) < j % (m+1) then δ m else 0 := by
  unfold depth newtonOrder
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  calc
    _ = δ m * ∑ i ∈ Finset.range j, if i % (m+1) = k % (m+1) then 1 else 0 := by
      simp only [Finset.mul_sum,mul_ite,mul_one,mul_zero]
    _ = _ := by rw [count_residue _ _ (Nat.succ_pos m),mul_add,mul_ite,mul_one,mul_zero]

theorem earlier_self (n : ℕ) (δ : ℕ → ℕ) (j : ℕ) :
    ∑ i ∈ Finset.range j, depth n δ i j = newtonOrder n δ j := by
  simp [earlier]

theorem terms_eq_order (c : Contacts) (δ : ℕ → ℕ) {step : ℚ}
    (jump : ∀ m, c.jump m = δ m * step) (j : Fin c.size) :
    c.terms j = newtonOrder c.size δ j.val * step := by
  rw [Contacts.terms,Contacts.atIndex,newtonOrder,Nat.cast_sum,Finset.sum_mul]
  have sub := Finset.range_mono j.isLt.le
  refine Eq.trans ?_ (Finset.sum_subset sub ?_)
  · exact Finset.sum_congr rfl fun m _ => by rw [jump,Nat.cast_mul]; ring
  · intro m _ out
    have lt : j.val < m+1 := by simp at out; omega
    rw [Nat.div_eq_of_lt lt,mul_zero,Nat.cast_zero,zero_mul]

end DegreeInvariants.Three

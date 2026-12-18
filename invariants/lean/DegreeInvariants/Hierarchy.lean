module

public import DegreeInvariants.Labelling
public import DegreeInvariants.Residues

/-!
# Recovering the contact of a pair from the level counts

For each possible number of classes count the integer valuation levels
having that many classes. Singleton levels may be discarded. This
compresses repeated partitions, including in wild residue characteristic.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Three.Levels
open Classical

variable {n : ℕ} (L : Levels (Fin n)) (M : ℕ)

/-- Number of successive congruence depths with m+1 nonsingleton groups. -/
def jumps (m : ℕ) : ℕ :=
  ∑ t ∈ Finset.range M, if m+1 < n ∧ L.classes (t+1) = m+1 then 1 else 0

theorem jumps_stop (m : ℕ) (h : n ≤ m+1) : L.jumps M m = 0 := by
  simp [jumps,not_lt.mpr h]

/-- The metric code in units of the base valuation. -/
def code (hn : 0 < n) (hm : 0 < M) (full : ∀ x y, L.rel 1 x y)
    (step : ℚ) (pos : 0 < step) : Contacts where
  size := n
  pos := hn
  jump m := L.jumps M m * step
  nn _ := mul_nonneg (Nat.cast_nonneg _) pos.le
  first hi := by
    have single : Subsingleton (Quotient (L.rel 1)) := by
      constructor
      intro a b
      obtain ⟨x,rfl⟩ := Quotient.mk_surjective a
      obtain ⟨y,rfl⟩ := Quotient.mk_surjective b
      exact Quotient.sound (full x y)
    have one : L.classes 1 = 1 := Nat.card_eq_one_iff_unique.mpr
      ⟨single,⟨Quotient.mk _ ⟨0,hn⟩⟩⟩
    have hp : 0 < L.jumps M 0 := by
      refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨0,Finset.mem_range.mpr hm,?_⟩
      simp [one,hi]
    exact mul_pos (Nat.cast_pos.mpr hp) pos
  stop m h := by rw [L.jumps_stop M m h,Nat.cast_zero,zero_mul]

/-- Every pair of distinct labels has exactly its original common depth. -/
theorem pair (hn : 0 < n) (last : ∀ x y, L.rel M x y → x = y) :
    ∃ e : Fin n ≃ Fin n, ∀ i k : Fin n, i ≠ k →
      depth n (L.jumps M) i.val k.val =
        ∑ t ∈ Finset.range M, if L.rel (t+1) (e k) (e i) then 1 else 0 := by
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨a,ha⟩ := L.label (Nat.card_fin n) last
  refine ⟨a.symm,fun i k ne => ?_⟩
  unfold depth jumps
  have pull (m : ℕ) :
      (if i.val % (m+1) = k.val % (m+1) then
        ∑ t ∈ Finset.range M, if m+1 < n ∧ L.classes (t+1) = m+1 then 1 else 0
        else 0) =
      ∑ t ∈ Finset.range M, if i.val % (m+1) = k.val % (m+1) ∧ m+1 < n ∧
        L.classes (t+1) = m+1 then 1 else 0 := by
    by_cases h : i.val % (m+1) = k.val % (m+1) <;> simp [h]
  simp_rw [pull]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t ht => ?_
  obtain ⟨dv,eq⟩ := ha (t+1) (Finset.mem_range.mp ht)
  have pos := L.positive (t+1)
  have le := Nat.le_of_dvd hn dv
  rw [Finset.sum_eq_single_of_mem (L.classes (t+1)-1) (Finset.mem_range.mpr (by omega))]
  · have he := eq (a.symm k) (a.symm i)
    rw [a.apply_symm_apply,a.apply_symm_apply] at he
    rw [Nat.sub_add_cancel pos]
    by_cases h : L.classes (t+1) < n
    · simp only [he,h,and_true,eq_comm]
    · have e : L.classes (t+1) = n := by omega
      have no : k.val ≠ i.val := fun r => ne (Fin.ext r.symm)
      simp [he,e,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt k.isLt,no]
  · intro m _ neq
    have ne' : L.classes (t+1) ≠ m+1 := by omega
    simp [ne']

end DegreeInvariants.Three.Levels

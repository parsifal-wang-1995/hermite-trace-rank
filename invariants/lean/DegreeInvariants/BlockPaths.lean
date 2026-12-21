module

public import DegreeInvariants.Interleaving
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Gluing local differences without creating new observations

On any chain at most one block can affect the rank path below the
truncation cap. Consequently the deviation of *any* test is additive.
No linearity in the observations is assumed.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Chains
open Finset

variable {J : Type*} [DecidableEq J] {U : Finset J}
variable {n r : J → Path} {k : ℕ}

structure LocalPaths (U : Finset J) (k : ℕ) (n r : J → Path) : Prop where
  mono : ∀ i ∈ U, Monotone (n i)
  lower : ∀ i ∈ U, ∀ t, min k (n i t) ≤ r i t
  upper : ∀ i ∈ U, ∀ t, r i t ≤ n i t

def allBlocks (U : Finset J) (k : ℕ) (r : J → Path) : Path :=
  fun t => min (2*k) (∑ i ∈ U, r i t)

def oneBlock (U : Finset J) (k : ℕ) (n r : J → Path) (i : J) : Path :=
  fun t => min (2*k) (r i t + ∑ j ∈ U.erase i, n j t)

omit [DecidableEq J] in
theorem LocalPaths.le (p : LocalPaths U k n r) (t : ℕ) :
    allBlocks U k r t ≤ allBlocks U k n t :=
  min_le_min le_rfl (sum_le_sum fun i hi => p.upper i hi t)

theorem LocalPaths.between (p : LocalPaths U k n r) (t : ℕ) (i : J) (hi : i ∈ U) :
    allBlocks U k r t ≤ oneBlock U k n r i t ∧ oneBlock U k n r i t ≤ allBlocks U k n t := by
  unfold allBlocks oneBlock
  rw [← add_sum_erase U (fun i => r i t) hi,← add_sum_erase U (fun i => n i t) hi]
  exact ⟨min_le_min le_rfl (Nat.add_le_add_left (sum_le_sum fun j hj =>
    p.upper j (erase_subset _ _ hj) t) _), min_le_min le_rfl
      (Nat.add_le_add_right (p.upper i hi t) _)⟩

omit [DecidableEq J] in
theorem LocalPaths.large (p : LocalPaths U k n r) {t : ℕ}
    (h : allBlocks U k r t ≠ allBlocks U k n t) : ∃ i ∈ U, k < n i t := by
  by_contra! hs
  apply h
  unfold allBlocks
  congr 1
  apply sum_congr rfl
  intro i hi
  exact le_antisymm (p.upper i hi t)
    ((min_eq_right (hs i hi)).symm.trans_le (p.lower i hi t))

theorem LocalPaths.no_two (p : LocalPaths U k n r) {t : ℕ}
    (h : allBlocks U k r t ≠ allBlocks U k n t)
    {i j : J} (hi : i ∈ U) (hj : j ∈ U) (hli : k < n i t) (hlj : k < n j t) :
    i = j := by
  by_contra he
  have hri : k ≤ r i t := (min_eq_left hli.le).symm.trans_le (p.lower i hi t)
  have hrj : k ≤ r j t := (min_eq_left hlj.le).symm.trans_le (p.lower j hj t)
  have ht : 2*k ≤ ∑ a ∈ U, r a t := by
    rw [← add_sum_erase U (fun a => r a t) hi,two_mul]
    exact Nat.add_le_add hri (hrj.trans (single_le_sum (f := fun a => r a t)
      (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨Ne.symm he,hj⟩)))
  have ht' := ht.trans (sum_le_sum fun a ha => p.upper a ha t)
  exact h ((min_eq_left ht).trans (min_eq_left ht').symm)

theorem LocalPaths.exception (p : LocalPaths U k n r)
    (h : allBlocks U k r ≠ allBlocks U k n) :
    ∃ i ∈ U, ∀ t, allBlocks U k r t ≠ allBlocks U k n t →
      ∀ j ∈ U, j ≠ i → r j t = n j t := by
  obtain ⟨t₀,he⟩ := Function.ne_iff.mp h
  obtain ⟨i,hi,hli⟩ := p.large he
  refine ⟨i,hi,?_⟩
  intro t ht j hj hji
  have hsmall : n j t ≤ k := by
    by_contra! hlarge
    apply hji
    rcases le_total t t₀ with h₁|h₁
    · exact p.no_two he hj hi (hlarge.trans_le (p.mono j hj h₁)) hli
    exact p.no_two ht hj hi hlarge (hli.trans_le (p.mono i hi h₁))
  exact le_antisymm (p.upper j hj t)
    ((min_eq_right hsmall).symm.trans_le (p.lower j hj t))

/-- The pointwise identity used before summing over permutations. -/
theorem block_deviation (p : LocalPaths U k n r) (f : Path → ℤ) :
    f (allBlocks U k r) - f (allBlocks U k n) =
      ∑ i ∈ U, (f (oneBlock U k n r i) - f (allBlocks U k n)) := by
  have same (t : ℕ) (ht : allBlocks U k r t = allBlocks U k n t)
      (i : J) (hi : i ∈ U) : oneBlock U k n r i t = allBlocks U k n t := by
    obtain ⟨hl,hr⟩ := p.between t i hi
    exact le_antisymm hr (ht.ge.trans hl)
  by_cases h : allBlocks U k r = allBlocks U k n
  · rw [h,sub_self]
    symm
    exact sum_eq_zero fun i hi => sub_eq_zero.mpr (congrArg f
      (funext fun t => same t (congrFun h t) i hi))
  obtain ⟨i,hi,he⟩ := p.exception h
  have orig : oneBlock U k n r i = allBlocks U k r := by
    funext t
    by_cases ht : allBlocks U k r t = allBlocks U k n t
    · exact (same t ht i hi).trans ht.symm
    unfold oneBlock allBlocks
    rw [← add_sum_erase U (fun j => r j t) hi]
    have eq : ∑ j ∈ U.erase i, n j t = ∑ j ∈ U.erase i, r j t :=
      sum_congr rfl fun j hj => (he t ht j (mem_erase.mp hj).2 (mem_erase.mp hj).1).symm
    rw [eq]
  rw [sum_eq_single_of_mem i hi,orig]
  intro j hj hji
  refine sub_eq_zero.mpr (congrArg f (funext fun t => ?_))
  by_cases ht : allBlocks U k r t = allBlocks U k n t
  · exact same t ht j hj
  unfold oneBlock allBlocks
  rw [he t ht j hj hji,add_sum_erase U (fun a => n a t) hj]

theorem interleaved_lower {h j : ℕ} (L : ℕ) {f : Path → ℤ}
    {T : Finset ℕ} (hf : Uses (h+2*(j+1)) T (fun w => f (prefixRank w)))
    (small : T.card < j+1) :
    interleaved h j L f (G (F h (j+1))) = 0 := by
  rw [interleaved_difference, cancel_lower hf small, mul_zero]

def upperTest (h k : ℕ) (P : Path) : ℤ :=
  if ∀ j ∈ range k, P (time h j) = h+j+1 then 1 else 0

/-- The permutation difference equals exactly one chain's multiplicity. -/
theorem one_flag (h j L : ℕ) :
    interleaved h j L (upperTest h (j+1)) (G (F h (j+1))) =
      (((h+1).factorial * 2^j * (L+1).factorial : ℕ) : ℤ) := by
  rw [interleaved_difference]
  change _ * test (upperEvent h (j+1)) (alternating h (j+1)) = _
  rw [upper_multiplicity,mul_one]

end DegreeInvariants.Chains

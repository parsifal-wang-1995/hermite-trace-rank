module

public import DegreeInvariants.FlagCancellation
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring

/-!
# The rank-word difference after interleaving and truncation

For any test of the entire prefix path, only placements with the first
m-1 positions local survive. The rest of the path is constant at its cap.
All positions are zero-based, and prefix lengths are ordinary counts.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Chains
open Finset

abbrev Path := ℕ → ℕ

def localCount (I : Finset ℕ) (t : ℕ) := (range t ∩ I).card

def capped (r : ℕ) (I : Finset ℕ) (w : Word) : Path := fun t =>
  min r (t - localCount I t + prefixRank w (localCount I t))

theorem count_le (I : Finset ℕ) (t : ℕ) : localCount I t ≤ t :=
  (card_le_card inter_subset_left).trans_eq (card_range _)

theorem count_eq {I : Finset ℕ} {t : ℕ} :
    localCount I t = t ↔ range t ⊆ I := by
  constructor
  · intro h
    have he : range t ∩ I = range t :=
      eq_of_subset_of_card_le inter_subset_left ((card_range t).trans_le h.ge)
    exact he ▸ (inter_subset_right (s₁ := range t) (s₂ := I))
  · intro h
    rw [localCount,inter_eq_left.mpr h,card_range]

private theorem count_mono (I : Finset ℕ) : Monotone (localCount I) := by
  intro i j hij
  exact card_le_card (inter_subset_inter (range_subset_range.mpr hij) Subset.rfl)

variable {h j L : ℕ} {I : Finset ℕ}

/-- If the last special time is delayed, the two choices of the last
pair give the same *entire* capped path. -/
theorem delayed (late : ¬ range (time h j) ⊆ I) (w : Word)
    (hw : w.length = h+2*j) (hc : w.count true = h+j) :
    capped (h+j+1) I (extend true w) = capped (h+j+1) I (extend false w) := by
  funext t
  have le := count_le I t
  by_cases e : localCount I t = w.length + 1
  · have lt : w.length + 1 < t := by
      by_contra! he
      have eq : t = time h j := by unfold time; omega
      subst t
      exact late (count_eq.mp (e.trans (by unfold time; omega)))
    simp only [capped, e, rank_extend]
    simp [prefixRank,List.take_of_length_le
      (show w.reverse.length ≤ w.length + 1 by simp),hc]
    omega
  · simp only [capped,rank_extend,ite_eq_right e]

/-- If all but the final local letter come first, inserting the remaining
letter anywhere preserves the rank path extended constantly. -/
theorem early (soon : range (time h j) ⊆ I) (b : Bool) (w : Word)
    (hw : w.length = h+2*j) (hc : w.count true = h+j) :
    capped (h+j+1) I (extend b w) = prefixRank (extend b w) := by
  funext t
  by_cases le : t ≤ time h j
  · have eq : localCount I t = t := count_eq.mpr ((range_subset_range.mpr le).trans soon)
    rw [capped,eq,Nat.sub_self,zero_add]
    apply min_eq_right
    rw [rank_extend]
    have hh : prefixRank w t ≤ h+j := by
      unfold prefixRank
      have hle := congrArg (List.count true) (List.take_append_drop t w.reverse)
      rw [List.count_append,List.count_reverse,hc] at hle
      omega
    split_ifs <;> omega
  have hlo : w.length + 1 ≤ localCount I t := by
    have he := count_mono I (le_of_not_ge le)
    rw [count_eq.mpr soon] at he
    unfold time at he
    omega
  have ht : w.length + 1 < t := by unfold time at le; omega
  have all (d : ℕ) (hd : w.length ≤ d) : prefixRank w d = h+j := by
    rw [prefixRank,List.take_of_length_le (by simpa using hd),List.count_reverse,hc]
  have tle := count_le I t
  simp only [capped,rank_extend,all _ (show w.length ≤ t by omega),
    all _ (show w.length ≤ localCount I t by omega)]
  split_ifs <;> omega

theorem surviving (I : Finset ℕ) (f : Path → ℤ) (h j : ℕ) :
    test (fun w => f (capped (h+j+1) I w)) (alternating h (j+1)) =
      if range (time h j) ⊆ I then test (fun w => f (prefixRank w)) (alternating h (j+1))
      else 0 := by
  split
  · rename_i hs
    rw [alternating,test_dif,test_dif]
    apply test_congr
    intro w hw hc
    rw [early hs true w hw hc, early hs false w hw hc]
  · rename_i hl
    rw [alternating,test_dif]
    have eq : test (fun _ => 0) = 0 := by
      apply FreeAddCommGroup.lift_ext
      intro w
      simp [test]
    refine (test_congr (g := fun _ => 0) ?_).trans ?_
    · intro w hw hc
      rw [delayed hl w hw hc,sub_self]
    rw [eq]
    rfl

def placements (s L : ℕ) := (range (s+1+L)).powersetCard (s+1)

theorem count_surviving (s L : ℕ) :
    ((placements s L).filter (fun I => range s ⊆ I)).card = L+1 := by
  have e : (placements s L).filter (fun I => range s ⊆ I) =
      (Ico s (s+1+L)).image (fun i => insert i (range s)) := by
    ext U
    constructor
    · intro h
      obtain ⟨hU,hs⟩ := mem_filter.mp h
      obtain ⟨hsub,hc⟩ := mem_powersetCard.mp hU
      have one : (U \ range s).card = 1 := by rw [card_sdiff_of_subset hs,hc,card_range]; omega
      obtain ⟨i,hi⟩ := card_eq_one.mp one
      have hm := mem_sdiff.mp (show i ∈ U \ range s by rw [hi]; simp)
      have lo : s ≤ i := le_of_not_gt (fun h => hm.2 (mem_range.mpr h))
      refine mem_image.mpr ⟨i,mem_Ico.mpr ⟨lo,mem_range.mp (hsub hm.1)⟩,?_⟩
      rw [← union_singleton,← hi,union_sdiff_of_subset hs]
    · intro h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      have ht := mem_Ico.mp hi
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset (mem_range.mpr ht.2)
        (range_subset_range.mpr (by omega)),?_⟩,subset_insert _ _⟩
      rw [card_insert_of_notMem (by simpa using ht.1),card_range]
  rw [e,card_image_of_injOn,Nat.card_Ico]
  · omega
  · intro i hi j hj he
    change insert i (range s) = insert j (range s) at he
    have hji : i ∈ insert j (range s) := he ▸ mem_insert_self i (range s)
    exact (mem_insert.mp hji).resolve_right
      (fun h => (mem_Ico.mp hi).1.not_gt (mem_range.mp h))

/-- The signed local input is passed through all interleavings, each
with L! outside label orders. This is the full raw permutation formula. -/
def interleaved (h j L : ℕ) (f : Path → ℤ) (x : Formal) : ℤ :=
  (L.factorial : ℤ) * ∑ I ∈ placements (time h j) L, test
    (fun w => f (capped (h+j+1) I w)) x

theorem interleaved_difference (h j L : ℕ) (f : Path → ℤ) :
    interleaved h j L f (G (F h (j+1))) =
    (((h+1).factorial * 2^j * (L+1).factorial : ℕ) : ℤ) *
      test (fun w => f (prefixRank w)) (alternating h (j+1)) := by
  unfold interleaved
  rw [(rank_difference h j).1]
  simp only [map_nsmul,nsmul_eq_mul,surviving,← mul_sum,← sum_filter,
    sum_const,count_surviving]
  rw [Nat.factorial_succ L]
  push_cast
  ring

end DegreeInvariants.Chains

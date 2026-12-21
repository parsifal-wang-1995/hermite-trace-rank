module

public import DegreeInvariants.RankWords
public import Mathlib.Data.List.Count
public import Mathlib.Data.Finset.Card

/-!
# All lower flag observations vanish

A test is any integer-valued function of the ranks at the queried times.
It need not be an indicator. A missing special time pairs opposite signs.
At all the special times the upper choice has signed multiplicity one
before the coefficient of rank_difference is applied.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Chains
open FreeAddCommGroup Finset

def prefixRank (w : Word) (t : ℕ) : ℕ := (w.reverse.take t).count true
def extend (b : Bool) (w : Word) : Word := (!b) :: b :: w

@[simp] theorem extend_length (b : Bool) (w : Word) : (extend b w).length = w.length + 2 :=
  rfl

theorem rank_extend (b : Bool) (w : Word) (t : ℕ) :
    prefixRank (extend b w) t = prefixRank w t +
      if t ≤ w.length then 0 else if t = w.length + 1 then (if b then 1 else 0) else 1 := by
  have eq : (extend b w).reverse = w.reverse ++ [b,!b] := by simp [extend]
  unfold prefixRank
  rw [eq,List.take_append,List.count_append,List.length_reverse]
  congr 1
  by_cases h : t ≤ w.length
  · simp [h,Nat.sub_eq_zero_of_le h]
  by_cases e : t = w.length+1
  · subst t
    cases b <;> simp
  have hlt : [b,!b].length ≤ t-w.length := by simp; omega
  rw [List.take_of_length_le hlt]
  cases b <;> simp [h,e]

def test (f : Word → ℤ) : Formal →+ ℤ := lift f

theorem test_dif (x : Formal) (f : Word → ℤ) :
    test f (dif x) = test (fun w => f (extend true w) - f (extend false w)) x := by
  have he : (test f).comp dif =
      test (fun w => f (extend true w) - f (extend false w)) := by
    apply lift_ext
    intro w
    simp [dif_apply,test,extend]
  exact DFunLike.congr_fun he x

theorem test_congr {h k : ℕ} {f g : Word → ℤ}
    (e : ∀ w : Word, w.length = h+2*k → w.count true = h+k → f w = g w) :
    test f (alternating h k) = test g (alternating h k) := by
  induction k generalizing f g with
  | zero =>
    simp only [alternating,ones,test,lift_apply_of]
    exact e _ (by simp) (by simp)
  | succ k ih =>
    rw [alternating,test_dif,test_dif]
    apply ih
    intro w hw hq
    have he (b) : f (extend b w) = g (extend b w) := by
      apply e
      · rw [extend_length,hw]; omega
      · cases b <;> simp [extend,hq] <;> omega
    rw [he,he]

/-- Dependence only on cumulative ranks at a specified finite set of times. -/
def Uses (m : ℕ) (T : Finset ℕ) (f : Word → ℤ) : Prop :=
  ∀ u v : Word, u.length = m → v.length = m →
    (∀ t ∈ T, prefixRank u t = prefixRank v t) → f u = f v

def time (h j : ℕ) := h + 2*j + 1

theorem cancel_missing {h k : ℕ} {T : Finset ℕ} {f : Word → ℤ}
    (hf : Uses (h+2*k) T f) (miss : ∃ j < k, time h j ∉ T) :
    test f (alternating h k) = 0 := by
  induction k generalizing f with
  | zero => simp at miss
  | succ k ih =>
    rw [alternating,test_dif]
    obtain ⟨j,hj,hm⟩ := miss
    by_cases e : j = k
    · subst j
      have hzero (w : Word) (hw : w.length = h+2*k) :
          f (extend true w) - f (extend false w) = 0 := by
        apply sub_eq_zero.mpr
        apply hf
        · rw [extend_length,hw]; omega
        · rw [extend_length,hw]; omega
        intro t ht
        have ne : t ≠ w.length + 1 := by
          rw [hw]
          change t ≠ time h k
          exact fun he => hm (he ▸ ht)
        simp only [rank_extend,ite_eq_right ne]
      rw [test_congr (g := fun _ => 0) (fun w hw _ => hzero w hw)]
      have h0 : test (fun _ => 0) = 0 := by
        apply lift_ext
        intro w
        simp [test]
      rw [h0]
      rfl
    refine ih ?_ ⟨j,by omega,hm⟩
    intro u v hu hv eq
    have he (b) : f (extend b u) = f (extend b v) := by
      apply hf
      · rw [extend_length,hu]; omega
      · rw [extend_length,hv]; omega
      intro t ht
      rw [rank_extend,rank_extend,eq t ht,hu,hv]
    dsimp only
    rw [he,he]

theorem cancel_lower {h k : ℕ} {T : Finset ℕ} {f : Word → ℤ}
    (hf : Uses (h+2*k) T f) (small : T.card < k) :
    test f (alternating h k) = 0 := by
  have hc : ((Finset.range k).image (time h)).card = k := by
    rw [card_image_of_injective _ (by intro i j; unfold time; omega),card_range]
  obtain ⟨t,ht,hn⟩ := exists_mem_notMem_of_card_lt_card (small.trans_eq hc.symm)
  obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
  exact cancel_missing hf ⟨j,mem_range.mp hj,hn⟩

/-- Observe the upper rank at every midpoint of a pair. -/
def upperEvent (h k : ℕ) (w : Word) : ℤ :=
  if ∀ j ∈ Finset.range k, prefixRank w (time h j) = h+j+1 then 1 else 0

theorem upperEvent_uses (h k : ℕ) :
    Uses (h+2*k) ((Finset.range k).image (time h)) (upperEvent h k) := by
  intro u v _ _ he
  have h' (j : ℕ) (hj : j ∈ Finset.range k) :=
    he _ (mem_image_of_mem _ hj)
  have iff : (∀ j ∈ Finset.range k, prefixRank u (time h j) = h+j+1) ↔
      ∀ j ∈ Finset.range k, prefixRank v (time h j) = h+j+1 := by
    constructor
    · intro t j hj
      rw [← h' j hj, t j hj]
    · intro t j hj
      rw [h' j hj, t j hj]
  simp only [upperEvent,iff]

theorem upper_multiplicity (h k : ℕ) : test (upperEvent h k) (alternating h k) = 1 := by
  induction k with
  | zero => simp [alternating,ones,test,upperEvent]
  | succ k ih =>
    rw [alternating,test_dif]
    refine Eq.trans (test_congr ?_) ih
    intro w hw hc
    have past (b : Bool) (j : ℕ) (hj : j < k) :
        prefixRank (extend b w) (time h j) = prefixRank w (time h j) := by
      rw [rank_extend,ite_eq_left (show time h j ≤ w.length by unfold time; omega),add_zero]
    have now (b : Bool) : prefixRank (extend b w) (time h k) =
        h+k + if b then 1 else 0 := by
      have ht : time h k = w.length + 1 := by rw [hw]; rfl
      rw [rank_extend,ht,ite_eq_right (by omega),ite_eq_left rfl,prefixRank,
        List.take_of_length_le (by simp),List.count_reverse,hc]
    have yes : upperEvent h (k+1) (extend true w) = upperEvent h k w := by
      have iff : (∀ j ∈ Finset.range (k+1), prefixRank (extend true w) (time h j) = h+j+1)
          ↔ ∀ j ∈ Finset.range k, prefixRank w (time h j) = h+j+1 := by
        constructor
        · intro hv j hj
          rw [← past true j (mem_range.mp hj)]
          exact hv j (mem_range.mpr ((mem_range.mp hj).trans (Nat.lt_succ_self _)))
        · intro hv j hj
          rcases (Nat.le_of_lt_succ (mem_range.mp hj)).eq_or_lt with hjk|hjk
          · subst j
            simp [now]
          rw [past true j hjk,hv j (mem_range.mpr hjk)]
      simp only [upperEvent,iff]
    have no : upperEvent h (k+1) (extend false w) = 0 := by
      apply ite_eq_right
      intro hv
      have e := hv k (mem_range.mpr (Nat.lt_succ_self _))
      simp [now] at e
    rw [yes,no,sub_zero]

theorem rank_word_lower {h j : ℕ} {T : Finset ℕ} {f : Word → ℤ}
    (hf : Uses (h+2*(j+1)) T f) (small : T.card < j+1) :
    test f (G (F h (j+1))) = 0 := by
  rw [(rank_difference h j).1,map_nsmul,cancel_lower hf small,smul_zero]

theorem rank_word_gap (h j : ℕ) :
    test (upperEvent h (j+1)) (G (F h (j+1))) = ((h+1).factorial * 2^j : ℕ) := by
  rw [(rank_difference h j).1,map_nsmul,upper_multiplicity,nsmul_eq_mul,mul_one]

end DegreeInvariants.Chains

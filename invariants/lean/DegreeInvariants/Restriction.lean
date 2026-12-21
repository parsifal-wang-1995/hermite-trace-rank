module

public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# The finite restriction hierarchy

A prescribed-column minor has a weight in [0,1], zero on dependent sets.
At a given price vector we multiply all minor maxima by the *same*
complementary factor. This makes the last maximum just the unknown weight.
The variational formula is an explicit input. No attainment is assumed.
The proof also works for the singleton price family of two-site readings.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Restriction
open Finset

variable {J K : Type*} [DecidableEq J] [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Properties supplied by integral minors, including singular matrices. -/
structure Valid (w : Finset J → K) : Prop where
  empty : w ∅ = 1
  nonneg : ∀ T, 0 ≤ w T
  anti : Antitone w

/-- The complement is taken inside S. The branch k > |S| is never needed. -/
def level (w : Finset J → K) (S : Finset J) (d : J → K) (k : ℕ) : K :=
  if h : k ≤ S.card then
    (S.powersetCard k).sup' (powersetCard_nonempty.mpr h)
      (fun A => w A * ∏ i ∈ S \ A, d i)
  else 0

def partialSum (w : Finset J → K) (S : Finset J) (d : J → K) (m : ℕ) : K :=
  ∑ k ∈ range m, level w S d (k + 1) / level w S d k

def trial (w : Finset J → K) (S : Finset J) (d : J → K) : K :=
  partialSum w S d S.card

def bottom (w : Finset J → K) (S : Finset J) (d : J → K) : K :=
  level w S d (S.card - 1)

def initial (w : Finset J → K) (S : Finset J) (d : J → K) : K :=
  partialSum w S d (S.card - 1)

/-- The family may be a simplex with coordinates raised to a fixed power,
or even the single vector of ones. -/
def Admissible (S : Finset J) (P : Set (J → K)) : Prop :=
  P.Nonempty ∧ ∀ d ∈ P, ∀ i ∈ S, 0 < d i ∧ d i ≤ 1

def Reads (w : Finset J → K) (S : Finset J) (P : Set (J → K)) (z : K) : Prop :=
  IsGLB (trial w S '' P) z

variable {w v : Finset J → K} {S : Finset J} {P : Set (J → K)} {d : J → K}

omit [IsStrictOrderedRing K] in
theorem level_top (w : Finset J → K) (S : Finset J) (d : J → K) :
    level w S d S.card = w S := by
  simp [level, powersetCard_self]

omit [IsStrictOrderedRing K] in
theorem level_congr {m : ℕ} (h : ∀ A ⊆ S, A.card = m → w A = v A) :
    level w S d m = level v S d m := by
  unfold level
  split
  · apply sup'_congr _ rfl
    intro A hA
    obtain ⟨hs, hc⟩ := mem_powersetCard.mp hA
    rw [h A hs hc]
  · rfl

theorem level_bounds (hw : Valid w) (hd : ∀ i ∈ S, 0 < d i ∧ d i ≤ 1)
    (m : ℕ) (hm : m ≤ S.card) :
    (0 ≤ level w S d m ∧ level w S d m ≤ 1) ∧
      (0 < w S → 0 < level w S d m) := by
  rw [level, dite_eq_left hm]
  have hP : (S.powersetCard m).Nonempty := powersetCard_nonempty.mpr hm
  obtain ⟨A, hA⟩ := hP
  have lt : 0 < ∏ i ∈ S \ A, d i :=
    prod_pos fun i hi => (hd i (mem_sdiff.mp hi).1).1
  refine ⟨⟨(mul_nonneg (hw.nonneg A) lt.le).trans (le_sup' (fun A => w A * ∏ i ∈ S \ A, d i) hA),
    sup'_le _ _ ?_⟩, fun hs => ?_⟩
  · intro B _
    have hw1 := (hw.anti (empty_subset B)).trans_eq hw.empty
    have hp : ∏ i ∈ S \ B, d i ≤ 1 := by
      simpa using prod_le_prod_of_subset_of_le_one₀ (f := d) (empty_subset (S \ B))
        (fun i hi => (hd i (mem_sdiff.mp hi).1).1.le)
        (fun i hi _ => (hd i (mem_sdiff.mp hi).1).2)
    exact (mul_le_of_le_one_right (hw.nonneg B) hp).trans hw1
  · exact (mul_pos (hs.trans_le (hw.anti (mem_powersetCard.mp hA).1)) lt).trans_le
      (le_sup' (fun A => w A * ∏ i ∈ S \ A, d i) hA)

omit [IsStrictOrderedRing K] in
theorem trial_eq (hS : S.Nonempty) (w : Finset J → K) (d : J → K) :
    trial w S d = initial w S d + w S / bottom w S d := by
  have k : S.card - 1 + 1 = S.card := Nat.sub_add_cancel (card_pos.mpr hS)
  have h := Finset.sum_range_succ (fun i => level w S d (i + 1) / level w S d i)
    (S.card - 1)
  rw [k, level_top] at h
  exact h

/-- Even a zero denominator gives the correct identity. It can occur only
when the full weight is zero. Lean uses the value zero for 0 / 0. -/
theorem cancel_last (hw : Valid w) (hS : S.Nonempty)
    (hd : ∀ i ∈ S, 0 < d i ∧ d i ≤ 1) :
    bottom w S d * (trial w S d - initial w S d) = w S := by
  rw [trial_eq hS, add_sub_cancel_left]
  by_cases hs : w S = 0
  · simp [hs]
  have hb : 0 < bottom w S d :=
    (level_bounds hw hd _ (Nat.sub_le _ _)).2 ((hw.nonneg S).lt_of_ne (Ne.symm hs))
  exact mul_div_cancel₀ _ hb.ne'

/-- The exact inverse is an upper envelope of affine functions of the
reading. The previous levels determine all their coefficients. -/
theorem inverse (hw : Valid w) (hS : S.Nonempty) (hp : Admissible S P)
    {z : K} (hz : Reads w S P z) :
    IsLUB ((fun d => bottom w S d * (z - initial w S d)) '' P) (w S) := by
  constructor
  · rintro _ ⟨d, hd, rfl⟩
    have hz' : z ≤ trial w S d := hz.1 ⟨d, hd, rfl⟩
    have hb : 0 ≤ bottom w S d := (level_bounds hw (hp.2 d hd) _ (Nat.sub_le _ _)).1.1
    exact (mul_le_mul_of_nonneg_left (sub_le_sub_right hz' _) hb).trans_eq
      (cancel_last hw hS (hp.2 d hd))
  · intro b hb
    by_contra! h
    obtain ⟨_, ⟨d, hd, rfl⟩, hz', hlt⟩ := IsGLB.exists_between hz
      (show z < z + (w S - b) by exact lt_add_of_pos_right _ (sub_pos.mpr h))
    have hbd : bottom w S d * (z - initial w S d) ≤ b := hb ⟨d, hd, rfl⟩
    have h1 : bottom w S d ≤ 1 := (level_bounds hw (hp.2 d hd) _ (Nat.sub_le _ _)).1.2
    have hsmall := mul_le_of_le_one_left (sub_nonneg.mpr hz') h1
    have he := cancel_last hw hS (hp.2 d hd)
    linarith

omit [IsStrictOrderedRing K] in
theorem partial_congr {m : ℕ} (h : ∀ A ⊆ S, A.card ≤ m → w A = v A) :
    partialSum w S d m = partialSum v S d m := by
  apply sum_congr rfl
  intro j hj
  have lt := mem_range.mp hj
  rw [level_congr (w := w) (v := v) (S := S) (m := j+1)
    (fun A hA hc => h A hA (hc.trans_le lt))]
  rw [level_congr (w := w) (v := v) (S := S) (m := j)
    (fun A hA hc => h A hA (hc.trans_le lt.le))]

omit [IsStrictOrderedRing K] in
theorem reads_congr {z : K} (h : ∀ A ⊆ S, w A = v A)
    (hz : Reads w S P z) : Reads v S P z := by
  have e : trial w S = trial v S :=
    funext fun _ => partial_congr fun A hA _ => h A hA
  unfold Reads at *
  rwa [← e]

/-- Compare readings when the lower levels agree. The slope is at most
one. This is conditional stability, with the lower-level data fixed. -/
theorem one_sided (hw : Valid w) (hv : Valid v) (hS : S.Nonempty)
    (hp : Admissible S P) (h : ∀ A ⊂ S, w A = v A)
    {x y e : K} (hx : Reads w S P x) (hy : Reads v S P y)
    (he : 0 ≤ e) (hxy : x ≤ y + e) : w S ≤ v S + e := by
  have kl : S.card - 1 < S.card := Nat.sub_lt (card_pos.mpr hS) Nat.one_pos
  have same : ∀ A ⊆ S, A.card ≤ S.card - 1 → w A = v A := by
    intro A hA ha
    exact h A (Finset.ssubset_iff_subset_ne.mpr ⟨hA, fun eq =>
      (ha.trans_lt kl).ne (congrArg card eq)⟩)
  apply (inverse hw hS hp hx).2
  rintro _ ⟨d, hd, rfl⟩
  have hb : bottom w S d = bottom v S d :=
    level_congr (fun A hA ha => same A hA ha.le)
  have ha : initial w S d = initial v S d := partial_congr same
  change bottom w S d * (x - initial w S d) ≤ v S + e
  rw [hb, ha]
  have hlow : bottom v S d * (y - initial v S d) ≤ v S :=
    (inverse hv hS hp hy).1 ⟨d, hd, rfl⟩
  have hpos : 0 ≤ bottom v S d ∧ bottom v S d ≤ 1 :=
    (level_bounds hv (hp.2 d hd) _ (Nat.sub_le _ _)).1
  have ht := mul_le_mul_of_nonneg_left hxy hpos.1
  have hs := mul_le_of_le_one_left he hpos.2
  linarith

/-- Agreement of all readings through order k is equivalent to agreement
of all prescribed-column weights through k. Only nonempty sets are queried. -/
theorem hierarchy (hw : Valid w) (hv : Valid v)
    (D : Finset J → Set (J → K)) (x y : Finset J → K) (k : ℕ)
    (hp : ∀ S, S.Nonempty → S.card ≤ k → Admissible S (D S))
    (hx : ∀ S, S.Nonempty → S.card ≤ k → Reads w S (D S) (x S))
    (hy : ∀ S, S.Nonempty → S.card ≤ k → Reads v S (D S) (y S)) :
    (∀ S, S.Nonempty → S.card ≤ k → x S = y S) ↔
      (∀ S : Finset J, S.card ≤ k → w S = v S) := by
  constructor
  · intro h T
    induction T using Finset.strongInductionOn with
    | _ S ih =>
      intro hk
      rcases S.eq_empty_or_nonempty with h0|hs
      · rw [h0,hw.empty,hv.empty]
      have lower (A : Finset J) (hA : A ⊂ S) : w A = v A :=
        ih A hA ((card_lt_card hA).le.trans hk)
      have xx := hx S hs hk
      rw [h S hs hk] at xx
      have yy := hy S hs hk
      apply le_antisymm
      · simpa using one_sided hw hv hs (hp S hs hk) lower xx yy le_rfl (le_of_eq
          (add_zero (y S)).symm)
      · simpa using one_sided hv hw hs (hp S hs hk) (fun A ha => (lower A ha).symm)
          yy xx le_rfl (le_of_eq (add_zero (y S)).symm)
  · intro h S hs hk
    exact IsGLB.unique (reads_congr (v := v)
      (fun A hA => h A ((card_le_card hA).trans hk)) (hx S hs hk)) (hy S hs hk)

end DegreeInvariants.Restriction

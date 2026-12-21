module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Counting exceptional integer scales

If a p² + b = D y² and p lies in one multiplicative interval [X,2X),
the ratios y/p are strictly decreasing. Cross products with the first
solution are distinct integers in a small range. No estimate for a
Pell equation is imported.
-/

@[expose] public section
namespace DegreeInvariants.Windows
open Finset

variable {a b D p q y z u c X n : ℕ}

theorem cross_pos (hb : 0 < b) (hpq : p < q)
    (hy : a*p^2 + b = D*y^2) (hz : a*q^2 + b = D*z^2) :
    z*p < y*q := by
  have h := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hpq (by decide : 2 ≠ 0)) hb
  have he : D*(z*p)^2 < D*(y*q)^2 := by
    rw [mul_pow,mul_pow,← mul_assoc,← mul_assoc,← hy,← hz]
    linarith
  by_contra! hle
  exact he.not_ge (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle _))

private theorem numerator (ha : 0 < a) (hu : u^2 ≤ D)
    (hz : a*q^2 + b = D*z^2) : u*q ≤ D*z := by
  by_contra! hl
  have lt := Nat.pow_lt_pow_left hl (by decide : 2 ≠ 0)
  have hq : q^2 ≤ D*z^2 := calc
    _ ≤ a*q^2 := Nat.le_mul_of_pos_left _ ha
    _ ≤ _ := hz ▸ Nat.le_add_right _ _
  apply lt.not_ge
  calc
    _ = u^2 * q^2 := mul_pow _ _ _
    _ ≤ D * (D*z^2) := Nat.mul_le_mul hu hq
    _ = _ := by ring

/-- For any u² ≤ D, the determinant is less than any c with b ≤ u c. -/
theorem cross_bound (ha : 0 < a) (hb : 0 < b) (hu : u^2 ≤ D)
    (hc : b ≤ u*c) (hpq : q < 2*p) (hq : 0 < q)
    (hy : a*p^2 + b = D*y^2) (hz : a*q^2 + b = D*z^2) :
    y*q - z*p < c := by
  by_contra! h
  have cpos : 0 < c := Nat.pos_of_ne_zero (by intro e; simp [e] at hc; omega)
  have hle : z*p+c ≤ y*q := by omega
  have large : (a*q^2+b)*p^2 + 2*b*p*q ≤ (a*p^2+b)*q^2 := calc
    _ ≤ D*(z*p)^2 + 2*(u*c)*p*q := by
      rw [hz,mul_pow z,← mul_assoc D]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ hc))) _
    _ ≤ D*(z*p)^2 + 2*(D*z)*p*c := by
      have he := Nat.mul_le_mul_right (2*p*c) (numerator ha hu hz)
      linarith
    _ ≤ D*(z*p+c)^2 := by nlinarith [Nat.zero_le (D*c^2)]
    _ ≤ D*(y*q)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle _)
    _ = _ := by rw [hy,mul_pow,← mul_assoc]
  have hlt := Nat.mul_lt_mul_of_pos_right hpq (Nat.mul_pos hb hq)
  linarith [Nat.zero_le (b*p^2)]

theorem window (T : Finset ℕ) (ha : 0 < a) (hb : 0 < b)
    (hu : u^2 ≤ D) (hc : b ≤ u*c) (hX : 0 < X)
    (hT : ∀ p ∈ T, X ≤ p ∧ p < 2*X ∧ ∃ y, a*p^2 + b = D*y^2) :
    T.card ≤ c := by
  classical
  rcases T.eq_empty_or_nonempty with ht|ht
  · simp [ht]
  let p := T.min' ht
  have hp : p ∈ T := min'_mem _ _
  have hp' := (hT p hp).1
  have hmin (j : ℕ) (hj : j ∈ T) : p ≤ j := min'_le _ _ hj
  have ex (j : ℕ) : ∃ y, j ∈ T → a*j^2 + b = D*y^2 := by
    by_cases hj : j ∈ T
    · obtain ⟨y,hy⟩ := (hT j hj).2.2
      exact ⟨y,fun _ => hy⟩
    · exact ⟨0,fun h => False.elim (hj h)⟩
  obtain ⟨Y,hY⟩ := Classical.axiomOfChoice ex
  let f := fun j => Y p*j - Y j*p
  have add (j : ℕ) (hj : j ∈ T) : f j + Y j*p = Y p*j := by
    apply Nat.sub_add_cancel
    rcases (hmin j hj).eq_or_lt with e|e
    · rw [e]
    exact (cross_pos hb e (hY p hp) (hY j hj)).le
  have strict (i : ℕ) (hi : i ∈ T) (j : ℕ) (hj : j ∈ T) (hij : i < j) :
      f i < f j := by
    have hcross := Nat.mul_lt_mul_of_pos_right
      (cross_pos hb hij (hY i hi) (hY j hj)) (show 0 < p by omega)
    have ei := congrArg (fun x => x * j) (add i hi)
    have ej := congrArg (fun x => x * i) (add j hj)
    by_contra! hle
    have hle' := Nat.mul_le_mul hle hij.le
    linarith
  rw [← card_range c]
  apply card_le_card_of_injOn f
  · intro j hj
    have h := hT j hj
    exact mem_range.mpr (cross_bound ha hb hu hc (by omega) (by omega) (hY p hp) (hY j hj))
  · intro i hi j hj e
    rcases lt_trichotomy i j with h|h|h
    · exact ((strict i hi j hj h).ne e).elim
    · exact h
    · exact ((strict j hj i hi h).ne e.symm).elim

/-- A sufficient exclusion test for an integer scale. The witnesses need
not be prime or squarefree. -/
def Exceptional (n p : ℕ) : Prop :=
  ∃ a ∈ Icc 1 n, ∃ b ∈ Icc 1 n, ∃ D ∈ Icc 1 (n^4), ∃ y : ℕ, a*p^2 + b = D*y^2

open Classical in
noncomputable def solutions (X a b D : ℕ) : Finset ℕ :=
  (Ico X (2*X)).filter (fun p => ∃ y, a*p^2 + b = D*y^2)

theorem card_solutions (ha : 0 < a) (hb : 0 < b)
    (hu : u^2 ≤ D) (hc : b ≤ u*c) (hX : 0 < X) :
    (solutions X a b D).card ≤ c := by
  classical
  apply window _ ha hb hu hc hX
  intro p hp
  obtain ⟨hp,hy⟩ := mem_filter.mp hp
  exact ⟨(mem_Ico.mp hp).1,(mem_Ico.mp hp).2,hy⟩

noncomputable def cover (n X a b : ℕ) : Finset ℕ :=
  ((Icc 1 (n^2)).biUnion (solutions X a b)) ∪
    ((Ico (n^2) (n^4+1)).biUnion (solutions X a b))

theorem card_cover (ha : 0 < a) (hb : 0 < b) (hbn : b ≤ n) (hX : 0 < X) :
    (cover n X a b).card ≤ 2*n^4 := by
  have small := card_biUnion_le_card_mul (Icc 1 (n^2)) (solutions X a b) n
    (fun D hD => card_solutions ha hb (u := 1) (by simpa using (mem_Icc.mp hD).1)
      (by simpa using hbn) hX)
  have large := card_biUnion_le_card_mul (Ico (n^2) (n^4+1)) (solutions X a b) 1
    (fun D hD => card_solutions ha hb (u := n) (mem_Ico.mp hD).1 (by simpa using hbn) hX)
  have hp : 0 < n^2 := pow_pos (hb.trans_le hbn) _
  have h34 : n^3 ≤ n^4 := Nat.pow_le_pow_right (hb.trans_le hbn) (by decide)
  rw [Nat.card_Icc, Nat.add_sub_cancel,← pow_succ, show 2+1 = (3:ℕ) from rfl] at small
  rw [Nat.card_Ico, mul_one] at large
  exact (card_union_le _ _).trans (by omega)

noncomputable def bad (n X : ℕ) : Finset ℕ :=
  (Icc 1 n).biUnion fun a => (Icc 1 n).biUnion fun b => cover n X a b

theorem mem_bad (hp : p ∈ Ico X (2*X)) (he : Exceptional n p) : p ∈ bad n X := by
  classical
  obtain ⟨a,ha,b,hb,D,hd,y,hy⟩ := he
  refine mem_biUnion.mpr ⟨a,ha,mem_biUnion.mpr ⟨b,hb,?_⟩⟩
  have h : p ∈ solutions X a b D := mem_filter.mpr ⟨hp,y,hy⟩
  obtain ⟨hd1,hd2⟩ := mem_Icc.mp hd
  by_cases hD : D ≤ n^2
  · exact mem_union_left _ (mem_biUnion.mpr ⟨D,mem_Icc.mpr ⟨hd1,hD⟩,h⟩)
  exact mem_union_right _ (mem_biUnion.mpr ⟨D,mem_Ico.mpr ⟨by omega,by omega⟩,h⟩)

theorem card_bad (n : ℕ) (hX : 0 < X) : (bad n X).card ≤ 2*n^6 := by
  have e : (Icc 1 n).card = n := by simp [Nat.card_Icc]
  have hb := card_biUnion_le_card_mul (Icc 1 n)
    (fun a => (Icc 1 n).biUnion fun b => cover n X a b) ((Icc 1 n).card * (2*n^4))
    (fun a ha => card_biUnion_le_card_mul (Icc 1 n) (cover n X a) _
      (fun b hb => card_cover (mem_Icc.mp ha).1 (mem_Icc.mp hb).1 (mem_Icc.mp hb).2 hX))
  rw [e] at hb
  exact hb.trans_eq (by ring)

noncomputable def excluded (n k : ℕ) : Finset ℕ :=
  (range (n+1)) ∪ (range (k+1)).biUnion (fun i => bad n (2^i))

theorem mem_excluded {k : ℕ} (hp : p ≤ 2^k) (he : p ≤ n ∨ Exceptional n p) :
    p ∈ excluded n k := by
  by_cases hn : p ≤ n
  · exact mem_union_left _ (mem_range.mpr (by omega))
  obtain ⟨i,hi,hi'⟩ : ∃ i ≤ k, 2^i ≤ p ∧ p < 2*2^i := by
    clear he
    induction k with
    | zero =>
      simp only [pow_zero] at hp
      exact ⟨0,le_rfl,by norm_num; omega⟩
    | succ k ih =>
      by_cases h : p ≤ 2^k
      · obtain ⟨i,hi,h'⟩ := ih h
        exact ⟨i,hi.trans (Nat.le_succ _),h'⟩
      by_cases h' : p = 2^(k+1)
      · exact ⟨k+1,le_rfl,h'.ge,by omega⟩
      exact ⟨k,Nat.le_succ _,by omega,by rw [← pow_succ']; omega⟩
  exact mem_union_right _ (mem_biUnion.mpr
    ⟨i,mem_range.mpr (by omega),mem_bad (mem_Ico.mpr hi') (he.resolve_left hn)⟩)

theorem card_excluded (n k : ℕ) :
    (excluded n k).card ≤ n+1 + (k+1)*(2*n^6) := by
  have he := card_biUnion_le_card_mul (range (k+1)) (fun i => bad n (2^i))
    (2*n^6) (fun _ _ => card_bad n (by positivity))
  rw [card_range] at he
  exact (card_union_le _ _).trans (Nat.add_le_add (card_range _).le he)

end DegreeInvariants.Windows

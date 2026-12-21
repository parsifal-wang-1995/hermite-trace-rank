module

public import DegreeInvariants.Uncrossing
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# Principal bases from a submodular table

Select a subset of minimum average rank, contract it, and repeat.
A vector is principal if it is feasible and each of its sublevel
sets is tight. We prove existence by finite induction and uniqueness
by comparison of sublevel sets.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Principal
open Finset Prices

variable {J : Type*} [DecidableEq J]

def Feasible (r : Finset J → ℝ) (S : Finset J) (x : J → ℝ) : Prop :=
  ∀ T ⊆ S, ∑ i ∈ T, x i ≤ r T

def low (S : Finset J) (x : J → ℝ) (c : ℝ) := S.filter fun i => x i ≤ c

structure Base (r : Finset J → ℝ) (S : Finset J) (x : J → ℝ) : Prop where
  feasible : Feasible r S x
  tight : ∀ c, ∑ i ∈ low S x c, x i = r (low S x c)

def contract (r : Finset J → ℝ) (A : Finset J) (B : Finset J) := r (A ∪ B) - r A

variable {r : Finset J → ℝ} {S A : Finset J} {x y : J → ℝ}

theorem contract_submodular (h : Diminishing r) (A : Finset J) :
    Diminishing (contract r A) := by
  intro B C
  have hu : A ∪ (B ∪ C) = (A ∪ B) ∪ (A ∪ C) := by ext; simp; tauto
  have hi : A ∪ (B ∩ C) = (A ∪ B) ∩ (A ∪ C) := by ext; simp; tauto
  change contract r A (B ∪ C) + contract r A (B ∩ C) ≤ _
  unfold contract
  rw [hu,hi]
  have he : r ((A ∪ B) ∪ (A ∪ C)) + r ((A ∪ B) ∩ (A ∪ C)) ≤
      r (A ∪ B) + r (A ∪ C) := h _ _
  linarith

omit [DecidableEq J] in
theorem Base.full (hx : Base r S x) : ∑ i ∈ S, x i = r S := by
  rcases S.eq_empty_or_nonempty with h|h
  · simpa [low,h] using hx.tight 0
  obtain ⟨i, _, hi⟩ := exists_max_image S x h
  have he : low S x (x i) = S := filter_true_of_mem hi
  simpa only [he] using hx.tight (x i)

omit [DecidableEq J] in
theorem Base.lower (hx : Base r S x) {c : ℝ}
    (b : ∀ T ⊆ S, (T.card : ℝ) * c ≤ r T) (i : J) (hi : i ∈ S) :
    c ≤ x i := by
  let T := low S x (x i)
  have ht : T.Nonempty := ⟨i, mem_filter.mpr ⟨hi,le_rfl⟩⟩
  have hc : (0 : ℝ) < T.card := Nat.cast_pos.mpr (card_pos.mpr ht)
  apply le_of_mul_le_mul_left _ hc
  calc
    (T.card : ℝ) * c ≤ r T := b T (filter_subset _ _)
    _ = ∑ j ∈ T, x j := (hx.tight (x i)).symm
    _ ≤ ∑ _j ∈ T, x i := sum_le_sum fun j hj => (mem_filter.mp hj).2
    _ = _ := by simp [nsmul_eq_mul]

omit [DecidableEq J] in
theorem Base.upper (hx : Base r S x) (i : J) (hi : i ∈ S) : x i ≤ r {i} := by
  simpa using hx.feasible {i} (singleton_subset_iff.mpr hi)

omit [DecidableEq J] in
theorem minimum (r : Finset J → ℝ) (h₀ : r ∅ = 0) (hs : S.Nonempty) :
    ∃ A ⊆ S, A.Nonempty ∧ ∃ c : ℝ, r A = (A.card : ℝ)*c ∧
      ∀ B ⊆ S, (B.card : ℝ)*c ≤ r B := by
  classical
  let U := S.powerset.filter Finset.Nonempty
  have hu : U.Nonempty := ⟨S, mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,hs⟩⟩
  obtain ⟨A,hA,ha⟩ := exists_min_image U (fun A => r A / A.card) hu
  obtain ⟨haS,hne⟩ := mem_filter.mp hA
  refine ⟨A,mem_powerset.mp haS,hne,r A / A.card,?_,?_⟩
  · exact (mul_div_cancel₀ _ (ne_of_gt (Nat.cast_pos.mpr (card_pos.mpr hne) :
        (0:ℝ) < A.card))).symm
  · intro B hb
    rcases B.eq_empty_or_nonempty with h|h
    · simp [h,h₀]
    have hh := ha B (mem_filter.mpr ⟨mem_powerset.mpr hb,h⟩)
    rw [mul_comm]
    exact (le_div_iff₀ (Nat.cast_pos.mpr (card_pos.mpr h))).mp hh

def glue (A : Finset J) (c : ℝ) (x : J → ℝ) (i : J) : ℝ := if i ∈ A then c else x i

theorem glue_sum (A B : Finset J) (c : ℝ) (x : J → ℝ) :
    ∑ i ∈ B, glue A c x i = (∑ i ∈ B \ A, x i) + ((A ∩ B).card : ℝ) * c := by
  have hu : (B \ A) ∪ (A ∩ B) = B := by rw [inter_comm A B,sdiff_union_inter]
  have hd : Disjoint (B \ A) (A ∩ B) := sdiff_disjoint.mono_right inter_subset_left
  calc
    _ = ∑ i ∈ (B \ A) ∪ (A ∩ B), glue A c x i := by rw [hu]
    _ = _ := by
      rw [sum_union hd]
      congr 1
      · exact sum_congr rfl fun i hi => ite_eq_right (mem_sdiff.mp hi).2
      · rw [← nsmul_eq_mul, ← sum_const]
        exact sum_congr rfl fun i hi => ite_eq_left (mem_inter.mp hi).1

/-- One step of the minimum-density construction. -/
theorem glue_base (h₀ : r ∅ = 0) (h : Diminishing r) (ha : A ⊆ S)
    {c : ℝ} (he : r A = (A.card : ℝ)*c)
    (hm : ∀ B ⊆ S, (B.card : ℝ)*c ≤ r B) (hx : Base (contract r A) (S \ A) x) :
    Base r S (glue A c x) := by
  have lower (i : J) (hi : i ∈ S \ A) : c ≤ x i := by
    refine hx.lower ?_ i hi
    intro B hb
    have hd : Disjoint A B := disjoint_sdiff.mono_right hb
    have hh := hm (A ∪ B) (union_subset ha (hb.trans sdiff_subset))
    rw [card_union_of_disjoint hd,Nat.cast_add] at hh
    unfold contract
    linarith
  constructor
  · intro B hb
    rw [glue_sum]
    have hf := hx.feasible (B \ A) (fun i hi => mem_sdiff.mpr
      ⟨hb (mem_sdiff.mp hi).1, (mem_sdiff.mp hi).2⟩)
    have hu : A ∪ (B \ A) = A ∪ B := by ext; simp
    unfold contract at hf
    rw [hu] at hf
    have hmod : r (A ∪ B) + r (A ∩ B) ≤ r A + r B := h _ _
    linarith [hm (A ∩ B) (inter_subset_left.trans ha)]
  · intro z
    by_cases hz : c ≤ z
    · let T := low (S \ A) x z
      have hd : Disjoint A T := disjoint_sdiff.mono_right (filter_subset _ _)
      have heq : low S (glue A c x) z = A ∪ T := by
        ext i
        simp only [low,T,mem_filter,mem_union,mem_sdiff]
        by_cases hi : i ∈ A
        · simp [glue,hi,ha hi,hz]
        · simp [glue,hi]
      rw [heq,sum_union hd]
      have ht : ∑ i ∈ T, glue A c x i = ∑ i ∈ T, x i :=
        sum_congr rfl fun i hi => ite_eq_right (mem_sdiff.mp (mem_filter.mp hi).1).2
      have hai : ∑ i ∈ A, glue A c x i = ∑ _i ∈ A, c :=
        sum_congr rfl fun i hi => ite_eq_left hi
      rw [ht,hai,sum_const,nsmul_eq_mul,← he]
      have hxt : ∑ i ∈ T, x i = r (A ∪ T) - r A := hx.tight z
      linarith
    · have hem : low S (glue A c x) z = ∅ := by
        apply eq_empty_of_forall_notMem
        intro i hi
        obtain ⟨hS,hz'⟩ := mem_filter.mp hi
        apply hz
        refine le_trans ?_ hz'
        unfold glue
        split
        · exact le_rfl
        · rename_i hn
          exact lower i (mem_sdiff.mpr ⟨hS,hn⟩)
      rw [hem,sum_empty,h₀]

theorem exists_base (S : Finset J) (r : Finset J → ℝ) (h₀ : r ∅ = 0)
    (h : Diminishing r) : ∃ x, Base r S x := by
  induction S using Finset.strongInductionOn generalizing r with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with hs|hs
    · subst S
      exact ⟨0, fun T hT => by simp [subset_empty.mp hT,h₀],
        fun c => by simp [low,h₀]⟩
    obtain ⟨A,ha,hne,c,he,hm⟩ := minimum r h₀ hs
    obtain ⟨x,hx⟩ := ih _ (sdiff_ssubset ha hne) (contract r A)
      (by simp [contract]) (contract_submodular h A)
    exact ⟨_, glue_base h₀ h ha he hm hx⟩

/-- For each threshold, the sublevel set is forced. -/
theorem Base.low_subset (hx : Base r S x) (hy : Base r S y)
    (h : Diminishing r) (c : ℝ) : low S y c ⊆ low S x c := by
  let A := low S x c
  let B := low S y c
  have ha : A ⊆ S := filter_subset _ _
  have hb : B ⊆ S := filter_subset _ _
  have he : r (A ∪ B) + r (A ∩ B) ≤ r A + r B := h _ _
  have hr : ∑ i ∈ B \ A, x i ≤ ∑ i ∈ B \ A, y i := by
    have hs := sum_sdiff (f := x) (Finset.subset_union_left (s₁ := A) (s₂ := B))
    rw [union_sdiff_left] at hs
    have ht := sum_sdiff (f := y) (Finset.inter_subset_right (s₁ := A) (s₂ := B))
    rw [sdiff_inter_self_right] at ht
    have ha' : ∑ i ∈ A, x i = r A := hx.tight c
    have hb' : ∑ i ∈ B, y i = r B := hy.tight c
    linarith [hx.feasible _ (union_subset ha hb), hy.feasible _ (inter_subset_right.trans hb :
      A ∩ B ⊆ S)]
  intro i hi
  by_contra ni
  apply not_lt_of_ge hr
  refine sum_lt_sum_of_nonempty (show (B \ A).Nonempty from
    ⟨i,mem_sdiff.mpr ⟨hi,ni⟩⟩) ?_
  intro j hj
  obtain ⟨hjB,hjA⟩ := mem_sdiff.mp hj
  exact ((mem_filter.mp hjB).2).trans_lt (lt_of_not_ge fun h' =>
    hjA (mem_filter.mpr ⟨hb hjB,h'⟩))

theorem Base.unique (hx : Base r S x) (hy : Base r S y)
    (h : Diminishing r) (i : J) (hi : i ∈ S) : x i = y i :=
  le_antisymm (mem_filter.mp (hx.low_subset hy h (y i) (mem_filter.mpr ⟨hi,le_rfl⟩))).2
    (mem_filter.mp (hy.low_subset hx h (x i) (mem_filter.mpr ⟨hi,le_rfl⟩))).2

omit [DecidableEq J] in
theorem Base.restrict_low (hx : Base r S x) (z : ℝ) : Base r (low S x z) x := by
  refine ⟨fun A hA => hx.feasible A (hA.trans (filter_subset _ _)), ?_⟩
  intro c
  have he : low (low S x z) x c = low S x (min z c) := by
    ext i
    simp [low, and_assoc]
  rw [he]
  exact hx.tight _

omit [DecidableEq J] in
theorem Base.restrict_lt (hx : Base r S x) (z : ℝ) : Base r (S.filter fun i => x i < z) x := by
  let T := S.filter fun i => x i < z
  change Base r T x
  rcases T.eq_empty_or_nonempty with ht|ht
  · have he : T = low S x (z-1) := by
      rw [ht,eq_comm]
      apply filter_eq_empty_iff.mpr
      intro i hi hi'
      have : i ∈ T := mem_filter.mpr ⟨hi,by linarith⟩
      simp [ht] at this
    exact he.symm ▸ hx.restrict_low (z-1)
  obtain ⟨j,hj,hm⟩ := exists_max_image T x ht
  have he : T = low S x (x j) := by
    ext i
    constructor
    · intro hi
      exact mem_filter.mpr ⟨(mem_filter.mp hi).1, hm i hi⟩
    · intro hi
      obtain ⟨hi,hle⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨hi,hle.trans_lt (mem_filter.mp hj).2⟩
  exact he.symm ▸ hx.restrict_low (x j)

omit [DecidableEq J] in
/-- Finite summation by parts, with ties. Every nonnegative weight
decreasing in the principal coordinate is maximized at the principal base. -/
theorem Base.support (hx : Base r S x) (hy : Feasible r S y)
    (d : J → ℝ) (hn : ∀ i ∈ S, 0 ≤ d i)
    (hd : ∀ i ∈ S, ∀ j ∈ S, x i ≤ x j → d j ≤ d i) :
    ∑ i ∈ S, d i * y i ≤ ∑ i ∈ S, d i * x i := by
  classical
  induction S using Finset.strongInductionOn generalizing d with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with hs|hs
    · simp [hs]
    obtain ⟨j,hj,hm⟩ := exists_max_image S x hs
    let T := S.filter fun i => x i < x j
    have ht : T ⊆ S := filter_subset _ _
    have hts : T ⊂ S := (Finset.ssubset_iff_of_subset ht).mpr
      ⟨j,hj,fun h => (lt_irrefl _ (mem_filter.mp h).2)⟩
    let d' := fun i => d i - d j
    have step := ih T hts (hx.restrict_lt _) (fun A hA => hy A (hA.trans ht)) d'
      (fun i hi => sub_nonneg.mpr (hd i (ht hi) j hj (hm i (ht hi))))
      (fun i hi k hk hik => sub_le_sub_right (hd i (ht hi) k (ht hk) hik) _)
    have decomp (f : J → ℝ) :
        ∑ i ∈ T, d' i * f i = (∑ i ∈ S, d i * f i) - d j * ∑ i ∈ S, f i := by
      have eq : ∑ i ∈ T, d' i * f i = ∑ i ∈ S, d' i * f i := by
        refine sum_subset ht ?_
        intro i hi hn'
        have hle : x j ≤ x i := le_of_not_gt (fun h => hn' (mem_filter.mpr ⟨hi,h⟩))
        have he := le_antisymm (hd j hj i hi hle) (hd i hi j hj (hm i hi))
        simp [d', he]
      rw [eq]
      simp [d',sub_mul,sum_sub_distrib,mul_sum]
    rw [decomp y,decomp x] at step
    have full : ∑ i ∈ S, y i ≤ ∑ i ∈ S, x i :=
      (hy S Subset.rfl).trans_eq hx.full.symm
    linarith [mul_le_mul_of_nonneg_left full (hn j hj)]

end DegreeInvariants.Principal

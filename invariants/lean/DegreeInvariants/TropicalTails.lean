module

public import DegreeInvariants.ExactPrice
public import DegreeInvariants.DenominatorRank

/-!
# Logarithmic tails from the actual minor maxima

At scale (log q)/2 use the gauge q^(-v) on an integral matrix.
The tropical maximum is the inverse of the probability of vanishing
to common precision h. Its value is a power of q. The exponent has
eventually constant increments equal to the maximal size of a
nonzero minor. These statements include zero columns and dependence.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.RandomModulus
open Finset Restriction

variable {q : ℕ} {J : Type*} {w v : Finset J → ℝ} {S : Finset J}

structure Discrete (q : ℕ) (w : Finset J → ℝ) : Prop extends Valid w where
  pow : ∀ A, w A ≠ 0 → ∃ n : ℕ, w A * (q:ℝ)^n = 1

def index (q : ℕ) (w : Finset J → ℝ) (S : Finset J) (h : ℕ) : ℝ :=
  S.powerset.sup' (powerset_nonempty _) (fun A ↦ w A * (q:ℝ)^(h*A.card))

def TopSet (w : Finset J → ℝ) (S B : Finset J) : Prop :=
  B ⊆ S ∧ 0 < w B ∧ ∀ A ⊆ S, 0 < w A → A.card ≤ B.card

theorem trial_le (q : ℕ) (w : Finset J → ℝ) (h : ℕ)
    {A : Finset J} (ha : A ⊆ S) :
    w A * (q:ℝ)^(h*A.card) ≤ index q w S h :=
  le_sup' (fun T ↦ w T * (q:ℝ)^(h*T.card)) (mem_powerset.mpr ha)

theorem index_ge (hw : Valid w) (q h : ℕ) (S : Finset J) : 1 ≤ index q w S h := by
  simpa [hw.empty] using trial_le q w h (empty_subset S)

theorem index_eq (q : ℕ) (w : Finset J → ℝ) (S : Finset J) (h : ℕ) :
    ∃ A ⊆ S, index q w S h = w A * (q:ℝ)^(h*A.card) := by
  obtain ⟨A,ha,he⟩ := exists_mem_eq_sup' (powerset_nonempty S)
    (fun T ↦ w T * (q:ℝ)^(h*T.card))
  exact ⟨A,mem_powerset.mp ha,he⟩

theorem bounded (hw : Valid w) (A : Finset J) : w A ≤ 1 :=
  (hw.anti (empty_subset A)).trans_eq hw.empty

theorem index_zero (hw : Valid w) (q : ℕ) (S : Finset J) : index q w S 0 = 1 := by
  apply le_antisymm _ (index_ge hw _ _ _)
  obtain ⟨A,_,he⟩ := index_eq q w S 0
  simpa [he] using bounded hw A

theorem index_pow (hq : 2 ≤ q) (hw : Discrete q w) (S : Finset J) (h : ℕ) :
    ∃ j : ℕ, index q w S h = (q:ℝ)^j := by
  have ht : (1:ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  obtain ⟨A,_,he⟩ := index_eq q w S h
  have hl := index_ge hw.toValid q h S
  rw [he] at hl
  obtain ⟨d,hd⟩ := hw.pow A (fun h0 ↦ by rw [h0,zero_mul] at hl; linarith)
  have hh : d ≤ h*A.card := by
    by_contra! h'
    exact (mul_lt_mul_of_pos_left (pow_lt_pow_right₀ ht h')
      (lt_of_le_of_ne (hw.nonneg A) (by rintro hzero; rw [← hzero,zero_mul] at hl; linarith))).not_ge
      (hd.trans_le hl)
  refine ⟨h*A.card - d,?_⟩
  rw [he,← Nat.add_sub_of_le hh,pow_add,← mul_assoc,hd,one_mul,Nat.add_sub_cancel_left]

theorem index_mono (hq : 2 ≤ q) (hw : Valid w) (S : Finset J) :
    Monotone (index q w S) := by
  intro h k hk
  obtain ⟨A,ha,he⟩ := index_eq q w S h
  rw [he]
  refine le_trans ?_ (trial_le q w k ha)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀
    (by exact_mod_cast (show 1 ≤ q by omega)) (Nat.mul_le_mul_right _ hk)) (hw.nonneg A)

theorem wins (hq : 2 ≤ q) (hw : Valid w) {A B : Finset J} {n h : ℕ}
    (hb : (1:ℝ) ≤ w B * (q:ℝ)^n) (hn : n ≤ h) (ha : A.card < B.card) :
    w A * (q:ℝ)^(h*A.card) ≤ w B * (q:ℝ)^(h*B.card) := by
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hle : n + h*A.card ≤ h*B.card := by
    have haux := Nat.mul_le_mul_left h (show A.card+1 ≤ B.card from ha)
    rw [Nat.mul_add,Nat.mul_one] at haux
    omega
  calc
    _ ≤ (w B * (q:ℝ)^n) * (q:ℝ)^(h*A.card) :=
      mul_le_mul_of_nonneg_right ((bounded hw A).trans hb) (by positivity)
    _ = w B * (q:ℝ)^(n+h*A.card) := by rw [mul_assoc,← pow_add]
    _ ≤ w B * (q:ℝ)^(h*B.card) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq' hle) (hw.nonneg B)

theorem exists_top (hw : Valid w) (S : Finset J) :
    ∃ B, TopSet w S B ∧ ∀ A ⊆ S, A.card = B.card → w A ≤ w B := by
  classical
  let T := S.powerset.filter fun A ↦ 0 < w A
  have ht : T.Nonempty := ⟨∅,by simp [T,hw.empty]⟩
  obtain ⟨C,hc,hc'⟩ := T.exists_max_image card ht
  let L := S.powerset.filter fun A ↦ A.card = C.card
  have hL : L.Nonempty := ⟨C,mem_filter.mpr ⟨(mem_filter.mp hc).1,rfl⟩⟩
  obtain ⟨B,hb,hb'⟩ := L.exists_max_image w hL
  obtain ⟨hB,hBC⟩ := mem_filter.mp hb
  have hp := (mem_filter.mp hc).2.trans_le
    (hb' C (mem_filter.mpr ⟨(mem_filter.mp hc).1,rfl⟩))
  refine ⟨B,⟨mem_powerset.mp hB,hp,fun A ha h ↦ ?_⟩,fun A ha he ↦ ?_⟩
  · rw [hBC]
    exact hc' A (mem_filter.mpr ⟨mem_powerset.mpr ha,h⟩)
  exact hb' A (mem_filter.mpr ⟨mem_powerset.mpr ha,he.trans hBC⟩)

theorem final_index (hq : 2 ≤ q) (hw : Discrete q w) (S : Finset J) :
    ∃ B n, TopSet w S B ∧ ∀ h : ℕ, n ≤ h →
      index q w S h = w B * (q:ℝ)^(h*B.card) := by
  obtain ⟨B,hb,hs⟩ := exists_top hw.toValid S
  obtain ⟨n,hn⟩ := hw.pow B hb.2.1.ne'
  refine ⟨B,n,hb,fun h hh ↦ le_antisymm ?_ (trial_le q w h hb.1)⟩
  obtain ⟨A,ha,he⟩ := index_eq q w S h
  rw [he]
  by_cases h0 : w A = 0
  · rw [h0,zero_mul]
    exact mul_nonneg hb.2.1.le (by positivity)
  rcases (hb.2.2 A ha (lt_of_le_of_ne (hw.nonneg _) (Ne.symm h0))).eq_or_lt with he'|hlt
  · rw [he']
    exact mul_le_mul_of_nonneg_right (hs A ha he') (by positivity)
  exact wins hq hw.toValid hn.ge hh hlt

end DegreeInvariants.RandomModulus

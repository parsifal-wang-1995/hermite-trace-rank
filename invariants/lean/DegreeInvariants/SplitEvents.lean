module

public import DegreeInvariants.PairProfiles
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Detection of the last shared truncation of two cyclic orbits

The geometric input is the balanced cost formula before N new
classes are exhausted, together with a strict excess at N. The
test compares two consecutive-order differences. A common new term
raises the second of them, while a split leaves it unchanged.
-/

@[expose] public section
namespace DegreeInvariants.PairProfiles
open Finset

def floors (m : ℕ → ℕ) (t k : ℕ) := ∑ h ∈ range t, k / m h

def jump (a : ℕ → ℕ) (k : ℕ) := a k - a (k-1)

theorem jump_formula (m : ℕ → ℕ) (t k : ℕ) :
    floors m t (k+1) =
    floors m t k + ∑ h ∈ range t, if m h ∣ k+1 then 1 else 0 := by
  simp only [floors,Nat.succ_div,sum_add_distrib]

theorem multiple {m : ℕ → ℕ} {t k : ℕ} (hk : 0 < k) (h : ∀ i < t, m i ∣ k) :
    floors m t k = floors m t (k-1)+t := by
  cases k with
  | zero => omega
  | succ j =>
    have he : (∑ i ∈ range t, if m i ∣ j+1 then 1 else 0) = t := by
      rw [sum_congr (g := fun _ ↦ 1) rfl
        (fun i hi ↦ ite_eq_left (h i (mem_range.mp hi)))]
      simp
    rw [jump_formula,he,Nat.add_sub_cancel]

/-- m counts common classes at the old precisions, N is the joint
number after the event and k is the predicted count without a split. -/
structure Event (a : ℕ → ℕ) (g t k N : ℕ) : Prop where
  start : 0 < g
  grows : g < N
  covers : g ∣ k
  bound : g ≤ k ∧ k ≤ N
  balanced : ∃ m : ℕ → ℕ, (∀ i < t, m i ∣ g) ∧
    (∀ j < N, a j = floors m t j) ∧ (k = N → floors m t N < a N)

variable {a : ℕ → ℕ} {g t k N : ℕ}

theorem Event.test (h : Event a g t k N) :
    jump a g = t ∧ (jump a k = t ↔ k < N) ∧ (t < jump a k ↔ k = N) := by
  obtain ⟨m,hm,ha,hb⟩ := h.balanced
  have hp := h.start
  have hg := h.grows
  obtain ⟨h₁,h₂⟩ := h.bound
  have ht := multiple hp hm
  have hu := multiple (hp.trans_le h₁) (fun i hi ↦ (hm i hi).trans h.covers)
  unfold jump
  rw [ha g hg,ha (g-1) (by omega),ht,ha (k-1) (by omega)]
  rcases h₂.eq_or_lt with eq|lt
  · have := hb eq
    subst k
    omega
  rw [ha _ lt,hu]
  omega

def probe (a : ℕ → ℕ) (L g : ℕ) := g * (L / Nat.gcd L (g * jump a g))

/-- The entries of the decoded trace are (old number of classes,
last precision with that number of classes). -/
inductive Trace (a : ℕ → ℕ) (L : ℕ) : ℕ → List (ℕ × ℕ) → Prop
  | last {g t N : ℕ} (h : Event a g t (probe a L g) N) (split : probe a L g < N) :
      Trace a L g [(g,t)]
  | more {g t N : ℕ} {rest : List (ℕ × ℕ)} (h : Event a g t (probe a L g) N) (shared : probe a L g = N)
      (tail : Trace a L N rest) : Trace a L g ((g,t)::rest)

theorem Trace.unique {L : ℕ} {P Q : List (ℕ × ℕ)}
    (hp : Trace a L g P) (hq : Trace a L g Q) : P = Q := by
  induction hp generalizing Q with
  | last h hs =>
    cases hq with
    | last h' _ => rw [← h.test.1,← h'.test.1]
    | more h' he _ =>
      have h₁ := h.test.2.1.mpr hs
      have h₂ := h'.test.2.2.mpr he
      have := h.test.1
      have := h'.test.1
      omega
  | more h he _ ih =>
    cases hq with
    | last h' hs =>
      have h₁ := h'.test.2.1.mpr hs
      have h₂ := h.test.2.2.mpr he
      have := h.test.1
      have := h'.test.1
      omega
    | more h' he' tail =>
      rw [← h.test.1,← h'.test.1]
      rw [← he',he] at tail
      rw [ih tail]

end DegreeInvariants.PairProfiles

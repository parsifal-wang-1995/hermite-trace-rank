module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Sets
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# The middle levels of the labelled restriction hierarchy

The input is the complementary-minor identity for a trace-dual
order. All entries are integer lengths. In a complete intersection
the labelled charges are the orders of the Jacobian determinant.
-/

@[expose] public section
namespace DegreeInvariants.Conductor
open Finset

variable {E : Type*} [Fintype E] [DecidableEq E]

structure Reciprocal (f : Finset E → ℤ) (b : E → ℤ) : Prop where
  empty : f ∅ = 0
  dual : ∀ S, f S + f univ = f Sᶜ + ∑ i ∈ S, b i

def Agree (f g : Finset E → ℤ) (k : ℕ) :=
    ∀ S : Finset E, S.card ≤ k → f S = g S

variable {f g : Finset E → ℤ} {b c : E → ℤ}

theorem Reciprocal.total (h : Reciprocal f b) : 2*f univ = ∑ i, b i := by
  simpa only [compl_univ,h.empty,zero_add,two_mul] using h.dual univ

theorem Reciprocal.half (hf : Reciprocal f b) (hg : Reciprocal g b)
    (h : Agree f g (Fintype.card E / 2)) : f = g := by
  have hu : f univ = g univ := by linarith [hf.total,hg.total]
  funext S
  by_cases small : S.card ≤ Fintype.card E / 2
  · exact h S small
  have hc := h Sᶜ (by rw [card_compl];omega)
  linarith [hf.dual S,hg.dual S]

theorem Reciprocal.one_charge (hf : Reciprocal f b) {S : Finset E} {i : E}
    (hi : i ∉ S) :
    b i = (f (insert i S) - f (insert i S)ᶜ) - (f S - f Sᶜ) := by
  have hs := hf.dual (insert i S)
  rw [sum_insert hi] at hs
  linarith [hf.dual S]

theorem Reciprocal.recover (hf : Reciprocal f b) (hg : Reciprocal g c)
    (h : Agree f g (Fintype.card E / 2+1)) : b = c ∧ f = g := by
  have eq : b = c := by
    funext i
    have hn : 1 ≤ Fintype.card E := Fintype.card_pos_iff.mpr ⟨i⟩
    obtain ⟨T,ht,hcard⟩ := exists_subset_card_eq (s := univ.erase i)
      (n := (Fintype.card E-1)/2) (by rw [card_erase_of_mem (mem_univ _),card_univ];omega)
    have hi : i ∉ T := fun hm ↦ notMem_erase i univ (ht hm)
    have hu := card_insert_of_notMem hi
    rw [hf.one_charge hi,hg.one_charge hi,
      h (insert i T) (by omega),h (insert i T)ᶜ (by rw [card_compl];omega),
      h T (by omega),h Tᶜ (by rw [card_compl];omega)]
  subst c
  exact ⟨rfl,hf.half hg (fun S hs ↦ h S (by omega))⟩

theorem Reciprocal.even_translation (hf : Reciprocal f b) (hg : Reciprocal g c)
    {k : ℕ} (hn : Fintype.card E = 2*k) (h : Agree f g k) :
    ∃ d : ℤ, (∀ i, b i - c i = d) ∧
      ∀ S : Finset E, f S - g S = (↑(S.card - k) : ℤ) * d := by
  have middle (A : Finset E) (hA : A.card = k) :
      ∑ i ∈ A, (b i-c i) = f univ - g univ := by
    rw [sum_sub_distrib]
    linarith [hf.dual A,hg.dual A,h A hA.le,h Aᶜ (by rw [card_compl];omega)]
  have eq (i j : E) : b i - c i = b j - c j := by
    by_cases hij : i = j
    · rw [hij]
    have hj : j ∈ univ.erase i := mem_erase.mpr ⟨Ne.symm hij,mem_univ _⟩
    have hn' : 1 ≤ k := by
      have : 0 < Fintype.card E := Fintype.card_pos_iff.mpr ⟨j⟩
      omega
    obtain ⟨S,hs,hk⟩ := exists_subset_card_eq (s := (univ.erase i).erase j) (n := k-1)
      (by rw [card_erase_of_mem hj,card_erase_of_mem (mem_univ _),card_univ];omega)
    have hi : i ∉ S := fun hm ↦ notMem_erase i univ (mem_erase.mp (hs hm)).2
    have hj' : j ∉ S := fun hm ↦ notMem_erase j _ (hs hm)
    have hi' := middle (insert i S) (by rw [card_insert_of_notMem hi];omega)
    have hj'' := middle (insert j S) (by rw [card_insert_of_notMem hj'];omega)
    rw [sum_insert hi] at hi'
    rw [sum_insert hj'] at hj''
    linarith
  obtain ⟨d,hd⟩ : ∃ d : ℤ, ∀ i, b i-c i=d := by
    by_cases hE : Nonempty E
    · obtain ⟨i⟩ := hE
      exact ⟨_,fun j ↦ eq j i⟩
    exact ⟨0,fun i ↦ (hE ⟨i⟩).elim⟩
  have formula (S : Finset E) :
      (∑ i ∈ S, b i) - ∑ i ∈ S, c i = (S.card:ℤ)*d := by
    rw [← sum_sub_distrib,sum_eq_card_nsmul (fun i (_ : i ∈ S) ↦ hd i),nsmul_eq_mul]
  have tot := formula univ
  rw [card_univ,hn,Nat.cast_mul,Nat.cast_ofNat] at tot
  have diff : f univ - g univ = (k:ℤ)*d := by linarith [hf.total,hg.total]
  refine ⟨d,hd,fun S ↦ ?_⟩
  rcases le_total S.card k with hs|hs
  · rw [Nat.sub_eq_zero_of_le hs,Nat.cast_zero,zero_mul,h S hs,sub_self]
  have hc := h Sᶜ (by rw [card_compl];omega)
  rw [Nat.cast_sub hs]
  linarith [hf.dual S,hg.dual S,formula S]

end DegreeInvariants.Conductor

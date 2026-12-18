module

public import DegreeInvariants.Recovery
public import Mathlib.Data.Finset.Sort

@[expose] public section

/-!
# The contact inversion in Proposition 3

A length-n block has at most n-1 distinct positive contacts. The increase
in depth when there are m groups is stored at index m-1, with zero for an
unused m. No divisibility assumptions on the successive group counts are
needed for this inverse argument.
-/

noncomputable section
namespace DegreeInvariants

structure Contacts where
  size : ℕ
  pos : 0 < size
  jump : ℕ → ℚ
  nn : ∀ m, 0 ≤ jump m
  first : 1 < size → 0 < jump 0
  stop : ∀ m, size ≤ m+1 → jump m = 0

namespace Contacts

/-- The ordered Smith weights given by the contact formula. -/
def atIndex (c : Contacts) (j : ℕ) : ℚ :=
  ∑ m ∈ Finset.range j, c.jump m * ((j / (m + 1) : ℕ) : ℚ)

def terms (c : Contacts) (i : Fin c.size) : ℚ := c.atIndex i.val

theorem increasing (c : Contacts) : StrictMono c.terms := by
  intro i j hij
  have lt : i.val < j.val := hij
  have lj := j.isLt
  have pos : 1 < c.size := by omega
  let f (t m : ℕ) := c.jump m * ((t / (m + 1) : ℕ) : ℚ)
  calc
    _ ≤ ∑ m ∈ Finset.range j.val, f i.val m := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono lt.le) ?_
      exact fun m _ _ => mul_nonneg (c.nn m) (Nat.cast_nonneg _)
    _ < ∑ m ∈ Finset.range j.val, f j.val m := by
      refine Finset.sum_lt_sum ?_ ⟨0,Finset.mem_range.mpr (by omega),?_⟩
      · exact fun m _ => mul_le_mul_of_nonneg_left
          (Nat.cast_le.mpr (Nat.div_le_div_right lt.le)) (c.nn m)
      · dsimp only [f]
        simpa using mul_lt_mul_of_pos_left (Nat.cast_lt.mpr lt : (i.val : ℚ) < j.val)
          (c.first pos)
    _ = _ := rfl

def orders (c : Contacts) : Orders :=
  ⟨Finset.univ.image c.terms, by
    constructor
    · exact Finset.mem_image.mpr ⟨⟨0,c.pos⟩, Finset.mem_univ _, by simp [terms,atIndex]⟩
    · intro q hq
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
      exact Finset.sum_nonneg (fun m _ => mul_nonneg (c.nn m) (Nat.cast_nonneg _))⟩

theorem size_orders (c : Contacts) : c.orders.val.card = c.size := by
  dsimp only [orders]
  rw [Finset.card_image_of_injective _ c.increasing.injective,
    Finset.card_univ, Fintype.card_fin]

private theorem unique_ascending {m n : ℕ} (f : Fin m → ℚ) (g : Fin n → ℚ)
    (e : m = n) (hf : StrictMono f) (hg : StrictMono g)
    (he : Finset.univ.image f = Finset.univ.image g) :
    ∀ i hi hj, f ⟨i,hi⟩ = g ⟨i,hj⟩ := by
  subst n
  have he' : Set.range f = Set.range g := by
    ext x
    have h := congrArg (fun s : Finset ℚ => x ∈ s) he
    simpa [Set.mem_range] using h
  have := (hf.range_inj_of_wellFoundedLT hg).mp he'
  subst g
  exact fun _ _ _ => rfl

theorem orders_injective : Function.Injective orders := by
  intro c d he
  have hs : c.size = d.size := c.size_orders.symm.trans
    ((congrArg (fun s : Orders => s.val.card) he).trans d.size_orders)
  have h := unique_ascending c.terms d.terms hs c.increasing d.increasing
    (congrArg Subtype.val he)
  have hj : c.jump = d.jump := by
    funext m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      by_cases hm : m+1 < c.size
      · have hval : c.atIndex (m+1) = d.atIndex (m+1) := h (m+1) hm (by omega)
        simp only [atIndex, Finset.sum_range_succ, Nat.div_self (Nat.succ_pos m),
          Nat.cast_one, mul_one] at hval
        have prior : ∑ i ∈ Finset.range m, c.jump i * (((m+1) / (i+1) : ℕ) : ℚ) =
            ∑ i ∈ Finset.range m, d.jump i * (((m+1) / (i+1) : ℕ) : ℚ) :=
          Finset.sum_congr rfl (fun i hi => by rw [ih i (Finset.mem_range.mp hi)])
        rw [prior] at hval
        exact add_left_cancel hval
      · rw [c.stop m (by omega), d.stop m (by omega)]
  cases c
  cases d
  congr

theorem contact_recovery :
    Function.Injective (fun s : Multiset Contacts => midpoint (s.map orders)) :=
  midpoint_injective.comp (Multiset.map_injective orders_injective)

end Contacts
end DegreeInvariants

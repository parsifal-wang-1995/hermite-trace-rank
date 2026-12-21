module

public import DegreeInvariants.SparseMarginals

/-!
# From repeated measurements to a shared table

A realization may occur many times. Counts of realizations are grouped
by their actual tables before applying the sparse support bound.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Marginal
open Finset

variable {I A X Y : Type} {k : ℕ}

open Classical in
def frequency (D : Finset X) (f : X → Table I A) (z : Table I A) :=
  ((D.filter fun x ↦ f x = z).card : ℤ)

open Classical in
theorem sum_frequency (D : Finset X) (f : X → Table I A) (T : Finset (Table I A))
    (q : List (I × A)) (h : ∀ x ∈ D, f x ∈ T) :
    ∑ z ∈ T with Hit z q, frequency D f z = ((D.filter fun x ↦ Hit (f x) q).card : ℤ) := by
  let S := D.filter fun x ↦ Hit (f x) q
  let W := T.filter fun z ↦ Hit z q
  have hu : ∀ x ∈ S, f x ∈ W := by
    intro x hx
    obtain ⟨he,he'⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨h x he,he'⟩
  have he := sum_fiberwise_of_maps_to hu (fun _ ↦ (1:ℤ))
  change ∑ z ∈ W, frequency D f z = (S.card : ℤ)
  calc
    _ = ∑ z ∈ W, ∑ x ∈ S with f x = z, (1:ℤ) := by
      refine sum_congr rfl fun z hz ↦ ?_
      have hc : (S.filter fun x ↦ f x = z) = D.filter (fun x ↦ f x = z) := by
        ext x
        simp only [S,mem_filter]
        exact ⟨fun h ↦ ⟨h.1.1,h.2⟩,fun h ↦ ⟨⟨h.1,by rw [h.2]; exact (mem_filter.mp hz).2⟩,h.2⟩⟩
      rw [hc,sum_const,nsmul_eq_mul,mul_one]
      rfl
    _ = _ := by rw [he,sum_const,nsmul_eq_mul,mul_one]

open Classical in
theorem shared (D : Finset X) (D' : Finset Y) (f : X → Table I A) (g : Y → Table I A)
    (T : Finset (Table I A)) (hf : ∀ x ∈ D, f x ∈ T) (hg : ∀ y ∈ D', g y ∈ T)
    (bound : T.card ≤ 2^k)
    (h : ∀ q, q.length ≤ k →
       (D.filter fun x ↦ Hit (f x) q).card = (D'.filter fun y ↦ Hit (g y) q).card)
    {x : X} (hx : x ∈ D) : ∃ y ∈ D', f x = g y := by
  have hq (q) (hq : List.length q ≤ k) :
      ∑ z ∈ T with Hit z q, frequency D f z =
        ∑ z ∈ T with Hit z q, frequency D' g z := by
    rw [sum_frequency D f T q hf,sum_frequency D' g T q hg,h q hq]
  have he := recover T _ _ bound hq (f x) (hf x hx)
  have hp : 0 < frequency D f (f x) := by
    unfold frequency
    exact_mod_cast (card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩ :
      0 < (D.filter fun z ↦ f z = f x).card)
  rw [he,frequency] at hp
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (D'.filter fun z ↦ g z = f x).card by exact_mod_cast hp)
  exact ⟨y,(mem_filter.mp hy).1,(mem_filter.mp hy).2.symm⟩

end DegreeInvariants.Marginal

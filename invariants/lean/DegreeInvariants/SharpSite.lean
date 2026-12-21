module

public import DegreeInvariants.FiberPartition

/-!
# Exact fiber recovery at a rational site

For fixed total size N, one value at site u/v determines every
partition of N exactly when N < 2(2^v + 2^u). At and above this
threshold even the numbers of fibers can differ.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.FiberPowers

def Determines (u v n : ℕ) : Prop :=
  ∀ s t : Multiset ℕ, Positive s → Positive t → s.sum = n → t.sum = n →
    price u v s = price u v t → s = t

def DeterminesDegree (u v n : ℕ) : Prop :=
  ∀ s t : Multiset ℕ, Positive s → Positive t → s.sum = n → t.sum = n →
    price u v s = price u v t → s.card = t.card

variable {u v n : ℕ}

theorem unique_sizes (hu : 0 < u) (hv : u < v) (hc : u.Coprime v)
    (hn : n < threshold u v) : Determines u v n := by
  intro s t hs ht hsn htn e
  obtain ⟨S,M,F,h⟩ := frame_exists (show 2 ≤ v by omega) n
  obtain ⟨x,rfl⟩ := decode_exists h hs hsn.le
  obtain ⟨y,rfl⟩ := decode_exists h ht htn.le
  rw [decode_size] at hsn htn
  rw [decode_price,decode_price] at e
  exact decode_equal v (below_threshold F hu hv hc (hsn.trans_lt hn) (hsn.trans htn.symm) e)

def firstList (u v r : ℕ) : Multiset ℕ :=
  Multiset.replicate 2 (2^v) + Multiset.replicate (2^u) 2 + Multiset.replicate r 1

def secondList (u v r : ℕ) : Multiset ℕ :=
  Multiset.replicate 1 (2*2^v) + Multiset.replicate (2*2^u) 1 + Multiset.replicate r 1

theorem collision (hu : 0 < u) (hv : u < v) (r : ℕ) :
    let s := firstList u v r
    let t := secondList u v r
    Positive s ∧ Positive t ∧ s.sum = threshold u v + r ∧ t.sum = threshold u v + r ∧
      price u v s = price u v t ∧ s.card ≠ t.card := by
  have hv' := hu.trans hv
  have h₁ : weight u v 1 = 1 := by simp [weight,radical]
  have h₂ : weight u v (2^v) = (2:ℝ)^u := by
    simpa [h₁] using weight_class hv' u 1 2
  dsimp only [firstList,secondList]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    simp only [Multiset.mem_add,Multiset.mem_replicate] at hi
    rcases hi with (⟨_,rfl⟩|⟨_,rfl⟩)|⟨_,rfl⟩ <;> positivity
  · intro i hi
    simp only [Multiset.mem_add,Multiset.mem_replicate] at hi
    rcases hi with (⟨_,rfl⟩|⟨_,rfl⟩)|⟨_,rfl⟩ <;> positivity
  · simp only [Multiset.sum_add,Multiset.sum_replicate,smul_eq_mul,threshold]
    ring
  · simp only [Multiset.sum_add,Multiset.sum_replicate,smul_eq_mul,threshold]
    ring
  · simp only [price,Multiset.map_add,Multiset.map_replicate,Multiset.sum_add,
      Multiset.sum_replicate,nsmul_eq_mul,h₁,h₂,weight_class hv']
    push_cast
    ring
  simp only [Multiset.card_add,Multiset.card_replicate]
  have := Nat.pow_lt_pow_right (show 1 < 2 by decide) hu
  rw [pow_zero] at this
  omega

theorem exact_cutoff (hu : 0 < u) (hv : u < v) (hc : u.Coprime v) (n : ℕ) :
    (Determines u v n ↔ n < 2*(2^v+2^u)) ∧
    (DeterminesDegree u v n ↔ n < 2*(2^v+2^u)) := by
  have h₁ : Determines u v n → DeterminesDegree u v n :=
    fun h s t hs ht a b e ↦ congrArg Multiset.card (h s t hs ht a b e)
  have h₂ : DeterminesDegree u v n → n < threshold u v := by
    intro h
    by_contra! he
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le he
    obtain ⟨hs,ht,a,b,e,hne⟩ := collision hu hv r
    exact hne (h _ _ hs ht a b e)
  have h₃ : n < threshold u v → Determines u v n := unique_sizes hu hv hc
  exact ⟨⟨h₂ ∘ h₁,h₃⟩,⟨h₂,h₁ ∘ h₃⟩⟩

theorem midpoint_cutoff (n : ℕ) :
    (Determines 1 2 n ↔ n < 12) ∧ (DeterminesDegree 1 2 n ↔ n < 12) :=
  exact_cutoff (by decide) (by decide) (by decide) n

end DegreeInvariants.FiberPowers

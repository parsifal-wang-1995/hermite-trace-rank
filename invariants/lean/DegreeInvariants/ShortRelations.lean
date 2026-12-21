module

public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Short relations and linear tests

A test asks for a linear map taking prescribed arguments to members
of a labelled family. In dimension below k, all tests (even tests
with inequalities) see exactly the linear relations of length at
most k. The arguments may be edge differences of k points.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Signs
open Module Submodule Finset
open scoped Classical

variable {K I V P B E : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup P] [Module K P]

/-- Equality of all relations "one distinguished vector is a linear
combination of fewer than k others". Labels can repeat. -/
def Short (K : Type) [Field K] [Module K V] (k : ℕ) (v w : I → V) :=
  ∀ (B : Type) [Fintype B], Fintype.card B < k → ∀ (u : B → I) (a : B → K) (i : I),
    (∑ b, a b • v (u b)) = v i ↔ (∑ b, a b • w (u b)) = w i

variable {v w : I → V} {k : ℕ}

theorem Short.symm (h : Short K k v w) : Short K k w v :=
  fun B _ hB u a i ↦ (h B hB u a i).symm

def Consistent (K : Type) [Field K] [Module K P] [Module K V]
    (v : I → V) (u : E → I) (z : E → P) :=
  ∃ f : P →ₗ[K] V, ∀ i, f (z i) = v (u i)

theorem interpolate {x : B → P} (hx : LinearIndependent K x) (y : B → V) :
    ∃ f : P →ₗ[K] V, ∀ i, f (x i) = y i := by
  let b := Basis.span hx
  obtain ⟨f,hf⟩ := LinearMap.exists_extend (b.constr K y)
  refine ⟨f, fun i ↦ ?_⟩
  have h := DFunLike.congr_fun hf (b i)
  rw [Basis.constr_basis] at h
  simpa only [b,Basis.span_apply,LinearMap.comp_apply,Submodule.subtype_apply] using h

theorem Short.transfer [Fintype E] [Module.Finite K P] (h : Short K k v w)
    (hp : finrank K P < k) {u : E → I} {z : E → P} (hv : Consistent K v u z) :
    Consistent K w u z := by
  obtain ⟨f,hf⟩ := hv
  obtain ⟨J,r,hr,hs,hi⟩ := exists_linearIndependent' K z
  let _ : Fintype J := Fintype.ofInjective r hr
  obtain ⟨g,hg⟩ := interpolate hi (fun b ↦ w (u (r b)))
  refine ⟨g,fun i ↦ ?_⟩
  have hm : z i ∈ span K (Set.range (z ∘ r)) := by
    rw [hs]
    exact subset_span (Set.mem_range_self _)
  obtain ⟨a,ha⟩ := (mem_span_range_iff_exists_fun K).mp hm
  have he := congrArg f ha
  simp only [map_sum,map_smul,Function.comp_apply,hf] at he
  rw [← ha,map_sum]
  simp only [map_smul,hg]
  exact (h J (lt_of_le_of_lt hi.fintype_card_le_finrank hp) (u ∘ r) a (u i)).mp he

theorem short_iff_consistent :
    Short K k v w ↔
    ∀ (P : Type) [AddCommGroup P] [Module K P] [Module.Finite K P],
      finrank K P < k → ∀ (E : Type) [Fintype E] (u : E → I) (z : E → P),
        Consistent K v u z ↔ Consistent K w u z := by
  constructor
  · intro h P _ _ _ hp E _ u z
    exact ⟨h.transfer hp,h.symm.transfer hp⟩
  intro h B _ hB u a i
  let b := Pi.basisFun K B
  let y : Option B → I := fun x ↦ Option.elim x i u
  let z : Option B → (B → K) := fun x ↦ Option.elim x (∑ j, a j • b j) b
  have eq (V' : I → V) : Consistent K V' y z ↔ (∑ j, a j • V' (u j)) = V' i := by
    constructor
    · rintro ⟨f,hf⟩
      have he (j : B) : f (b j) = V' (u j) := hf (some j)
      have hn : f (∑ j, a j • b j) = V' i := hf none
      simpa only [map_sum,map_smul,he] using hn
    intro hh
    refine ⟨b.constr K (V' ∘ u),?_⟩
    rintro (_|j)
    · change b.constr K (V' ∘ u) (∑ j, a j • b j) = V' i
      simpa only [map_sum,map_smul,Basis.constr_basis,Function.comp_apply] using
        (show (∑ j, a j • V' (u j)) = V' i from hh)
    exact Basis.constr_basis b K (V' ∘ u) j
  rw [← eq v, ← eq w]
  exact h _ (by simpa only [finrank_pi] using hB) _ y z

end DegreeInvariants.Signs

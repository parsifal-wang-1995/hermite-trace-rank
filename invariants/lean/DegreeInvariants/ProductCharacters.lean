module

public import DegreeInvariants.RealBlocks

/-!
# Characters of a product

A map to a field chooses exactly one factor. This lets us count
characters over an algebraically closed field without a choice of
primitive element for the product.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Characters

variable {k K I : Type} [Field k] [Field K] [Algebra k K] {F : I → Type}
  [∀ i, Field (F i)] [∀ i, Algebra k (F i)]

def chooseFactor (s : Σ i, F i →ₐ[k] K) : (∀ i, F i) →ₐ[k] K :=
  s.2.comp (Pi.evalAlgHom k F s.1)

theorem unique : Function.Injective (chooseFactor (k := k) (K := K) (F := F)) := by
  classical
  rintro ⟨i,f⟩ ⟨j,g⟩ e
  by_cases hi : i = j
  · subst j
    have he : f = g := by
      ext x
      have h := DFunLike.congr_fun e (Pi.single i x)
      change f (Pi.single i x i) = g (Pi.single i x i) at h
      simpa using h
    rw [he]
  have h := DFunLike.congr_fun e (Pi.single i 1)
  change f ((Pi.single i 1 : ∀ i, F i) i) = g ((Pi.single i 1 : ∀ i, F i) j) at h
  simp [Pi.single_eq_of_ne (Ne.symm hi)] at h

theorem exists_factor [Fintype I] (f : (∀ i, F i) →ₐ[k] K) :
    ∃ s, chooseFactor (F := F) s = f := by
  classical
  obtain ⟨i,hi⟩ : ∃ i, f (Pi.single i 1) ≠ 0 := by
    by_contra! h
    have e := congrArg f (LinearMap.sum_single_apply F (1 : ∀ i, F i))
    simp [h] at e
  have one : f (Pi.single i 1) = 1 := by
    apply mul_left_cancel₀ hi
    rw [← map_mul,← Pi.single_mul,mul_one,mul_one]
  have single (x : ∀ i, F i) : f (Pi.single i (x i)) = f x := by
    have e : Pi.single i (x i) = (Pi.single i 1 : ∀ i, F i) * x := by
      rw [← Pi.single_mul_left,one_mul]
    rw [e,map_mul,one,one_mul]
  let g : F i →ₐ[k] K := {
    toFun := fun x ↦ f (Pi.single i x)
    map_zero' := by simp
    map_one' := one
    map_add' := by intro a b; rw [Pi.single_add,map_add]
    map_mul' := by intro a b; rw [Pi.single_mul,map_mul]
    commutes' := by
      intro c
      exact (single (algebraMap k (∀ i, F i) c)).trans (f.commutes c) }
  exact ⟨⟨i,g⟩,AlgHom.ext single⟩

def equiv [Fintype I] : (Σ i, F i →ₐ[k] K) ≃ ((∀ i, F i) →ₐ[k] K) :=
  Equiv.ofBijective chooseFactor ⟨unique,exists_factor⟩

theorem count [Fintype I] [IsAlgClosed K] [∀ i, FiniteDimensional k (F i)]
    [∀ i, Algebra.IsSeparable k (F i)] :
    Nat.card ((∀ i, F i) →ₐ[k] K) = Module.finrank k (∀ i, F i) := by
  classical
  rw [Nat.card_congr (equiv (k := k) (K := K) (F := F)).symm,Nat.card_eq_fintype_card,
    Fintype.card_sigma,Module.finrank_pi_fintype]
  exact Finset.sum_congr rfl fun i _ ↦ AlgHom.card k (F i) K

end DegreeInvariants.Characters

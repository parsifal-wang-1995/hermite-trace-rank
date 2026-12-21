module

public import DegreeInvariants.ShortRelations

/-!
# Histograms of short linear tests

All constraints having a fixed left side give either empty sets or
translates of one kernel. Splitting on one forbidden equality at a
time upgrades this to equality for every exact pattern.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Signs
open Module Finset
open scoped Classical

variable {K I V P E : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup P] [Module K P] [Fintype (P →ₗ[K] V)]

def tests (K : Type) [Field K] [Module K P] [Module K V] [Fintype (P →ₗ[K] V)]
    (v : I → V) (u : E → I) (z : E → P) (A B : Finset E) :=
  univ.filter fun f : P →ₗ[K] V ↦
    (∀ i ∈ A, f (z i) = v (u i)) ∧ (∀ i ∈ B, f (z i) ≠ v (u i))

variable {v w : I → V} {k : ℕ} {u : E → I} {z : E → P}

theorem in_tests {A B : Finset E} {f : P →ₗ[K] V} :
    f ∈ tests K v u z A B ↔
    (∀ i ∈ A, f (z i) = v (u i)) ∧ (∀ i ∈ B, f (z i) ≠ v (u i)) := by
  simp only [tests, mem_filter, mem_univ,true_and]

theorem in_positive {A : Finset E} {f : P →ₗ[K] V} :
    f ∈ tests K v u z A ∅ ↔ ∀ i ∈ A, f (z i) = v (u i) := by
  simp [in_tests]

theorem positive_iff (A : Finset E) :
    (tests K v u z A ∅).Nonempty ↔ Consistent K v (u ∘ (↑) : A → I) (z ∘ (↑) : A → P) := by
  constructor
  · rintro ⟨f,hf⟩
    exact ⟨f,fun i ↦ in_positive.mp hf i i.2⟩
  rintro ⟨f,hf⟩
  exact ⟨f,in_positive.mpr fun i hi ↦ hf ⟨i,hi⟩⟩

theorem translate_count {A : Finset E} (hv : (tests K v u z A ∅).Nonempty)
    (hw : (tests K w u z A ∅).Nonempty) :
    (tests K v u z A ∅).card = (tests K w u z A ∅).card := by
  obtain ⟨f,hf⟩ := hv
  obtain ⟨g,hg⟩ := hw
  apply card_bij' (fun l _ ↦ l-f+g) (fun l _ ↦ l-g+f)
  · intro l hl
    rw [in_positive] at hl ⊢
    intro i hi
    simp only [LinearMap.add_apply,LinearMap.sub_apply,hl i hi,
      in_positive.mp hf i hi,in_positive.mp hg i hi,sub_self,zero_add]
  · intro l hl
    rw [in_positive] at hl ⊢
    intro i hi
    simp only [LinearMap.add_apply,LinearMap.sub_apply,hl i hi,
      in_positive.mp hf i hi,in_positive.mp hg i hi,sub_self,zero_add]
  · intro l _
    rw [add_sub_cancel_right,sub_add_cancel]
  · intro l _
    rw [add_sub_cancel_right,sub_add_cancel]

theorem total_split [DecidableEq E] (K : Type) [Field K] [Module K P] [Module K V]
    [Fintype (P →ₗ[K] V)] (v : I → V) (u : E → I) (z : E → P) (i : E) (A B : Finset E) :
    (tests K v u z (insert i A) B).card + (tests K v u z A (insert i B)).card =
    (tests K v u z A B).card := by
  have a : tests K v u z (insert i A) B =
      (tests K v u z A B).filter (fun f ↦ f (z i) = v (u i)) := by
    ext f
    simp only [mem_filter,in_tests,forall_mem_insert]
    tauto
  have b : tests K v u z A (insert i B) =
      (tests K v u z A B).filter (fun f ↦ ¬f (z i) = v (u i)) := by
    ext f
    simp only [mem_filter,in_tests,forall_mem_insert,ne_eq]
    tauto
  rw [a,b]
  exact card_filter_add_card_filter_not _

theorem Short.histogram [Module.Finite K P] (h : Short K k v w)
    (hp : finrank K P < k) (u : E → I) (z : E → P) (A B : Finset E) :
    (tests K v u z A B).card = (tests K w u z A B).card := by
  induction B using Finset.induction_on generalizing A with
  | empty =>
    have hn : (tests K v u z A ∅).Nonempty ↔ (tests K w u z A ∅).Nonempty := by
      rw [positive_iff,positive_iff]
      exact ⟨h.transfer hp,h.symm.transfer hp⟩
    by_cases hv : (tests K v u z A ∅).Nonempty
    · exact translate_count hv (hn.mp hv)
    have hw := mt hn.mpr hv
    rw [not_nonempty_iff_eq_empty.mp hv,not_nonempty_iff_eq_empty.mp hw]
  | @insert i B _ ih =>
    have hv := total_split K v u z i A B
    rw [ih,ih] at hv
    exact Nat.add_left_cancel (hv.trans (total_split K w u z i A B).symm)

end DegreeInvariants.Signs

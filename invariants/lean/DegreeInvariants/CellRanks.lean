module

public import DegreeInvariants.OutsideClasses

/-!
# Normalizing subset ranks with parallel and series cells

For a fixed basis X the value r(S) + |X \ S| is a function only of
which outside cells meet S and which inside cells meet Sᶜ. Loops and
coloops are covered by the two distinguished cells.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Reconstruction
open Genus Reciprocal Finset

variable {E I J : Type} [DecidableEq E] {r : Finset E → ℕ}
    {X D S T : Finset E} {P : Option I → Finset E} {Q : Option J → Finset E}

def touch [Fintype I] (P : Option I → Finset E) (S : Finset E) : Finset I :=
  univ.filter fun i ↦ ∃ e ∈ P (some i), e ∈ S

theorem mem_touch [Fintype I] {i : I} :
    i ∈ touch P S ↔ ∃ e ∈ P (some i), e ∈ S := by simp [touch]

omit [DecidableEq E] in
theorem Division.sub (h : Division r D P) (i : Option I) : P i ⊆ D :=
  fun _ he ↦ (h.cover _).mpr ⟨i,he⟩

theorem Division.nonempty (h : Division r D P) (hr : RankAxioms r) (i : I) :
    (P (some i)).Nonempty := by
  apply ne_empty_iff_nonempty.mp
  intro he
  have := h.one i
  rw [he,hr.empty] at this
  contradiction

theorem Division.nonloop (h : Division r D P) (hr : RankAxioms r)
    {i : I} {e : E} (he : e ∈ P (some i)) : r {e} = 1 := by
  apply one_of_ne_zero hr
  intro hx
  have := h.unique he ((h.zero e).mpr hx)
  contradiction

variable [Fintype I]

theorem Division.touch_eq (h : Division r D P)
    (he : ∀ x ∈ D, x ∈ S ↔ x ∈ T) : touch P S = touch P T := by
  ext i
  rw [mem_touch,mem_touch]
  exact ⟨fun ⟨x,hx,hs⟩ ↦ ⟨x,hx,(he x (h.sub _ hx)).mp hs⟩,
    fun ⟨x,hx,ht⟩ ↦ ⟨x,hx,(he x (h.sub _ hx)).mpr ht⟩⟩

theorem Division.rank_le (h : Division r D P) (hr : RankAxioms r)
    (ht : touch P S ⊆ touch P T) (he : ∀ x ∉ D, x ∈ S → x ∈ T) : r S ≤ r T := by
  apply rank_le_covered hr
  intro e hs
  by_cases hd : e ∈ D
  · obtain ⟨_|i,hi⟩ := (h.cover e).mp hd
    · have hz : r (insert e ∅) = r ∅ := ((h.zero e).mp hi).trans hr.empty.symm
      exact dependent_mono hr hz (empty_subset _)
    obtain ⟨x,hx,hxt⟩ := mem_touch.mp (ht (mem_touch.mpr ⟨e,hi,hs⟩))
    have hx' := h.nonloop hr hx
    have hle := hr.mono (insert_subset hi (singleton_subset_iff.mpr hx))
    have hlo := hr.mono (subset_insert e {x})
    rw [h.one] at hle
    exact dependent_mono hr (by omega : r (insert e {x}) = r {x}) (singleton_subset_iff.mpr hxt)
  rw [insert_eq_of_mem (he e hd hs)]

theorem Division.same (h : Division r D P) (hr : RankAxioms r)
    (ht : touch P S = touch P T) (he : ∀ x ∉ D, x ∈ S ↔ x ∈ T) : r S = r T :=
  le_antisymm (h.rank_le hr ht.le fun _ hh ↦ (he _ hh).mp)
    (h.rank_le hr ht.ge fun _ hh ↦ (he _ hh).mpr)

def normRank (r : Finset E → ℕ) (X S : Finset E) := r S + (X \ S).card

variable [Fintype E]

theorem outside_change (hr : RankAxioms r) (hp : Division r Xᶜ P)
    (ht : touch P S = touch P T) (he : ∀ x ∈ X, x ∈ S ↔ x ∈ T) :
    normRank r X S = normRank r X T := by
  have hd : X \ S = X \ T := by
    ext x
    simp only [mem_sdiff]
    exact and_congr_right fun hx ↦ (he x hx).not
  have hr' := hp.same hr ht (fun x hx ↦ he x (by simpa using hx))
  rw [normRank,normRank,hr',hd]

theorem inside_change (hr : RankAxioms r) (hp : Division (dual r) X P)
    (ht : touch P Sᶜ = touch P Tᶜ) (he : ∀ x ∉ X, x ∈ S ↔ x ∈ T) :
    normRank r X S = normRank r X T := by
  have hd : Sᶜ \ X = Tᶜ \ X := by
    ext x
    simp only [mem_sdiff,mem_compl]
    exact and_congr_left fun hx ↦ (he x hx).not
  have h₁ := hp.same (dual_axioms hr) ht (fun x hx ↦ by simp [he x hx])
  have h₂ := dual_add hr Sᶜ
  have h₃ := dual_add hr Tᶜ
  have h₄ := card_sdiff_add_card_inter Sᶜ X
  have h₅ := card_sdiff_add_card_inter Tᶜ X
  rw [compl_compl] at h₂ h₃
  rw [hd,inter_comm] at h₄
  rw [inter_comm] at h₅
  rw [normRank,normRank,sdiff_eq_inter_compl,sdiff_eq_inter_compl]
  omega

variable [Fintype J]

theorem normalize (hr : RankAxioms r) (hp : Division r Xᶜ P)
    (hq : Division (dual r) X Q) (h₁ : touch P S = touch P T) (h₂ : touch Q Sᶜ = touch Q Tᶜ) :
    normRank r X S = normRank r X T := by
  let U := (X ∩ S) ∪ (T \ X)
  have hi (x : E) (hx : x ∈ X) : x ∈ U ↔ x ∈ S := by simp [U,hx]
  have ho (x : E) (hx : x ∉ X) : x ∈ U ↔ x ∈ T := by simp [U,hx]
  have hu : touch P U = touch P T := hp.touch_eq (fun x hx ↦ ho x (mem_compl.mp hx))
  have hv : touch Q Uᶜ = touch Q Sᶜ := hq.touch_eq (fun x hx ↦ by simp [hi x hx])
  exact (outside_change hr hp (h₁.trans hu.symm) (fun x hx ↦ (hi x hx).symm)).trans
    (inside_change hr hq (hv.trans h₂) ho)

end DegreeInvariants.Reconstruction

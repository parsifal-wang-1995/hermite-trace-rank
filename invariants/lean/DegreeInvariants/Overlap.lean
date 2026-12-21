module

public import DegreeInvariants.JointValue
public import DegreeInvariants.GenusBound

/-!
# Joint rank counts with all Venn region sizes

One variable for each membership pattern and one rank variable for
each input. Equality of integer polynomials is equivalent to a
bijection of tuples preserving the ranks and admitting, separately
on every tuple, a relabelling of the ground sets.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Overlap
open Genus Reconstruction Finset MvPolynomial

abbrev Tuple (I E : Type) := I → Finset E
abbrev Vars (I : Type) := Finset I ⊕ I
abbrev Record (I : Type) := Vars I →₀ ℕ

variable {I J E F : Type} [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E]
    [Fintype F] [DecidableEq F] {r : Finset E → ℕ} {s : Finset F → ℕ}

def label (A : Tuple I E) (x : E) : Finset I := univ.filter fun i ↦ x ∈ A i

omit [DecidableEq I] [Fintype E] in
@[simp]
theorem mem_label {A : Tuple I E} {x : E} {i : I} : i ∈ label A x ↔ x ∈ A i := by
  simp [label]

def cells (A : Tuple I E) (J : Finset I) : ℕ := (univ.filter fun e ↦ label A e = J).card

def profile (r : Finset E → ℕ) (A : Tuple I E) : Record I :=
  Finsupp.equivFunOnFinite.symm (Sum.elim (cells A) (fun i ↦ r (A i)))

def poly (I : Type) [Fintype I] [DecidableEq I] (r : Finset E → ℕ) :
    MvPolynomial (Vars I) ℤ := ∑ A : Tuple I E, monomial (profile r A) 1

def Aligned (r : Finset E → ℕ) (s : Finset F → ℕ) (A : Tuple I E) (B : Tuple I F) : Prop :=
  (∃ e : E ≃ F, ∀ i x, x ∈ A i ↔ e x ∈ B i) ∧ ∀ i, r (A i) = s (B i)

def Equal (I : Type) (r : Finset E → ℕ) (s : Finset F → ℕ) : Prop :=
  ∃ e : Tuple I E ≃ Tuple I F, ∀ A, Aligned r s A (e A)

theorem profile_iff {A : Tuple I E} {B : Tuple I F} :
    profile r A = profile s B ↔ Aligned r s A B := by
  classical
  constructor
  · intro h
    have hn (J : Finset I) : cells A J = cells B J := by
      simpa only [profile,Finsupp.equivFunOnFinite_symm_apply_apply,Sum.elim_inl]
        using DFunLike.congr_fun h (.inl J)
    obtain ⟨e,he⟩ := fiber_equiv (label A) (label B) hn
    refine ⟨⟨e,fun i x ↦ ?_⟩,fun i ↦ ?_⟩
    · rw [← mem_label,he,mem_label]
    · simpa only [profile,Finsupp.equivFunOnFinite_symm_apply_apply,Sum.elim_inr]
        using DFunLike.congr_fun h (.inr i)
  rintro ⟨⟨e,he⟩,hr⟩
  have ht (x : E) : label A x = label B (e x) := by
    ext i
    simp [he]
  apply Finsupp.ext
  rintro (J|i)
  · simp only [profile,Finsupp.equivFunOnFinite_symm_apply_apply,Sum.elim_inl,cells,
      ← Fintype.card_subtype]
    exact Fintype.card_congr (e.subtypeEquiv (fun x ↦ by rw [ht]))
  simpa only [profile,Finsupp.equivFunOnFinite_symm_apply_apply,Sum.elim_inr] using hr i

theorem coefficient (r : Finset E → ℕ) (v : Record I) :
    (poly I r).coeff v = ((univ.filter fun A ↦ profile r A = v).card : ℤ) := by
  classical
  rw [poly,coeff_sum]
  simp only [coeff_monomial,eq_comm (a := v)]
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]

theorem poly_iff : poly I r = poly I s ↔ Equal I r s := by
  constructor
  · intro h
    obtain ⟨e,he⟩ := fiber_equiv (profile (I := I) r) (profile s)
      (fun v ↦ Nat.cast_injective (R := ℤ) (by rw [← coefficient,← coefficient,h]))
    exact ⟨e,fun A ↦ profile_iff.mp (he A)⟩
  rintro ⟨e,he⟩
  unfold poly
  refine Fintype.sum_equiv e _ _ fun A ↦ ?_
  rw [profile_iff.mpr (he A)]

omit [Fintype E] [Fintype F] [DecidableEq I] [Fintype I] in
theorem aligned_align {A : Tuple I E} {B : Tuple I F}
    (h : Aligned r s A B) : Align r s A B := by
  obtain ⟨⟨e,he⟩,hr⟩ := h
  have lift (U : Finset E) (V : Finset F) (hu : ∀ x, x ∈ U ↔ e x ∈ V) : U.card = V.card := by
    rw [← Fintype.card_coe,← Fintype.card_coe]
    exact Fintype.card_congr (e.subtypeEquiv hu)
  refine ⟨fun i ↦ lift _ _ (he i),hr,fun i j ↦ lift _ _ ?_⟩
  simp [he]

theorem poly_match (h : poly I r = poly I s) : Match I r s := by
  obtain ⟨e,he⟩ := poly_iff.mp h
  exact ⟨e,fun A ↦ aligned_align (he A)⟩

theorem poly_down [Nonempty I] [Fintype J] [DecidableEq J]
    (h : poly I r = poly I s) (hn : Fintype.card J ≤ Fintype.card I) :
    poly J r = poly J s := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hn
  obtain ⟨e,he⟩ := poly_iff.mp h
  obtain ⟨g,hg⟩ := restrict_match f e (fun A ↦ aligned_align (he A))
  apply poly_iff.mpr
  refine ⟨g,fun A ↦ ?_⟩
  obtain ⟨C,hc,hb⟩ := hg A
  obtain ⟨⟨p,hp⟩,hr⟩ := he C
  have ha : Aligned r s (C ∘ f) (e C ∘ f) :=
    ⟨⟨p,fun i ↦ hp (f i)⟩,fun i ↦ hr (f i)⟩
  rwa [hc,hb] at ha

theorem reconstruct [Nonempty I] (hr : RankAxioms r) (hs : RankAxioms s)
    (hg : bound (bases r).card ≤ Fintype.card I) (h : poly I r = poly I s) :
    Isomorphic r s := by
  have hm := poly_match h
  obtain ⟨A,_,ha⟩ := hm.covers univ
  obtain ⟨B,_,hb⟩ := hm.symm.covers univ
  exact matching_bound hr hs (le_antisymm (ha.trans_le (hs.mono (subset_univ A)))
    (hb.trans_le (hr.mono (subset_univ B)))) hg hm

end DegreeInvariants.Overlap

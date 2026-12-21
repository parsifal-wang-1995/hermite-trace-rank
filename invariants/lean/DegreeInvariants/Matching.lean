module

public import DegreeInvariants.FrameCode
public import DegreeInvariants.WhitneyTable

/-!
# Matching observations by an actual bijection of tuples

Equal genus polynomials match the single-slot ranks and all intersections
in size. These are already enough for the reconstruction argument.
We allow different ground types and infer the ranks and sizes.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Reconstruction
open Finset Genus

variable {E F H I J : Type} [DecidableEq E] [DecidableEq F] [DecidableEq H]
    {r : Finset E → ℕ} {s : Finset F → ℕ} {h : Finset H → ℕ}

structure Align (r : Finset E → ℕ) (s : Finset F → ℕ)
    (A : I → Finset E) (B : I → Finset F) : Prop where
  size : ∀ i, (A i).card = (B i).card
  rank : ∀ i, r (A i) = s (B i)
  meet : ∀ i j, (A i ∩ A j).card = (B i ∩ B j).card

def Match (I : Type) (r : Finset E → ℕ) (s : Finset F → ℕ) : Prop :=
  ∃ e : (I → Finset E) ≃ (I → Finset F), ∀ A, Align r s A (e A)

variable {A : I → Finset E} {B : I → Finset F} {C : I → Finset H}

theorem Align.symm (ha : Align r s A B) : Align s r B A :=
  ⟨fun i ↦ (ha.size i).symm, fun i ↦ (ha.rank i).symm, fun i j ↦ (ha.meet i j).symm⟩

theorem Align.trans (ha : Align r s A B) (hb : Align s h B C) : Align r h A C :=
  ⟨fun i ↦ (ha.size i).trans (hb.size i),fun i ↦ (ha.rank i).trans (hb.rank i),
    fun i j ↦ (ha.meet i j).trans (hb.meet i j)⟩

theorem Align.part (ha : Align r s A B) (f : J → I) : Align r s (A ∘ f) (B ∘ f) :=
  ⟨fun j ↦ ha.size (f j),fun j ↦ ha.rank (f j),fun i j ↦ ha.meet (f i) (f j)⟩

theorem Match.symm (hm : Match I r s) : Match I s r := by
  obtain ⟨e,he⟩ := hm
  exact ⟨e.symm,fun A ↦ by simpa using (he (e.symm A)).symm⟩

theorem Align.disjoint (ha : Align r s A B) {i j : I}
    (hd : Disjoint (A i) (A j)) : Disjoint (B i) (B j) := by
  rw [disjoint_iff_inter_eq_empty,← card_eq_zero,← ha.meet]
  simp [disjoint_iff_inter_eq_empty.mp hd]

theorem Align.sub (ha : Align r s A B) {i j : I} (hs : A i ⊆ A j) : B i ⊆ B j := by
  have he := ha.meet i j
  rw [inter_eq_left.mpr hs,ha.size] at he
  exact inter_eq_left.mp (eq_of_subset_of_card_le inter_subset_left he.le)

variable [Fintype E] [Fintype F]

theorem Align.complement (ha : Align r s A B) (hn : Fintype.card E = Fintype.card F)
    {i j : I} (hc : A j = (A i)ᶜ) : B j = (B i)ᶜ := by
  have hd := ha.disjoint (i := j) (j := i) (by rw [hc]; exact disjoint_left.mpr fun _ h h' ↦ mem_compl.mp h h')
  apply eq_of_subset_of_card_le (subset_compl_iff_disjoint_right.mpr hd)
  rw [card_compl,← hn,← ha.size,← ha.size,hc,card_compl]

omit [Fintype E] [Fintype F] in
theorem Match.covers [Nonempty I] (hm : Match I r s) (X : Finset E) :
    ∃ Y, X.card = Y.card ∧ r X = s Y := by
  obtain ⟨e,he⟩ := hm
  obtain ⟨j⟩ := ‹Nonempty I›
  have hl := he fun _ ↦ X
  exact ⟨_,hl.size j,hl.rank j⟩

theorem Match.ground [Nonempty I] (hm : Match I r s) :
    Fintype.card E = Fintype.card F := by
  obtain ⟨X,hX,_⟩ := hm.covers univ
  obtain ⟨Y,hY,_⟩ := hm.symm.covers univ
  rw [card_univ] at hX hY
  exact le_antisymm (hX.trans_le (card_le_univ _)) (hY.trans_le (card_le_univ _))

variable [Fintype I] [DecidableEq I]

theorem fiber_equiv {X Y Z : Type} [Fintype X] [Fintype Y] [DecidableEq Z]
    (f : X → Z) (g : Y → Z)
    (he : ∀ z : Z, (univ.filter (fun x ↦ f x = z)).card =
      (univ.filter (fun y ↦ g y = z)).card) :
    ∃ e : X ≃ Y, ∀ x, f x = g (e x) := by
  let v (z : Z) : {x // f x = z} ≃ {y // g y = z} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_subtype,Fintype.card_subtype,he])
  let e := ((Equiv.sigmaFiberEquiv f).symm.trans (Equiv.sigmaCongrRight v)).trans
    (Equiv.sigmaFiberEquiv g)
  exact ⟨e,fun x ↦ (v (f x) ⟨x,rfl⟩).property.symm⟩

theorem align_data (he : data r A = data s B) : Align r s A B := by
  have hc (i : I) : (A i).card = (B i).card := congrArg Prod.fst (congrFun he (.inl i))
  refine ⟨hc,fun i ↦ congrArg Prod.snd (congrFun he (.inl i)),?_⟩
  intro i j
  by_cases h : i = j
  · simp [h,hc]
  have hm := congrArg Prod.fst (congrFun he (.inr (false,edge i j h)))
  change (both A (edge i j h)).card = (both B (edge i j h)).card at hm
  rwa [both_pair A (i := i) (j := j) rfl,both_pair B (i := i) (j := j) rfl] at hm

def vector (r : Finset E → ℕ) (A : I → Finset E) : Vars I →₀ ℕ :=
  exponents (r univ) (data r A)

theorem vector_freq (r : Finset E → ℕ) (v : Vars I →₀ ℕ) :
    (whitney I (r univ) r).coeff v =
      ((univ.filter fun A ↦ vector r A = v).card : ℤ) := by
  classical
  rw [whitney,MvPolynomial.coeff_sum]
  simp only [vector,MvPolynomial.coeff_monomial,eq_comm (a := v)]
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  congr 2

theorem full_match_of_tutte [Nonempty I] (hr : RankAxioms r) (hs : RankAxioms s)
    (h : tutte I r = tutte I s) :
    (∃ e : (I → Finset E) ≃ (I → Finset F), ∀ A, data r A = data s (e A)) ∧
    r univ = s univ := by
  classical
  have hw : whitney I (r univ) r = whitney I (s univ) s := by
    rw [← unshift,← unshift,h]
  obtain ⟨e,he⟩ := fiber_equiv (fun A : I → Finset E ↦ vector r A)
    (fun B : I → Finset F ↦ vector s B)
    (fun v ↦ Nat.cast_injective (R := ℤ) (by rw [← vector_freq,← vector_freq,hw]))
  obtain ⟨j⟩ := ‹Nonempty I›
  have hc (A : I → Finset E) : r univ - r (A j) = s univ - s (e A j) := by
    have hg := DFunLike.congr_fun (he A) (.inl j,false)
    simpa [vector,exponents,data,query] using hg
  have h₁ := hc (fun _ ↦ ∅)
  have h₂ := hc (e.symm fun _ ↦ ∅)
  rw [hr.empty] at h₁
  rw [Equiv.apply_symm_apply,hs.empty] at h₂
  have hg : r univ = s univ := by omega
  refine ⟨⟨e,fun A ↦ ?_⟩,hg⟩
  have hh := he A
  unfold vector at hh
  rw [hg] at hh
  exact exponents_injective
    (valid_data (fun S ↦ ⟨hr.size _,(hr.mono (subset_univ S)).trans_eq hg⟩) _)
    (valid_data (fun S ↦ ⟨hs.size _,hs.mono (subset_univ S)⟩) _) hh

theorem match_of_tutte [Nonempty I] (hr : RankAxioms r) (hs : RankAxioms s)
    (h : tutte I r = tutte I s) : Match I r s ∧ r univ = s univ := by
  obtain ⟨⟨e,he⟩,hg⟩ := full_match_of_tutte hr hs h
  exact ⟨⟨e,fun A ↦ align_data (he A)⟩,hg⟩

end DegreeInvariants.Reconstruction

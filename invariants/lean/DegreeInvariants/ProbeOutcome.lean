module

public import DegreeInvariants.DegreeTest

/-!
# A single generic outcome removes the ambiguity of parallel classes

In the free extension, the new element e lies in the closure of an
old set exactly when that set spans. The degree tests on the extended
ground set recover all original ranks for arbitrary loopless matroids
of rank at least two. Only sets up to rank plus one are needed.
-/

@[expose] public section
namespace DegreeInvariants.Digits
open Genus Reconstruction Reciprocal Finset

variable {E : Type} [Fintype E] [DecidableEq E]
    {r s : Finset E → ℕ} {e : E} {S : Finset E} {t : ℤ}

structure Generic (r : Finset E → ℕ) (e : E) : Prop where
  axioms : RankAxioms r
  nonzero : Loopless r
  two : 2 ≤ r univ
  old : r (univ.erase e) = r univ
  free : ∀ A : Finset E, e ∉ A → (r (insert e A) = r A ↔ r A = r univ)

theorem Generic.pair (h : Generic r e) {i : E} (hne : i ≠ e) : r {e,i} = 2 := by
  have hp := h.nonzero i
  have hh := h.two
  have hl := h.axioms.mono (subset_insert e {i})
  have hu := gain_le h.axioms e {i}
  have hf := h.free {i} (by simpa using hne.symm)
  omega

theorem Generic.regular (h : Generic r e) (he : e ∉ S) : regular (contract r e) S := by
  intro i hi
  have hne : i ≠ e := fun h' ↦ he (h' ▸ hi)
  rw [contract,h.pair hne,h.nonzero]

theorem effect (h : Generic r e) (ht : 0 ≤ t) (he : e ∉ S) (hs : r S = r univ) :
    ∃ z : ℤ, 0 ≤ z ∧ degree t r (insert e S) = degree t r S + t + t^2*z := by
  obtain ⟨z,hz,hz'⟩ := constant_term (contract_axioms h.axioms e) ht (h.regular he)
  refine ⟨z,hz,?_⟩
  rw [recurrence t h.axioms he (h.nonzero e) ((h.free S he).mpr hs),hz']
  ring

theorem no_effect (h : Generic r e) (t : ℤ) (he : e ∉ S) (hs : r S ≠ r univ) :
    degree t r (insert e S) = degree t r S := by
  have hn := mt (h.free S he).mp hs
  exact coloop t h.axioms he (lt_of_le_of_ne
    (h.axioms.mono (subset_insert _ _)) (Ne.symm hn))

theorem effect_iff_spans (h : Generic r e) (ht : 0 < t) (he : e ∉ S) :
    degree t r S < degree t r (insert e S) ↔ r S = r univ := by
  refine ⟨fun hp ↦ by by_contra hn; rw [no_effect h _ he hn] at hp; omega,fun hs ↦ ?_⟩
  obtain ⟨z,hz,hz'⟩ := effect h ht.le he hs
  have := mul_nonneg (sq_nonneg t) hz
  omega

theorem gaussian_flip (h : Generic r e) (he : e ∉ S) :
    (pass 2 r S ↔ ¬ pass 2 r (insert e S)) ↔ r S = r univ := by
  by_cases hs : r S = r univ
  · obtain ⟨z,_,hz⟩ := effect h (show (0:ℤ) ≤ 2 by decide) he hs
    obtain ⟨w,_,hw⟩ := constant_term h.axioms (show (0:ℤ) ≤ 2 by decide)
      (S := S) (fun i _ ↦ h.nonzero i)
    norm_num [pass,hz,hw]
    omega
  simp [pass,no_effect h _ he hs,hs]

theorem basis_failure (h : Generic r e) (ht : 0 < t) (he : e ∉ S) (hb : Basis r S) :
    pass t r S ∧ ¬ pass t r (insert e S) := by
  have hu := independent_one h.axioms t hb.indep
  refine ⟨one_pass t hu,?_⟩
  obtain ⟨z,hz,hz'⟩ := effect h ht.le he hb.span
  rw [hu] at hz'
  unfold pass
  split
  · have := mul_nonneg (sq_nonneg t) hz
    omega
  rename_i ht'
  have hp : 1 < t := by omega
  rw [hz',show 1 + t + t^2*z - 1 = t + t^2*z by ring,Int.add_mul_emod_self_left,
    Int.emod_eq_of_lt ht.le (by nlinarith)]
  omega

/-- The spanning predicate is recovered even from the one-bit tests. -/
theorem spans_iff (h : Generic r e) (ht : 0 < t) (he : e ∉ S) :
    r S = r univ ↔ ∃ A ⊆ S, pass t r A ∧ ¬ pass t r (insert e A) := by
  constructor
  · intro hs
    obtain ⟨A,ha,hi,hr⟩ := max_independent h.axioms S
    exact ⟨A,ha,basis_failure h ht (fun hn ↦ he (ha hn)) ⟨hi,hr.trans hs⟩⟩
  rintro ⟨A,ha,hp,hn⟩
  have ha' : r A = r univ := by
    by_contra hne
    apply hn
    unfold pass at *
    rwa [no_effect h t (fun hi ↦ he (ha hi)) hne]
  exact le_antisymm (h.axioms.mono (subset_univ S)) (ha'.symm.trans_le (h.axioms.mono ha))

theorem detected_basis (h : Generic r e) (k : Generic s e) (ht : 0 < t)
    (hp : ∀ A : Finset E, A.card ≤ r univ + 1 → (pass t r A ↔ pass t s A))
    (he : e ∉ S) (hb : Basis r S) :
    s S = s univ := by
  have hc := hb.indep.symm.trans hb.span
  obtain ⟨h₁,h₂⟩ := basis_failure h ht he hb
  exact (spans_iff k ht he).mpr ⟨S,subset_rfl,(hp _ (by omega)).mp h₁,
    fun h' ↦ h₂ ((hp _ (by rw [card_insert_of_notMem he,hc])).mpr h')⟩

theorem rank_bound (h : Generic r e) (k : Generic s e) (ht : 0 < t)
    (hp : ∀ A : Finset E, A.card ≤ r univ + 1 → (pass t r A ↔ pass t s A)) :
    s univ ≤ r univ := by
  obtain ⟨S,hs,hi,hS⟩ := max_independent h.axioms (univ.erase e)
  have hb : Basis r S := ⟨hi,hS.trans h.old⟩
  have he : e ∉ S := fun hn ↦ notMem_erase _ _ (hs hn)
  rw [← detected_basis h k ht hp he hb,← hb.span,hb.indep]
  exact k.axioms.size _

theorem recover_indep (h : Generic r e) (k : Generic s e) (ht : 0 < t)
    (hf : s univ = r univ)
    (hp : ∀ A : Finset E, A.card ≤ r univ + 1 → (pass t r A ↔ pass t s A))
    (he : e ∉ S) (hi : Indep r S) : Indep s S := by
  obtain ⟨B,hB,ha,hb⟩ := Reconstruction.extend h.axioms hi h.old
  have he' : e ∉ B := fun hn ↦ notMem_erase e univ ((mem_union.mp (hb hn)).resolve_left he)
  have hx := mem_bases.mp hB
  exact indep_sub k.axioms
    ((detected_basis h k ht hp he' hx).trans (hf.trans (hx.span.symm.trans hx.indep))) ha

/-- No prior bound on the rank of the second matroid is required.
The distinguished element is the same label on the two sides. -/
theorem outcome_recovery (h : Generic r e) (k : Generic s e) (ht : 0 < t)
    (hp : ∀ A : Finset E, A.card ≤ r univ + 1 → (pass t r A ↔ pass t s A)) :
    r = s := by
  have hl := rank_bound h k ht hp
  have hp' : ∀ A : Finset E, A.card ≤ s univ + 1 → (pass t s A ↔ pass t r A) :=
    fun A hA ↦ (hp A (by omega)).symm
  have hf := le_antisymm hl (rank_bound k h ht hp')
  have old (A : Finset E) (he : e ∉ A) : r A = s A :=
    same_rank_of_indep h.axioms k.axioms fun _ hu ↦
      ⟨recover_indep h k ht hf hp (fun hv ↦ he (hu hv)),
       recover_indep k h ht hf.symm hp' (fun hv ↦ he (hu hv))⟩
  funext A
  by_cases he : e ∈ A
  · have hr := h.free _ (notMem_erase e A)
    have hs := k.free _ (notMem_erase e A)
    rw [insert_erase he] at hr hs
    have := old (A.erase e) (notMem_erase _ _)
    have := gain_le h.axioms e (A.erase e)
    have := gain_le k.axioms e (A.erase e)
    have := h.axioms.mono (erase_subset e A)
    have := k.axioms.mono (erase_subset e A)
    simp only [insert_erase he] at *
    omega
  exact old A he

end DegreeInvariants.Digits

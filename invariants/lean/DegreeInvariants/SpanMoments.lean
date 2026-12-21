module

public import DegreeInvariants.EulerHierarchy
public import DegreeInvariants.JointMoments

/-!
# Moments with no marker for the retained set

For a tuple of subsets, a retained set of fixed size need only
contain their union. Its number of choices is invariant under
any relabelling of the tuple. In particular full-rank normalized
likelihood counts need only one probe per moment factor.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Overlap
open Genus Finset

variable {I E F : Type} [Fintype I] [DecidableEq I]
    [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]
    {r : Finset E → ℕ} {s : Finset F → ℕ}

abbrev Weight := ℕ → ℕ → ℤ

def statistic (w : Weight) (r : Finset E → ℕ) (S : Finset E) : ℤ :=
  ∑ A ∈ S.powerset, w A.card (r A)

def mixedMoment (m : ℕ) (w : I → Weight) (r : Finset E → ℕ) : ℤ :=
  ∑ S : Finset E with S.card = m, ∏ i, statistic (w i) r S

def hosts (m : ℕ) (A : Tuple I E) :=
  univ.filter fun S : Finset E ↦ S.card = m ∧ ∀ i, A i ⊆ S

def part (m : ℕ) (w : I → Weight) (r : Finset E → ℕ) (A : Tuple I E) : ℤ :=
  ((hosts m A).card : ℤ) * ∏ i, w i (A i).card (r (A i))

omit [DecidableEq I] in
theorem hosts_aligned (m : ℕ) {A : Tuple I E} {B : Tuple I F}
    (h : Aligned r s A B) : (hosts m A).card = (hosts m B).card := by
  obtain ⟨⟨e,he⟩,_⟩ := h
  have hm (i : I) : (A i).map e.toEmbedding = B i := by
    ext x
    obtain ⟨y,rfl⟩ := e.surjective x
    simpa using he i y
  unfold hosts
  rw [← Fintype.card_subtype,← Fintype.card_subtype]
  apply Fintype.card_congr
  refine e.finsetCongr.subtypeEquiv (fun S ↦ ?_)
  simp only [Equiv.finsetCongr_apply,card_map,← hm,map_subset_map]

omit [DecidableEq I] in
theorem part_aligned (m : ℕ) (w : I → Weight) {A : Tuple I E} {B : Tuple I F}
    (h : Aligned r s A B) : part m w r A = part m w s B := by
  simp only [part,hosts_aligned m h,(aligned_align h).size,h.2]

theorem statistic_eq (w : Weight) (r : Finset E → ℕ) (S : Finset E) :
    statistic w r S = ∑ A : Finset E, if A ⊆ S then w A.card (r A) else 0 := by
  classical
  rw [statistic,← sum_filter]
  congr 1
  ext A
  simp

theorem moment_expand (m : ℕ) (w : I → Weight) (r : Finset E → ℕ) :
    mixedMoment m w r = ∑ A : Tuple I E, part m w r A := by
  simp only [mixedMoment,statistic_eq,Fintype.prod_sum]
  rw [sum_comm]
  refine sum_congr rfl fun A _ ↦ ?_
  let g (i : I) := w i (A i).card (r (A i))
  have eq (S : Finset E) :
      (∏ i, if A i ⊆ S then g i else 0) = if ∀ i, A i ⊆ S then ∏ i, g i else 0 := by
    split_ifs with h
    · simp [h]
    push Not at h
    obtain ⟨i,hi⟩ := h
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)
  change (∑ S : Finset E with S.card = m, ∏ i, if A i ⊆ S then g i else 0) = _
  simp_rw [eq]
  rw [← sum_filter,filter_filter,sum_const,nsmul_eq_mul]
  rfl

theorem overlap_moments (m : ℕ) (w : I → Weight) (h : poly I r = poly I s) :
    mixedMoment m w r = mixedMoment m w s := by
  rw [moment_expand,moment_expand]
  obtain ⟨e,he⟩ := poly_iff.mp h
  exact Fintype.sum_equiv e _ _ fun A ↦ part_aligned m w (he A)

def moment (k m : ℕ) (w : Weight) (r : Finset E → ℕ) : ℤ :=
  ∑ S : Finset E with S.card = m, statistic w r S ^ k

omit [DecidableEq I] [DecidableEq E] in
theorem constant_moment (m : ℕ) (w : Weight) (r : Finset E → ℕ) :
    mixedMoment m (fun _ : I ↦ w) r = moment (Fintype.card I) m w r := by
  simp [mixedMoment,moment,prod_const]

def spanning (h : ℕ) : Weight := fun j l ↦ if l = h then (-1:ℤ)^(h+j) else 0

def fullMoment (k m : ℕ) (r : Finset E → ℕ) : ℤ :=
  ∑ S : Finset E with S.card = m ∧ r S = r univ, endpoints 0 1 r S ^ k

theorem full_statistic (hr : RankAxioms r) (S : Finset E) :
    statistic (spanning (r univ)) r S =
      if r S = r univ then endpoints 0 1 r S else 0 := by
  rw [statistic]
  split_ifs with h
  · unfold endpoints
    refine sum_congr rfl fun A hA ↦ ?_
    rw [spanning,← h,one_pow,mul_one]
    split_ifs with he
    · rw [he,Nat.sub_self,pow_zero,mul_one]
    rw [zero_pow (by have := hr.mono (mem_powerset.mp hA); omega),mul_zero]
  have ht : r S < r univ := lt_of_le_of_ne (hr.mono (subset_univ S)) h
  exact sum_eq_zero fun A hA ↦ ite_eq_right (lt_of_le_of_lt (hr.mono (mem_powerset.mp hA)) ht).ne

theorem full_eq (hr : RankAxioms r) {k : ℕ} (hk : k ≠ 0) (m : ℕ) :
    fullMoment k m r = moment k m (spanning (r univ)) r := by
  simp only [fullMoment,moment,full_statistic hr,ite_pow,zero_pow hk]
  rw [← sum_filter,filter_filter]

/-- At level k one obtains every positive moment through order k of
the normalized likelihood count on full-rank restrictions of any size. -/
theorem integral_moments [Nonempty I] (hr : RankAxioms r) (hs : RankAxioms s)
    {h n : ℕ} (h₁ : r univ ≤ h) (h₂ : s univ ≤ h)
    (he : integral I n h r = integral I n h s)
    {j : ℕ} (hj : 0 < j) (hk : j ≤ Fintype.card I) (m : ℕ) :
    fullMoment j m r = fullMoment j m s := by
  have hp := (integral_iff (fun _ ↦ (hr.mono (subset_univ _)).trans h₁)
    (fun _ ↦ (hs.mono (subset_univ _)).trans h₂)).mp he
  obtain ⟨A,_,ha⟩ := (poly_match hp).covers univ
  obtain ⟨B,_,hb⟩ := (poly_match hp).symm.covers univ
  have hu : r univ = s univ := le_antisymm (ha.trans_le (hs.mono (subset_univ A)))
    (hb.trans_le (hr.mono (subset_univ B)))
  rw [full_eq hr hj.ne',full_eq hs hj.ne',← hu]
  have hq := poly_down (J := Fin j) hp (by simpa)
  simpa only [constant_moment,Fintype.card_fin] using
    overlap_moments m (fun _ ↦ spanning (r univ)) hq

end DegreeInvariants.Overlap

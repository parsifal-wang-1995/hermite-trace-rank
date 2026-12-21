module

public import DegreeInvariants.NextGenus

/-!
# The jump from one to two inputs

Both input sets are active triples. Their intersection is one point.
The two orders at the completely active block give the gap 2.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Genus
open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

def twoTarget (I : Type) [Fintype I] : Profile I
  | .inl _ => (3,2)
  | .inr (false,_) => (1,1)
  | .inr (true,_) => (5,3)

def twoStar (d : ℕ) (a : Equiv.Perm I) : Inputs I I d :=
  fun i => line d ∅ (a i)

variable {d : ℕ}

theorem twoStar_complete (a : Equiv.Perm I) :
    twoStar d a ∈ complete I d false (twoTarget I) := by
  apply mem_complete.mpr
  constructor
  · funext s
    rcases s with i|⟨b,e⟩
    · change ((line d ∅ (a i)).card,rank false (line d ∅ (a i))) = _
      rw [line_card,rank_of_hit (hit_line.mpr ⟨by simp [parity],notMem_empty _⟩)]
      rfl
    obtain ⟨i,j,ne,he⟩ := edge_pair e
    let A := twoStar d a
    have hA (l : I) : Hit false (A l) :=
      hit_line.mpr ⟨by simp [parity],notMem_empty _⟩
    have lt : A i ≠ A j := fun e' => ne (a.injective (line_eq e').2)
    have ht : (A i ∩ A j).card = 1 := by
      apply Nat.le_antisymm (hit_inter (hA i) (hA j) lt)
      exact card_pos.mpr ⟨center d ∅,mem_inter.mpr
        ⟨by simp [A,twoStar],by simp [A,twoStar]⟩⟩
    cases b
    · change ((both A e).card,rank false (both A e)) = _
      rw [both_pair _ he,rank_of_size false (by omega : (A i ∩ A j).card ≠ 3),ht]
      rfl
    have hu : (A i ∪ A j).card = 5 := by
      have t := card_union_add_card_inter (A i) (A j)
      rw [(hA i).card,(hA j).card,ht] at t
      omega
    change ((either A e).card,rank false (either A e)) = _
    rw [either_pair _ he,rank_of_size false (by omega : (A i ∪ A j).card ≠ 3),hu]
    rfl
  apply eq_univ_of_forall
  intro l
  obtain ⟨i,rfl⟩ := a.surjective l
  exact mem_visible.mpr ⟨∅,.inl i,rfl⟩

theorem complete_twoStar (hn : Fintype.card I = 2) {s : Bool} {A : Inputs I I d}
    (hA : A ∈ complete I d s (twoTarget I)) :
    s = false ∧ ∃ a : Equiv.Perm I, twoStar d a = A := by
  obtain ⟨eq,full⟩ := mem_complete.mp hA
  have hh (i : I) : Hit s (A i) :=
    (hit_iff_rank (congrArg Prod.fst (congrFun eq (.inl i)))).mpr
      (congrArg Prod.snd (congrFun eq (.inl i)))
  unfold Hit at hh
  choose F a hf ha hb using hh
  have sur : Function.Surjective a := by
    intro l
    obtain ⟨G,pos,he⟩ := mem_visible.mp
      (show l ∈ visible A by rw [full]; exact mem_univ _)
    rcases pos with i|⟨b,e⟩
    · change A i = _ at he
      rw [hb i] at he
      exact ⟨i,(line_eq he).2⟩
    have count := congrArg Prod.fst (congrFun eq (.inr (b,e)))
    change (query A (.inr (b,e))).card = _ at count
    rw [he,line_card] at count
    cases b <;> simp [twoTarget] at count
  have bij := (Fintype.bijective_iff_surjective_and_card a).mpr ⟨sur,rfl⟩
  have same (i j : I) : F i = F j := by
    by_cases h : i = j
    · rw [h]
    let e := edge i j h
    have hc : (both A e).card = 1 := congrArg Prod.fst (congrFun eq (.inr (false,e)))
    rw [both_pair A (show e.val = {i,j} from rfl)] at hc
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (A i ∩ A j).card by omega)
    rw [hb i,hb j] at hx
    exact (line_through (mem_inter.mp hx).1).symm.trans (line_through (mem_inter.mp hx).2)
  have hem (i : I) : F i = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨j,rfl⟩ := sur x
    rw [same i j] at hx
    exact ha j hx
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by omega)
  constructor
  · rw [← hf i,hem]
    rfl
  exact ⟨Equiv.ofBijective a bij, funext fun i => by rw [hb i,hem]; rfl⟩

theorem two_gap (d : ℕ) (hn : Fintype.card I = 2) :
    freq (rank (L := I) (d := d) false) (twoTarget I) =
      freq (rank (L := I) (d := d) true) (twoTarget I) + 2 := by
  classical
  apply gap_of_complete
  · have inj : Function.Injective (twoStar (I := I) d) := by
      intro a b h
      exact Equiv.ext fun i => (line_eq (congrFun h i)).2
    have eq : complete I d false (twoTarget I) = univ.image (twoStar (I := I) d) := by
      ext A
      constructor
      · intro hA
        obtain ⟨_,a,rfl⟩ := complete_twoStar hn hA
        exact mem_image.mpr ⟨a,mem_univ _,rfl⟩
      intro hA
      obtain ⟨a,_,rfl⟩ := mem_image.mp hA
      exact twoStar_complete a
    rw [eq,card_image_of_injective _ inj,card_univ,Fintype.card_perm,hn]
    rfl
  apply eq_empty_of_forall_notMem
  intro A hA
  exact Bool.noConfusion (complete_twoStar hn hA).1

end DegreeInvariants.Genus

module

public import DegreeInvariants.SpanMoments

/-!
# Packing all candidate labels into the smallest possible restriction

Let t be the number of labels. Any ordered t-tuple that uses all
labels has two different private points per label. A containing set
of size 2t+1 forces all centers to coincide and is then unique.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Overlap
open Genus Finset

variable {L : Type} [Fintype L] [DecidableEq L] {d : ℕ}

def width (L : Type) [Fintype L] := 2 * Fintype.card L + 1

def packet (d : ℕ) (f : L → Finset L) (F : Finset L) : Finset (Ground L d) :=
  insert (center d F) (univ.image (fun q : L × Bool ↦ tip d (f q.1) q.1 q.2))

@[simp] theorem center_packet (f : L → Finset L) (F G : Finset L) :
    center d G ∈ packet d f F ↔ G = F := by
  simp [packet,tip,center]

theorem packet_card (d : ℕ) (f : L → Finset L) (F : Finset L) :
    (packet d f F).card = width L := by
  have hi : Function.Injective (fun q : L × Bool ↦ tip d (f q.1) q.1 q.2) := by
    intro x y h
    simp [tip] at h
    exact h.2
  rw [packet,card_insert_of_notMem (by simp [center,tip]),
    card_image_of_injective _ hi,card_univ,Fintype.card_prod,Fintype.card_bool,width,mul_comm]

omit [Fintype L] in
theorem line_mem_of_cover (f : L → Finset L) (S : Finset (Ground L d))
    (hh : ∀ e, line d (f e) e ⊆ S) (e : L) : center d (f e) ∈ S :=
  hh e (by simp)

theorem packet_eq (f : L → Finset L) (S : Finset (Ground L d))
    (hc : S.card = width L) (hh : ∀ e, line d (f e) e ⊆ S) (e : L) :
    packet d f (f e) = S := by
  refine eq_of_subset_of_card_le (insert_subset (line_mem_of_cover f S hh e) ?_)
    (by rw [hc,packet_card])
  intro x hx
  obtain ⟨q,_,rfl⟩ := mem_image.mp hx
  exact hh q.1 (by simp)

abbrev Index (L : Type) := Finset L × Equiv.Perm L

def bundle (d : ℕ) (p : Index L) : Inputs L L d := fun i ↦ line d p.1 (p.2 i)

theorem bundle_complete (d : ℕ) (p : Index L) : seen (bundle d p) = univ := by
  apply eq_univ_of_forall
  intro e
  obtain ⟨i,rfl⟩ := p.2.surjective e
  exact mem_seen.mpr ⟨i,p.1,rfl⟩

omit [Fintype L] in
theorem bundle_injective [Nonempty L] (d : ℕ) :
    Function.Injective (bundle (L := L) d) := by
  intro p q he
  obtain ⟨i⟩ := ‹Nonempty L›
  exact Prod.ext (line_eq (congrFun he i)).1
    (Equiv.ext fun j ↦ (line_eq (congrFun he j)).2)

theorem bundle_host [Nonempty L] (d : ℕ) (p : Index L) :
    (hosts (width L) (bundle d p)).card = 1 := by
  obtain ⟨e⟩ := ‹Nonempty L›
  apply card_eq_one.mpr
  refine ⟨packet d (fun _ ↦ p.1) p.1,?_⟩
  ext S
  simp only [hosts,mem_filter,mem_univ,true_and,mem_singleton]
  constructor
  · rintro ⟨hc,ha⟩
    refine (packet_eq (fun _ ↦ p.1) S hc (fun i ↦ ?_) e).symm
    obtain ⟨j,rfl⟩ := p.2.surjective i
    exact ha j
  rintro rfl
  refine ⟨packet_card _ _ _,fun i ↦ ?_⟩
  intro x hx
  simp only [bundle,line,mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl|rfl
  · exact mem_insert_self _ _
  · exact mem_insert_of_mem (mem_image.mpr ⟨(p.2 i,false),mem_univ _,rfl⟩)
  exact mem_insert_of_mem (mem_image.mpr ⟨(p.2 i,true),mem_univ _,rfl⟩)

theorem complete_bundle [Nonempty L] {A : Inputs L L d}
    (ha : seen A = univ) (hs : (hosts (width L) A).Nonempty) : ∃ p, bundle d p = A := by
  have hx (e : L) : ∃ i F, A i = line d F e :=
    mem_seen.mp (ha ▸ mem_univ e)
  choose a f h using hx
  have hi : Function.Injective a := fun e l hel ↦
    (line_eq ((h e).symm.trans ((congrArg A hel).trans (h l)))).2
  let b : Equiv.Perm L := Equiv.ofBijective a
    ((Fintype.bijective_iff_injective_and_card a).mpr ⟨hi,rfl⟩)
  obtain ⟨S,hS⟩ := hs
  obtain ⟨hc,hsub⟩ := (mem_filter.mp hS).2
  have hh (e : L) : line d (f e) e ⊆ S := by rw [← h]; exact hsub (a e)
  obtain ⟨l⟩ := ‹Nonempty L›
  have he (e : L) : f e = f l := by
    apply (center_packet (d := d) f (f l) (f e)).mp
    rw [packet_eq f S hc hh l]
    exact line_mem_of_cover f S hh e
  refine ⟨(f l,b.symm),?_⟩
  funext i
  obtain ⟨e,rfl⟩ := b.surjective i
  change line d (f l) (b.symm (b e)) = A (a e)
  rw [b.symm_apply_apply,h,he e]

end DegreeInvariants.Overlap

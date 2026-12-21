module

public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.Linarith

/-!
# Peeling the odd compressed profile

The unramified data visible to one of two different-sized cyclic
branches are those outside a fixed subgroup of residues. An odd
profile has at least three translates at each new generator.
The first and second translates identify any generator that might
be hidden inside the subgroup. The shape hypotheses are explicitly
separated from the reconstruction.
-/

@[expose] public section
namespace DegreeInvariants.OddPackets
open Finset

def Atom (A : Finset ℕ) (b : ℕ) :=
    b ∈ A ∧ 0 < b ∧
    ∀ x ∈ A, ∀ y ∈ A, x < b → y < b → x+y ≠ b

/-- A finite Apéry set whose digit expansions have odd radices. -/
structure Packet (c : ℕ) (A : Finset ℕ) : Prop where
  zero : 0 ∈ A
  residues : ∀ x ∈ A, ∀ y ∈ A, x ≡ y [MOD c] → x = y
  carry : ∀ x ∈ A, ∀ y ∈ A, ∃ z ∈ A, z ≤ x+y ∧ z ≡ x+y [MOD c]
  before : ∀ b, Atom A b → ∃ d, d ∣ c ∧ ∀ x ∈ A, d ∣ x ↔ x < b
  first : ∀ b, Atom A b → ∀ x, x < b → (b+x ∈ A ↔ x ∈ A)
  second : ∀ b, Atom A b → ∀ x ∈ A, x < b → b+(b+x) ∈ A

variable {A B : Finset ℕ} {c d b k : ℕ}

def Hidden (d : ℕ) (A B : Finset ℕ) : Prop :=
    ∀ x, ¬d ∣ x → (x ∈ A ↔ x ∈ B)

theorem visible_atom (hd : b ∈ A) (h : ¬d ∣ b)
    (ht : ∀ x ∈ A, ¬d ∣ x → b ≤ x) : Atom A b := by
  have hz : b ≠ 0 := by rintro rfl; exact h (dvd_zero d)
  refine ⟨hd,Nat.pos_of_ne_zero hz,?_⟩
  intro x hx y hy hxb hyb he
  have h₁ : d ∣ x := by_contra fun hn ↦ hxb.not_ge (ht x hx hn)
  have h₂ : d ∣ y := by_contra fun hn ↦ hyb.not_ge (ht y hy hn)
  exact h (he ▸ Nat.dvd_add h₁ h₂)

theorem first_atom (ha : Packet c A) (hb : Packet c B)
    (mem : b ∈ A) (absent : b ∉ B)
    (past : ∀ x, x < b → (x ∈ A ↔ x ∈ B)) : Atom A b := by
  have hz : b ≠ 0 := by rintro rfl; exact absent hb.zero
  refine ⟨mem,Nat.pos_of_ne_zero hz,?_⟩
  intro x hx y hy hxb hyb he
  obtain ⟨z,hz',hle,heq⟩ := hb.carry x ((past x hxb).mp hx) y ((past y hyb).mp hy)
  rw [he] at hle heq
  have lt := lt_of_le_of_ne hle (fun e ↦ absent (e ▸ hz'))
  exact lt.ne (ha.residues z ((past z lt).mpr hz') b mem heq)

theorem next_atom (ha : Packet c A) (hb : Packet c B) (atom : Atom A b)
    (u : b < k) (mem : k ∈ B)
    (past : ∀ x, x < b → (x ∈ A ↔ x ∈ B))
    (next : ∀ x ∈ B, b ≤ x → k ≤ x) : Atom B k := by
  obtain ⟨h,hd,hh⟩ := ha.before b atom
  refine ⟨mem,by omega,?_⟩
  intro x hx y hy hxk hyk he
  have hxb : x < b := lt_of_not_ge fun hx' ↦ hxk.not_ge (next x hx hx')
  have hyb : y < b := lt_of_not_ge fun hy' ↦ hyk.not_ge (next y hy hy')
  have ha₁ := (past x hxb).mpr hx
  have ha₂ := (past y hyb).mpr hy
  obtain ⟨z,hz,_,hz'⟩ := ha.carry x ha₁ y ha₂
  have hxy : h ∣ x+y := Nat.dvd_add ((hh x ha₁).mpr hxb) ((hh y ha₂).mpr hyb)
  have hzz : h ∣ z := Nat.modEq_zero_iff_dvd.mp
    ((hz'.of_dvd hd).trans (Nat.modEq_zero_iff_dvd.mpr hxy))
  have lt := (hh z hz).mp hzz
  rw [he] at hz'
  have := hb.residues z ((past z lt).mp hz) k mem hz'
  omega

theorem no_missing (ha : Packet c A) (hb : Packet c B)
    (H : Hidden d A B)
    (vis : ∃ a ∈ A, ¬d ∣ a)
    (mem : b ∈ A) (absent : b ∉ B)
    (past : ∀ x, x < b → (x ∈ A ↔ x ∈ B)) : False := by
  have hdb : d ∣ b := by_contra fun h ↦ absent ((H b h).mp mem)
  have hna : (A.filter fun x ↦ ¬d ∣ x).Nonempty := by
    obtain ⟨a,ha',h⟩ := vis
    exact ⟨a,mem_filter.mpr ⟨ha',h⟩⟩
  obtain ⟨a,hm,hmin⟩ := exists_min_image _ id hna
  obtain ⟨ha',hda⟩ := mem_filter.mp hm
  have hb' := (H a hda).mp ha'
  have least (x : ℕ) (hx : x ∈ A) (hd : ¬d ∣ x) : a ≤ x :=
    hmin x (mem_filter.mpr ⟨hx,hd⟩)
  have least' (x : ℕ) (hx : x ∈ B) (hd : ¬d ∣ x) : a ≤ x :=
    least _ ((H x hd).mpr hx) hd
  have visible (y : ℕ) (hy : d ∣ y) : ¬d ∣ y+a :=
    fun h ↦ hda ((Nat.dvd_add_iff_right hy).mpr h)
  have earlier : a < b := by
    rcases lt_trichotomy a b with e|e|e
    · exact e
    · exact (hda (e ▸ hdb)).elim
    have h₁ := ha.first a (visible_atom ha' hda least) b e
    have h₂ := hb.first a (visible_atom hb' hda least') b e
    have ht := (H (b+a) (visible b hdb)).mp (by rw [add_comm]; exact h₁.mpr mem)
    rw [add_comm] at ht
    exact (absent (h₂.mp ht)).elim
  have atom := first_atom ha hb mem absent past
  have ht := (H (b+a) (visible b hdb)).mp ((ha.first b atom a earlier).mpr ha')
  have ne : (B.filter fun x ↦ b ≤ x).Nonempty :=
    ⟨b+a,mem_filter.mpr ⟨ht,by omega⟩⟩
  obtain ⟨k,hk,hlo⟩ := exists_min_image _ id ne
  obtain ⟨hkb,hl⟩ := mem_filter.mp hk
  have next (x : ℕ) (hx : x ∈ B) (hd : b ≤ x) : k ≤ x :=
    hlo x (mem_filter.mpr ⟨hx,hd⟩)
  have h₃ := next (b+a) ht (by omega)
  have hbk : b < k := lt_of_le_of_ne hl (fun he ↦ absent (he.symm ▸ hkb))
  have ak := next_atom ha hb atom hbk hkb past next
  have ek : k = b+a := by
    by_contra hne
    have smaller : k-b < a := by omega
    have hk' : d ∣ k := by
      by_contra hnk
      have h₄ := (H k hnk).mpr hkb
      have eq : b+(k-b) = k := by omega
      have hak := (ha.first b atom (k-b) (by omega)).mp (eq.symm ▸ h₄)
      exact smaller.not_ge (least _ hak (fun h ↦ hnk (eq ▸ Nat.dvd_add hdb h)))
    have rem := (hb.first k ak (b+a-k) (by omega)).mp
      (show k+(b+a-k) ∈ B by rw [Nat.add_sub_of_le h₃]; exact ht)
    have hrem : ¬d ∣ b+a-k := by
      intro h
      have h' := Nat.dvd_add hk' h
      rw [Nat.add_sub_of_le h₃] at h'
      exact visible b hdb h'
    have := least' _ rem hrem
    omega
  have ht' := ha.second b atom a ha' earlier
  have hs : ¬d ∣ b+(b+a) := fun h ↦ visible b hdb ((Nat.dvd_add_iff_right hdb).mpr h)
  have h₄ := (H _ hs).mp ht'
  apply absent
  exact (hb.first k ak b hbk).mp (by rw [ek,add_comm (b+a) b];exact h₄)

theorem recover (ha : Packet c A) (hb : Packet c B) (H : Hidden d A B)
    (vis : ∃ a ∈ A, ¬d ∣ a) : A = B := by
  by_contra h
  let S := (A ∪ B).filter (fun i ↦ ¬ (i ∈ A ↔ i ∈ B))
  have hn : S.Nonempty := by
    by_contra he
    apply h
    ext x
    by_contra Hx
    have : x ∈ A ∪ B := by rw [mem_union]; tauto
    exact he ⟨x,mem_filter.mpr ⟨this,Hx⟩⟩
  obtain ⟨b,mem,least⟩ := exists_min_image _ id hn
  have past (x : ℕ) (hx : x < b) : x ∈ A ↔ x ∈ B := by
    by_contra he
    have hu : x ∈ A ∪ B := by rw [mem_union];tauto
    exact hx.not_ge (least x (mem_filter.mpr ⟨hu,he⟩))
  have hf := (mem_filter.mp mem).2
  by_cases he : b ∈ A
  · exact no_missing ha hb H vis he (fun h' ↦ hf (iff_of_true he h')) past
  have hk : b ∈ B := (mem_union.mp (mem_filter.mp mem).1).resolve_left he
  obtain ⟨a,h₁,h₂⟩ := vis
  exact no_missing hb ha (fun x hx ↦ (H x hx).symm) ⟨a,(H _ h₂).mp h₁,h₂⟩ hk he
    (fun x hx ↦ (past x hx).symm)

end DegreeInvariants.OddPackets

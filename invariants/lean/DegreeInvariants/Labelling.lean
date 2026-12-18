module

public import Mathlib.Data.Fintype.Quotient
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Numbering the leaves of homogeneous nested partitions

At each refinement all parents have the same number of children.
Append the child number as the next digit, preserving all earlier
residues. No cyclic action on the leaves is required.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Three

/-- Homogeneity means that one system of permutations is transitive
and preserves every level. Level t+1 is finer than level t. -/
structure Levels (X : Type) where
  rel : ℕ → Setoid X
  finer : ∀ t x y, rel (t+1) x y → rel t x y
  hom : ∀ x y, ∃ e : X ≃ X, e x = y ∧ ∀ t a b, rel t a b ↔ rel t (e a) (e b)

namespace Levels
variable {X : Type} (L : Levels X)

def classes (t : ℕ) : ℕ := Nat.card (Quotient (L.rel t))

private def parent (t : ℕ) : Quotient (L.rel (t+1)) → Quotient (L.rel t) :=
  Quotient.map id (fun _ _ => L.finer t _ _)

private theorem uniform (t : ℕ) (x y : Quotient (L.rel t)) :
    Nonempty ({a // L.parent t a = x} ≃ {a // L.parent t a = y}) := by
  obtain ⟨u,rfl⟩ := Quotient.mk_surjective x
  obtain ⟨v,rfl⟩ := Quotient.mk_surjective y
  obtain ⟨e,he,perm⟩ := L.hom u v
  refine ⟨Equiv.subtypeEquiv (Quotient.congr e (perm (t+1))) ?_⟩
  intro a
  obtain ⟨w,rfl⟩ := Quotient.mk_surjective a
  change (Quotient.mk (L.rel t) w = Quotient.mk _ u) ↔
    Quotient.mk (L.rel t) (e w) = Quotient.mk _ v
  rw [Quotient.eq,Quotient.eq,← he]
  exact perm t w u

variable [Nonempty X] [Finite X]

theorem positive (t : ℕ) : 0 < L.classes t := by
  have : Nonempty (Quotient (L.rel t)) := ⟨Quotient.mk _ (Classical.arbitrary X)⟩
  exact Nat.card_pos

private theorem number_children (t : ℕ)
    (a : Quotient (L.rel t) ≃ Fin (L.classes t)) :
    L.classes t ∣ L.classes (t+1) ∧
      ∃ b : Quotient (L.rel (t+1)) ≃ Fin (L.classes (t+1)),
      ∀ x, (b x).val % L.classes t = (a (L.parent t x)).val := by
  let r := Classical.arbitrary X
  let P := Quotient.mk (L.rel t) r
  let Fib := fun x => {y // L.parent t y = x}
  let k := Nat.card (Fib P)
  have ne : Nonempty (Fib P) := ⟨⟨Quotient.mk _ r,rfl⟩⟩
  let b₀ : Fib P ≃ Fin k := Nat.equivFinOfCardPos Nat.card_pos.ne'
  let b (x) : Fib x ≃ Fin k := (Classical.choice (L.uniform t x P)).trans b₀
  let f := (Equiv.sigmaFiberEquiv (L.parent t)).symm.trans
    (Equiv.sigmaCongrRight (β₁ := Fib) (β₂ := fun _ => Fin k) b)
  let e := ((f.trans (Equiv.sigmaEquivProd _ _)).trans (Equiv.prodComm _ _)).trans
    (Equiv.prodCongr (Equiv.refl _) a)
  let g := e.trans finProdFinEquiv
  have count : L.classes (t+1) = k * L.classes t :=
    (Nat.card_congr g).trans (Nat.card_fin _)
  refine ⟨⟨k,count.trans (mul_comm ..)⟩,g.trans (finCongr count.symm),fun x => ?_⟩
  change ((a (L.parent t x)).val + L.classes t * (b _ ⟨x,rfl⟩).val) % L.classes t = _
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (a _).isLt]

omit [Nonempty X] [Finite X] in
private theorem last_level (t : ℕ) (b : Quotient (L.rel t) ≃ Fin (L.classes t)) (x y : X) :
    L.rel t x y ↔ (b (Quotient.mk _ x)).val % L.classes t =
      (b (Quotient.mk _ y)).val % L.classes t := by
  rw [Nat.mod_eq_of_lt (b _).isLt,Nat.mod_eq_of_lt (b _).isLt,
    ← Fin.ext_iff,b.injective.eq_iff,Quotient.eq]

theorem compatible (m : ℕ) :
    ∃ a : Quotient (L.rel m) ≃ Fin (L.classes m), ∀ t ≤ m,
      L.classes t ∣ L.classes m ∧ ∀ x y,
        L.rel t x y ↔ (a (Quotient.mk _ x)).val % L.classes t =
          (a (Quotient.mk _ y)).val % L.classes t := by
  induction m with
  | zero =>
    refine ⟨Nat.equivFinOfCardPos (L.positive 0).ne',fun t h => ?_⟩
    obtain rfl := Nat.eq_zero_of_le_zero h
    exact ⟨dvd_refl _,L.last_level _ _⟩
  | succ m ih =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨dv,b,hb⟩ := L.number_children m a
    refine ⟨b,fun t ht => ?_⟩
    rcases Nat.eq_or_lt_of_le ht with rfl | hlt
    · exact ⟨dvd_refl _,L.last_level _ _⟩
    obtain ⟨de,prev⟩ := ha t (Nat.le_of_lt_succ hlt)
    refine ⟨de.trans dv,fun x y => ?_⟩
    rw [← Nat.mod_mod_of_dvd _ de,← Nat.mod_mod_of_dvd (b (Quotient.mk _ y)).val de,hb,hb]
    exact prev x y

/-- A simultaneous residue labeling all the way to the singleton level. -/
theorem label {n m : ℕ} (sz : Nat.card X = n) (endLevel : ∀ x y, L.rel m x y → x = y) :
    ∃ e : X ≃ Fin n, ∀ t ≤ m, L.classes t ∣ n ∧ ∀ x y,
      L.rel t x y ↔ (e x).val % L.classes t = (e y).val % L.classes t := by
  have bij : Function.Bijective (Quotient.mk (L.rel m)) :=
    ⟨fun x y h => endLevel x y (Quotient.exact h), Quotient.mk_surjective⟩
  let p := Equiv.ofBijective _ bij
  have size : L.classes m = n := (Nat.card_congr p).symm.trans sz
  obtain ⟨a,ha⟩ := L.compatible m
  refine ⟨(p.trans a).trans (finCongr size),fun t ht => ⟨?_,(ha t ht).2⟩⟩
  exact size ▸ (ha t ht).1

end Levels
end DegreeInvariants.Three

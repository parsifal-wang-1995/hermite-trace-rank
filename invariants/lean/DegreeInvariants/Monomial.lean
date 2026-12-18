module

public import DegreeInvariants.NoPole

/-!
# From one rational sheet to a common integral rescaling

Once numerator and denominator are monomials, evaluate at 1 and take
the lowest powers at 0. The two sets of identities lift under the same
coefficient deformations. The no-subsum theorem makes all powers equal.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Sheets
open Polynomial TrivSqZeroExt
variable {F I : Type*} [Field F] {J : I → Type*}

private theorem only_zero [IsAlgClosed F] (P : F[X]) (hp : P ≠ 0)
    (no : ∀ r : F, r ≠ 0 → eval r P ≠ 0) :
    ∃ a : F, ∃ p : ℕ, a ≠ 0 ∧ P = X^p * C a := by
  refine ⟨P.leadingCoeff, P.roots.card,leadingCoeff_ne_zero.mpr hp,?_⟩
  have roots : P.roots = Multiset.replicate P.roots.card 0 := by
    refine Multiset.eq_replicate_of_mem fun r hr => ?_
    by_contra bad
    exact no r bad ((mem_roots hp).mp hr)
  refine (IsAlgClosed.splits P).eq_prod_roots.trans ?_
  conv_lhs => rw [roots,Multiset.map_replicate,Multiset.prod_replicate,map_zero,sub_zero]
  rw [mul_comm]

variable [Fintype I] [∀ i, Fintype (J i)]
namespace Data
variable (D : Data F J)

/-- Independent translations of supports and shifts of all weights in
one equation have been allowed, so nonnegative entries suffice. -/
def rescalable (w : ∀ i, J i → ℕ) : Prop :=
  ∃ b v : I → ℤ, ∀ i j, (w i j : ℤ) = b i + ∑ k, (D.α i j k : ℤ) * v k

variable {D} {w : ∀ i, J i → ℕ} {h : ℕ} {P Q : I → F[X]}

private theorem at_one (sol : D.cleared w h P Q)
    {p q : I → ℕ} {a b : I → F} (u : ∀ i, P i = X ^ p i * C (a i))
    (v : ∀ i, Q i = X ^ q i * C (b i)) (φ : F →+* TrivSqZeroExt F F) :
    D.lifted (fun _ => Finset.univ) (fun _ _ => 1) φ
      (fun i => φ (a i) ^ h) (fun i => φ (b i) ^ h) := by
  let g := eval₂RingHom φ 1
  have gc : ∀ x, g (C x) = φ x := fun _ => eval₂_C _ _
  have gx : g X = 1 := eval₂_X _ _
  have hp : ∀ i, g (P i) = φ (a i) := by
    intro i
    rw [u,map_mul,gc,map_pow,gx,one_pow,one_mul]
  have hq : ∀ i, g (Q i) = φ (b i) := by
    intro i
    rw [v,map_mul,gc,map_pow,gx,one_pow,one_mul]
  intro i
  have raw := congrArg g (sol i)
  rw [map_sum,map_zero] at raw
  refine Eq.trans (Finset.sum_congr rfl ?_) raw
  intro j _
  rw [map_mul,gc,map_pow,map_mul,map_pow,gx,one_pow,one_mul,term_map,inl_one,mul_one]
  simp only [hp,hq]

variable [∀ i, Nonempty (J i)]

theorem cleared.of_monomials (sol : D.cleared w h P Q) (gen : Vary D.c) (hh : 0 < h)
    {p q : I → ℕ} {a b : I → F} (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0)
    (u : ∀ i, P i = X ^ p i * C (a i)) (v : ∀ i, Q i = X ^ q i * C (b i)) :
    D.rescalable w := by
  obtain ⟨d,lo,hs⟩ := has_face (D.level w 1 p q)
  have all := no_subsum gen (p := fun i => a i ^ h) (q := fun i => b i ^ h)
    (fun i => pow_ne_zero _ (ha i)) (fun i => pow_ne_zero _ (hb i))
    (b := fun _ _ => 1) (fun _ _ => one_ne_zero) hs (by
      intro φ base
      let g := eval₂RingHom φ 0
      have gc : ∀ x, g (C x) = φ x := fun _ => eval₂_C _ _
      have kill : g X ^ h = 0 := by rw [show g X = 0 from eval₂_X _ _, zero_pow hh.ne']
      have gz : g 1 = inl 1 := by rw [map_one,inl_one]
      refine ⟨fun i => φ (a i) ^ h, fun i => φ (b i) ^ h, fun i => ?_, fun i => ?_,
        ?_, at_one sol u v φ⟩
      · rw [fst_pow,base]
      · rw [fst_pow,base]
      · have lift := sol.initial_rows X_ne_zero (by simp) u v lo φ g gc kill gz
        simpa only [one_pow, gc] using lift)
  refine ⟨fun i => (d i:ℤ) - ∑ v, (D.d v : ℤ) * q v, fun v => (q v:ℤ) - p v, fun i j => ?_⟩
  have eq := (Finset.mem_filter.mp (all i j)).2
  simp only [level,one_mul] at eq
  have e := congrArg Nat.cast (α := ℕ) (β := ℤ) eq
  rw [Nat.cast_add, height_cast (D.bound i j)] at e
  have neg : (∑ v, (D.α i j v:ℤ) * ((q v:ℤ) - p v)) =
      - ∑ v, (D.α i j v:ℤ) * ((p v:ℤ) - q v) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  dsimp only
  rw [neg, ← e]
  ring

/-- Direct proof of the rational-sheet obstruction, without mixed volumes,
component counts or an assumption about simplicity of a face. -/
theorem cleared.rigidity [CharZero F] [IsAlgClosed F] (sol : D.cleared w h P Q)
    (gen : Vary D.c) (hh : 2 ≤ h) (hp : ∀ i, P i ≠ 0) (hq : ∀ i, Q i ≠ 0)
    (red : ∀ i, IsCoprime (P i) (Q i)) : D.rescalable w := by
  choose a p ha u using fun i => only_zero (P i) (hp i) (fun _ hr =>
    (sol.nonzero_at gen hh hp hq red hr i).1)
  choose b q hb v using fun i => only_zero (Q i) (hq i) (fun _ hr =>
    (sol.nonzero_at gen hh hp hq red hr i).2)
  exact sol.of_monomials gen (by omega) ha hb u v

end Data
end DegreeInvariants.Sheets

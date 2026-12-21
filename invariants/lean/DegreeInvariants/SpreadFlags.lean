module

public import DegreeInvariants.TriangularPowers
public import DegreeInvariants.PriceCells

/-!
# Diagonal extraction with arbitrary integer multiplicities

Choose one distinguished copy of every label. The matching rows
give a triangular presentation on the larger set of labels. Using
each choice uniformly makes the contribution of a block of m copies
proportional to the square root of m.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Grid
open Diagonal Three Finset

variable {O I J : Type} [CommRing O] [Fintype I] [Fintype J]
  {g : Integral O} {z : O} {V : Matrix I J O} {U : Matrix J J O}

abbrev Copies (m : J → ℕ) := Σ i, Fin (m i)
def spread (V : Matrix I J O) (m : J → ℕ) : Matrix I (Copies m) O :=
  V.submatrix id Sigma.fst

def chosen {m : J → ℕ} (U : Matrix J J O) (s : ∀ i, Fin (m i)) :
    Matrix (Copies m) (Copies m) O :=
  Matrix.of fun i j ↦ if i.2 = s i.1 then U i.1 j.1 else 0

omit [Fintype J] in
theorem flag_selected (h : Flag V U) {m : J → ℕ} (s : ∀ i, Fin (m i)) :
    Flag (spread V m) (chosen U s) := by
  obtain ⟨L,hL⟩ := h.rows
  obtain ⟨r,hr⟩ := h.height
  constructor
  · let A : Matrix (Copies m) I O :=
      Matrix.of fun i j ↦ if i.2 = s i.1 then L i.1 j else 0
    refine ⟨A,?_⟩
    ext i j
    by_cases e : i.2 = s i.1
    · rw [← hL]
      simp [Matrix.mul_apply,spread,A,chosen,e]
    simp [Matrix.mul_apply,spread,A,chosen,e]
  refine ⟨fun i ↦ 2*r i.1 + if i.2 = s i.1 then 0 else 1,?_⟩
  rintro ⟨i,a⟩ ⟨j,b⟩ hh
  simp only [chosen,Matrix.of_apply] at hh
  have ha : a = s i := by by_contra hn; simp [hn] at hh
  rw [ite_eq_left ha] at hh
  rcases hr _ _ hh with e|lt
  · subst j
    by_cases hb : b = s i
    · subst a; subst b; exact .inl rfl
    exact .inr (by simp [ha,hb])
  right
  simp only [ha,ite_true]
  split_ifs <;> omega

theorem equal_copies (p : Laws g z) (h : Flag V U) (m : J → ℕ) (hm : ∀ j, 0 < m j) :
    (∑ j, Real.sqrt (m j * g.val (U j j)))^2 ≤ p.val (copy (spread V m)) := by
  classical
  let N := ∏ j, m j
  let d := fun j ↦ ∏ k ∈ univ.erase j, m k
  have hN : 0 < N := prod_pos fun i _ ↦ hm i
  have hd (j) : m j * d j = N := mul_prod_erase _ m (mem_univ j)
  let e (j) : Fin N ≃ Fin (m j) × Fin (d j) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_prod,Fintype.card_fin,
      Fintype.card_fin,Fintype.card_fin,hd])
  let select (k : Fin N) (j : J) := (e j k).1
  let H (k : Fin N) := chosen U (select k)
  have expand (j : J) (i : Fin (m j)) :
      (∑ k, g.val (H k ⟨j,i⟩ ⟨j,i⟩)) = (d j:ℝ)*g.val (U j j) := by
    let f : Fin (m j) × Fin (d j) → ℝ := fun l ↦ if l.1 = i then g.val (U j j) else 0
    rw [Fintype.sum_equiv (e j) _ f]
    · rw [Fintype.sum_prod_type,Fintype.sum_eq_single i]
      · simp [f]
      intro l hl
      simp [f,hl]
    intro k
    by_cases he : i = (e j k).1
    · simp [H,chosen,select,f,he]
    simp [H,chosen,select,f,he,Ne.symm he,g.zero]
  have eq : (∑ x, Real.sqrt (∑ k, g.val (H k x x))) =
      Real.sqrt (N:ℝ) * ∑ j, Real.sqrt (m j * g.val (U j j)) := by
    rw [Fintype.sum_sigma,Finset.mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    simp only [expand,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [← hd j,Nat.cast_mul,Real.sqrt_mul (Nat.cast_nonneg _),
      Real.sqrt_mul (Nat.cast_nonneg _),Real.sqrt_mul (Nat.cast_nonneg _)]
    have eq := Real.sq_sqrt (Nat.cast_nonneg (m j) (α := ℝ))
    linear_combination -(Real.sqrt (d j) * Real.sqrt (g.val (U j j)))*eq
  have hle := p.lower (spread V m) H (fun k ↦ flag_selected h (select k))
  rw [eq,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),Fintype.card_fin,mul_comm (p.val _)] at hle
  exact (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr hN : 0 < (N:ℝ))).mp hle

end DegreeInvariants.Grid

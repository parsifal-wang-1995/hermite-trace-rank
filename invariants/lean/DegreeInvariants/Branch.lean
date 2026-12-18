module

public import DegreeInvariants.Hierarchy
public import DegreeInvariants.Newton

/-!
# A block of conjugates over a discrete valuation ring

The code is calculated from the powers of π dividing differences.
There is no ordering or elementary-divisor hypothesis. Transitivity
and the trivial residue action supply homogeneity and a common center.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Three
open Classical

/-- The input data used from one totally ramified branch and its
splitting ring. Step is the valuation of the splitting uniformizer in
the normalization fixed for the whole comparison. -/
structure Branch (n : ℕ) (O k G : Type) [CommRing O] [Field k] [Group G]
    [MulAction G (Fin n)] where
  pos : 0 < n
  step : ℚ
  stepPos : 0 < step
  π : O
  nz : π ≠ 0
  red : O →+* k
  zero : red π = 0
  lift : ∀ a, red a ≠ 0 → IsUnit a
  discrete : ∀ a : O, a ≠ 0 → ∃ j : ℕ, ∃ u : O, IsUnit u ∧ a = π ^ j * u
  θ : Fin n → O
  distinct : Function.Injective θ
  σ : G → O →+* O
  fixed : ∀ g x, red (σ g x) = red x
  uniform : ∀ g, ∃ d, d * σ g π = π
  perm : ∀ g i, σ g (θ i) = θ (g • i)
  trans : ∀ x y : Fin n, ∃ g : G, g • x = y

namespace Branch
variable {n : ℕ} {O k G : Type} [CommRing O] [Field k] [Group G] [MulAction G (Fin n)]
  (B : Branch n O k G)

theorem nonunit : ¬ IsUnit B.π := by
  intro h
  exact (h.map B.red).ne_zero B.zero

private theorem divides (a : O) (h : B.red a = 0) : B.π ∣ a := by
  by_cases hz : a = 0
  · simp [hz]
  obtain ⟨j,u,hu,eq⟩ := B.discrete _ hz
  by_cases he : j = 0
  · rw [eq,he,pow_zero,one_mul] at h
    exact ((hu.map B.red).ne_zero h).elim
  rw [eq,hu.dvd_mul_right]
  exact dvd_pow_self _ he

private theorem stable (g : G) (t : ℕ) (x y : Fin n)
    (h : B.π ^ t ∣ B.θ x - B.θ y) : B.π ^ t ∣ B.θ (g • x) - B.θ (g • y) := by
  have e := map_dvd (B.σ g) h
  rw [map_pow,map_sub,B.perm,B.perm] at e
  exact (pow_dvd_pow_of_dvd (B.divides _ ((B.fixed _ _).trans B.zero)) _).trans e

/-- Level t consists of the congruence classes modulo π^t. -/
def tower : Levels (Fin n) where
  rel t := {
    r := fun x y => B.π ^ t ∣ B.θ x - B.θ y
    iseqv := {
      refl := fun x => by simp
      symm := fun h => dvd_sub_comm.mp h
      trans := fun {_ _ _} h k => by simpa using dvd_add h k
    }
  }
  finer t _ _ h := (pow_dvd_pow B.π (Nat.le_succ t)).trans h
  hom x y := by
    obtain ⟨g,rfl⟩ := B.trans x y
    refine ⟨MulAction.toPerm g,rfl,fun t a b => ⟨B.stable g t a b,fun h => ?_⟩⟩
    simpa only [MulAction.toPerm_apply,inv_smul_smul] using B.stable g⁻¹ t _ _ h

theorem common (x y : Fin n) : B.tower.rel 1 x y := by
  change B.π ^ 1 ∣ B.θ x - B.θ y
  rw [pow_one]
  obtain ⟨g,rfl⟩ := B.trans x y
  exact B.divides _ (by rw [map_sub,← B.perm,B.fixed,sub_self])

/-- Diagonal values are unused. Off the diagonal this is the unique
exponent of π in the difference of the two conjugates. -/
def ticks (x y : Fin n) : ℕ :=
  if h : x = y then 0 else (B.discrete _ (sub_ne_zero.mpr (B.distinct.ne h))).choose

theorem factor {x y : Fin n} (h : x ≠ y) :
    ∃ u : O, IsUnit u ∧ B.θ x - B.θ y = B.π ^ B.ticks x y * u := by
  simp only [ticks,dite_eq_right h]
  exact (B.discrete _ (sub_ne_zero.mpr (B.distinct.ne h))).choose_spec

variable [IsDomain O]

theorem depth_iff {x y : Fin n} (h : x ≠ y) (t : ℕ) :
    B.tower.rel t x y ↔ t ≤ B.ticks x y := by
  change B.π ^ t ∣ B.θ x - B.θ y ↔ _
  obtain ⟨u,hu,eq⟩ := B.factor h
  rw [eq,hu.dvd_mul_right,pow_dvd_pow_iff B.nz B.nonunit]

def bound : ℕ := (Finset.univ.sup fun p : Fin n × Fin n => B.ticks p.1 p.2) + 1

omit [IsDomain O] in
theorem before (x y) : B.ticks x y < B.bound :=
  Nat.lt_succ_of_le (Finset.le_sup (f := fun p : Fin n × Fin n => B.ticks p.1 p.2)
    (Finset.mem_univ (x,y)))

theorem last (x y : Fin n) (h : B.tower.rel B.bound x y) : x = y := by
  by_contra ne
  exact (B.before x y).not_ge ((B.depth_iff ne _).mp h)

def jumps := B.tower.jumps B.bound

def contacts := B.tower.code B.bound B.pos (Nat.succ_pos _) B.common B.step B.stepPos

/-- The labeling theorem applied to the actual conjugates. -/
theorem depth_labels : ∃ e : Fin n ≃ Fin n, ∀ i k : Fin n, i ≠ k →
    depth n B.jumps i.val k.val = B.ticks (e k) (e i) := by
  obtain ⟨e,depthEq⟩ := B.tower.pair B.bound B.pos B.last
  refine ⟨e,fun i k ne => ?_⟩
  rw [jumps,depthEq i k ne]
  simp_rw [B.depth_iff (e.injective.ne ne.symm)]
  rw [Finset.sum_boole]
  have s : (Finset.range B.bound).filter (fun t => t+1 ≤ B.ticks (e k) (e i)) =
      Finset.range (B.ticks (e k) (e i)) := by
    ext t
    simp only [Finset.mem_filter,Finset.mem_range]
    have := B.before (e k) (e i)
    omega
  rw [s,Finset.card_range,Nat.cast_id]

theorem labels : ∃ e : Fin n ≃ Fin n, ResidueLabels B.π (B.θ ∘ e) B.jumps := by
  obtain ⟨e,h⟩ := B.depth_labels
  refine ⟨e,fun i k lt => ?_⟩
  rw [h i k lt.ne]
  exact B.factor (e.injective.ne lt.ne.symm)

end Branch
end DegreeInvariants.Three

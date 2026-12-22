module

public import ATG.Interchange

/-!
# Weighted Hall under tensor products

The family may have any index type. On arrays the tensor product is
the composition of applying a map to each row and a map to each column.
The weights need only be nonnegative and need not be normalized.
-/

@[expose] public section
noncomputable section

namespace ATG
open Finset

variable {K : Type*} [Field K] {I J M N D E : Type*} {A B : Type*}

abbrev Arrow (K : Type*) [Field K] (I M : Type*) := (I → K) →ₗ[K] (M → K)

def applyRows (g : I × J ≃ D) (h : I × N ≃ E) (f : Arrow K J N) : Arrow K D E where
  toFun x d := f (row K g (h.symm d).1 x) (h.symm d).2
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

theorem applyRows_row (g : I × J ≃ D) (h : I × N ≃ E) (f : Arrow K J N)
    (x : D → K) (i : I) :
    row K h i (applyRows g h f x) = f (row K g i x) := by
  ext j
  change f (row K g (h.symm (h (i,j))).1 x) (h.symm (h (i,j))).2 = _
  rw [h.symm_apply_apply]

theorem map_layer_le [LinearOrder I] (g : I × J ≃ D) (h : I × N ≃ E)
    (f : Arrow K J N) (S : Space K D) (T : Space K E)
    (hST : S.map (applyRows g h f) ≤ T) (i : I) :
    (layer S g i).map f ≤ layer T h i := by
  intro y hy
  obtain ⟨u,hu,rfl⟩ := Submodule.mem_map.mp hy
  obtain ⟨x,hx,hz,rfl⟩ := (mem_layer _ _ _ _).mp hu
  refine (mem_layer _ _ _ _).mpr ⟨applyRows g h f x,
    hST (Submodule.mem_map.mpr ⟨x,hx,rfl⟩), ?_, applyRows_row _ _ _ _ _⟩
  intro k hk
  rw [applyRows_row, hz _ hk, map_zero]

def kron (f : Arrow K I M) (g : Arrow K J N) : Arrow K (I × J) (M × N) :=
  (applyRows (Equiv.prodComm N I) (Equiv.prodComm N M) f).comp
    (applyRows (Equiv.refl (I × J)) (Equiv.refl (I × N)) g)

theorem kron_apply (f : Arrow K I M) (g : Arrow K J N) (x : I × J → K)
    (m : M) (n : N) :
    kron f g x (m,n) = f (fun i ↦ g (fun j ↦ x (i,j)) n) m := rfl

def times (p : I → ℝ) (q : J → ℝ) (ij : I × J) := p ij.1 * q ij.2

variable [Fintype I] [Fintype J] [Fintype M] [Fintype N]

/-- Every pair of subspaces S,T such that the whole family maps S
into T satisfies the weighted dimension inequality. -/
def Hall (p : I → ℝ) (q : M → ℝ) (f : A → Arrow K I M) :=
  ∀ S T, (∀ a, Submodule.map (f a) S ≤ T) → low p S ≤ high q T

theorem Hall.tensor {p : I → ℝ} {q : M → ℝ} {r : J → ℝ} {t : N → ℝ}
    {f : A → Arrow K I M} {g : B → Arrow K J N}
    (hf : Hall p q f) (hg : Hall r t g)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ m, 0 ≤ q m)
    (hr : ∀ j, 0 ≤ r j) (ht : ∀ n, 0 ≤ t n) :
    Hall (times p r) (times q t) (fun ab : A × B ↦ kron (f ab.1) (g ab.2)) := by
  intro S Z h
  let := increasing p
  let := increasing (fun n ↦ -t n)
  have up : Monotone p := increasing_mono p
  have down : Antitone t := fun _ _ hn ↦ neg_le_neg_iff.mp
    (increasing_mono (fun n ↦ -t n) hn)
  let d := Equiv.refl (I × J)
  let e := Equiv.refl (I × N)
  let u := Equiv.prodComm N M
  let Y := ⨆ b, S.map (applyRows d e (g b))
  have hSY (b : B) : S.map (applyRows d e (g b)) ≤ Y := le_iSup
      (fun x ↦ S.map (applyRows d e (g x))) b
  have hYZ (a : A) : Y.map (applyRows (flip e) u (f a)) ≤ Z := by
    rw [Submodule.map_le_iff_le_comap]
    apply iSup_le
    intro b y hy
    obtain ⟨x,hx,rfl⟩ := Submodule.mem_map.mp hy
    exact h (a,b) (Submodule.mem_map.mpr ⟨x,hx,rfl⟩)
  calc
    low (times p r) S ≤ ∑ i, p i * low r (layer S d i) :=
      product_low_le S d p r _ hp hr (fun _ _ ↦ rfl)
    _ ≤ ∑ i, p i * high t (layer Y e i) := sum_le_sum (fun i _ ↦
      mul_le_mul_of_nonneg_left (hg _ _ (fun b ↦ map_layer_le d e _ _ _ (hSY b) i)) (hp i))
    _ ≤ ∑ n, t n * low p (layer Y (flip e) n) := interchange Y e p t hp ht up down
    _ ≤ ∑ n, t n * high q (layer Z u n) := sum_le_sum (fun n _ ↦
      mul_le_mul_of_nonneg_left (hf _ _ (fun a ↦ map_layer_le _ _ _ _ _ (hYZ a) n)) (ht n))
    _ ≤ high (times q t) Z := le_product_high Z u t q _ ht hq
      (fun n m ↦ mul_comm (q m) (t n))

end ATG

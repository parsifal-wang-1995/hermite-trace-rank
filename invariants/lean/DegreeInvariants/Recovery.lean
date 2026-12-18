module

public import DegreeInvariants.Midpoint

@[expose] public section

/-!
# Exact recovery of rational order profiles

The only normal-form conditions are imposed in the type of one block.
Its elements are distinct, nonnegative rational numbers and include 0.
Multiplicities of whole blocks are retained by a Multiset. In particular the
degree, the number of centers and a denominator bound are not inputs.
-/

noncomputable section
namespace DegreeInvariants

/-- One block of strictly increasing orders, viewed up to reordering. -/
abbrev Orders := {s : Finset ℚ // 0 ∈ s ∧ ∀ q ∈ s, 0 ≤ q}

/-- One center at placement a = 1/2 and valuation scale t. -/
def scoreAt (t : ℝ) (s : Orders) : ℝ :=
  Real.sqrt ((s.val.card : ℝ) * ∑ r ∈ s.val, Real.exp (-2 * t * (r : ℝ)))

def midpointAt (t : ℝ) (A : Multiset Orders) : ℝ := (A.map (scoreAt t)).sum

def totalSize (A : Multiset Orders) : ℕ := (A.map fun b => b.val.card).sum

abbrev score := scoreAt 1

def midpoint (A : Multiset Orders) : ℝ := (A.map score).sum

private def denominator (s : Orders) : ℕ := ∏ q ∈ s.val, q.den
private def tick (d : ℕ) (r : ℚ) : ℕ := ⌊(d : ℚ) * r⌋₊

private def clear (d : ℕ) (s : Orders) : Block :=
  ⟨s.val.image (tick d), Finset.mem_image.mpr ⟨0, s.property.1, by simp [tick]⟩⟩

private def restore (d : ℕ) (s : Block) : Orders :=
  ⟨s.val.image (fun i : ℕ => (i : ℚ) / d), by
    constructor
    · exact Finset.mem_image.mpr ⟨0, s.property, by simp⟩
    · intro q hq
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hq
      positivity⟩

private theorem tick_eq {d : ℕ} (hd : 0 < d) {s : Orders}
    (hs : denominator s ∣ d) (r : ℚ) (hr : r ∈ s.val) :
    (tick d r : ℚ) / d = r := by
  have hdiv : r.den ∣ d := dvd_trans (Finset.dvd_prod_of_mem Rat.den hr) hs
  have h0 : (d : ℚ) ≠ 0 := by positivity
  apply (div_eq_iff h0).mpr
  rw [mul_comm r]
  have hex : ∃ n : ℕ, (d : ℚ) * r = n := by
    obtain ⟨k,rfl⟩ := hdiv
    refine ⟨k * r.num.toNat, ?_⟩
    rw [Nat.cast_mul, mul_comm (r.den : ℚ), mul_assoc, Rat.den_mul_eq_num, Nat.cast_mul]
    have he := Int.toNat_of_nonneg (Rat.num_nonneg.mpr (s.property.2 r hr))
    exact congrArg ((k : ℚ) * ·) (by exact_mod_cast he.symm)
  obtain ⟨n,hn⟩ := hex
  simp [tick, hn]

private theorem roundtrip {d : ℕ} (hd : 0 < d) {s : Orders} (hs : denominator s ∣ d) :
    restore d (clear d s) = s := by
  apply Subtype.ext
  dsimp only [restore, clear]
  rw [Finset.image_image]
  exact (Finset.image_congr (g := id) (fun r hr => tick_eq hd hs r hr)).trans Finset.image_id

private theorem tick_inj {d : ℕ} (hd : 0 < d) {s : Orders} (hs : denominator s ∣ d) :
    Set.InjOn (tick d) ↑s.val := by
  intro u hu v hv h
  calc
    u = (tick d u : ℚ) / d := (tick_eq hd hs u hu).symm
    _ = (tick d v : ℚ) / d := by rw [h]
    _ = v := tick_eq hd hs v hv

private theorem score_clear (t : ℝ) {d : ℕ} (hd : 0 < d) {s : Orders} (hs : denominator s ∣ d) :
    mass (Real.exp (-2 * t / d)) (clear d s) = scoreAt t s := by
  have inj := tick_inj hd hs
  unfold mass scoreAt
  dsimp only [clear]
  rw [Finset.card_image_iff.mpr inj, Finset.sum_image inj]
  congr 2
  apply Finset.sum_congr rfl
  intro r hr
  have hq := congrArg (fun z : ℚ => (z : ℝ)) (tick_eq hd hs r hr)
  push_cast at hq
  rw [← Real.exp_natCast_mul]
  apply congrArg Real.exp
  rw [← hq]
  ring

private theorem exp_transcendental {d : ℕ} (hd : 0 < d) :
    Transcendental ℤ ((Real.exp (-2 / d) : ℝ) : ℂ) := by
  rw [Complex.ofReal_exp, Complex.ofReal_div]
  apply Complex.transcendental_exp
  · simp only [Complex.ofReal_natCast, Complex.ofReal_neg, Complex.ofReal_ofNat]
    exact div_ne_zero (by norm_num) (by exact_mod_cast hd.ne')
  · have hn : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    apply IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero hn) (isAlgebraic_natCast _)
    push_cast
    rw [mul_div_cancel₀ _ hn]
    exact_mod_cast (isAlgebraic_intCast (R := ℤ) (A := ℂ) (-2))

/-- Transfer an integral-block separation argument to rational orders.
Use an even common denominator, also convenient at a prime scale. -/
theorem clear_and_recover (t : ℝ) {A B : Multiset Orders} (h : midpointAt t A = midpointAt t B)
    (test : ∀ d : ℕ, 0 < d → ∀ U V : Multiset Block, blockSize U = totalSize A →
      blockSize V = totalSize B →
      (U.map (mass (Real.exp (-2 * t / ((2*d:ℕ):ℝ))))).sum =
        (V.map (mass (Real.exp (-2 * t / ((2*d:ℕ):ℝ))))).sum → U = V) :
    A = B := by
  classical
  let S := A.toFinset ∪ B.toFinset
  let d₀ := ∏ s ∈ S, denominator s
  let d := 2*d₀
  have hd₀ : 0 < d₀ :=
    Finset.prod_pos (fun b _ => Finset.prod_pos (fun q _ => q.den_pos))
  have hd : 0 < d := Nat.mul_pos (by decide) hd₀
  have good (s : Orders) (hs : s ∈ S) : denominator s ∣ d :=
    dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem denominator hs) _
  have sz (L : Multiset Orders) (hL : L.toFinset ⊆ S) :
      blockSize (L.map (clear d)) = totalSize L := by
    unfold blockSize totalSize
    rw [Multiset.map_map]
    exact congrArg Multiset.sum (Multiset.map_congr rfl fun s hs =>
      Finset.card_image_iff.mpr (tick_inj hd (good s (hL (Multiset.mem_toFinset.mpr hs)))))
  have hm (L : Multiset Orders) (hL : L.toFinset ⊆ S) :
      ((L.map (clear d)).map (mass (Real.exp (-2 * t / d)))).sum = midpointAt t L := by
    rw [Multiset.map_map]
    unfold midpointAt
    exact congrArg Multiset.sum (Multiset.map_congr rfl fun s hs =>
      score_clear t hd (good s (hL (Multiset.mem_toFinset.mpr hs))))
  have hEq : A.map (clear d) = B.map (clear d) :=
    test d₀ hd₀ _ _ (sz A Finset.subset_union_left) (sz B Finset.subset_union_right)
      ((hm A Finset.subset_union_left).trans (h.trans (hm B Finset.subset_union_right).symm))
  have back (L : Multiset Orders) (hL : L.toFinset ⊆ S) :
      (L.map (clear d)).map (restore d) = L := by
    rw [Multiset.map_map]
    exact (Multiset.map_congr (g := id) rfl (fun s hs =>
      roundtrip hd (good s (hL (Multiset.mem_toFinset.mpr hs))))).trans (Multiset.map_id _)
  exact (back A Finset.subset_union_left).symm.trans
    ((congrArg (Multiset.map (restore d)) hEq).trans (back B Finset.subset_union_right))

/-- Theorem 4, with arbitrary rational orders and no degree bound. -/
theorem midpoint_injective : Function.Injective midpoint := by
  intro A B eq
  refine clear_and_recover 1 eq (fun d hd U V _ _ he => ?_)
  simp only [mul_one] at he
  exact recover_at_transcendental (Real.exp_pos _) (exp_transcendental
    (Nat.mul_pos (by decide : 0 < 2) hd)) he

end DegreeInvariants

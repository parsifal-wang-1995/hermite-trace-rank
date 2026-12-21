module

public import DegreeInvariants.PivotMinimum
public import Mathlib.Tactic.NormNum

/-!
# Exact gap in the 18-column example at k = 5

The pivot enumeration in the accompanying program produces the
nine coefficients in this sum. No approximation to the square
roots is an input to the theorem.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Pivots
open Real

def difference : ℝ :=
  2*√(2*(1+(0:ℝ)/1/32))
  - √(2*(1+(1:ℝ)/4/32))
  + 392*√(2*(1+(3:ℝ)/8/32))
  - 343*√(2*(1+(3:ℝ)/7/32))
  - 15*√(2*(1+(1:ℝ)/2/32))
  - 132*√(2*(1+(2:ℝ)/3/32))
  + 2*√(2*(1+(3:ℝ)/4/32))
  + 3*√(2*(1+(5:ℝ)/6/32))
  + 92*√(2*(1+(1:ℝ)/1/32))

theorem enclosure {x l : ℝ} (hp : l ≥ 0)
    (hl : l^2 < 10^18*x) (hr : 10^18*x < (l+1)^2) :
    l/10^9 < √x ∧ √x < (l+1)/10^9 := by
  constructor
  · apply lt_sqrt_of_sq_lt
    linarith
  rw [sqrt_lt' (by positivity)]
  linarith

set_option maxHeartbeats 1600000 in
theorem margin : 1/1000 < difference ∧ difference < 2/1000 := by
  have h0 := enclosure (x := (2*(1+(0:ℝ)/1/32))) (l := 1414213562)
    (by norm_num) (by norm_num) (by norm_num)
  have h1 := enclosure (x := (2*(1+(1:ℝ)/4/32))) (l := 1419727086)
    (by norm_num) (by norm_num) (by norm_num)
  have h2 := enclosure (x := (2*(1+(3:ℝ)/8/32))) (l := 1422475834)
    (by norm_num) (by norm_num) (by norm_num)
  have h3 := enclosure (x := (2*(1+(3:ℝ)/7/32))) (l := 1423652244)
    (by norm_num) (by norm_num) (by norm_num)
  have h4 := enclosure (x := (2*(1+(1:ℝ)/2/32))) (l := 1425219281)
    (by norm_num) (by norm_num) (by norm_num)
  have h5 := enclosure (x := (2*(1+(2:ℝ)/3/32))) (l := 1428869016)
    (by norm_num) (by norm_num) (by norm_num)
  have h6 := enclosure (x := (2*(1+(3:ℝ)/4/32))) (l := 1430690392)
    (by norm_num) (by norm_num) (by norm_num)
  have h7 := enclosure (x := (2*(1+(5:ℝ)/6/32))) (l := 1432509453)
    (by norm_num) (by norm_num) (by norm_num)
  have h8 := enclosure (x := (2*(1+(1:ℝ)/1/32))) (l := 1436140661)
    (by norm_num) (by norm_num) (by norm_num)
  unfold difference
  constructor <;> linarith

end DegreeInvariants.Pivots

module

public import Mathlib.Data.Fin.VecNotation

/-! # Shared coordinates of the two configurations of five points -/

@[expose] public section
namespace DegreeInvariants.Cone

abbrev Label := Fin 5

def x (line : Bool) : Label → ℤ := if line then ![0,1,2,0,1] else ![0,1,2,3,4]
def y (line : Bool) : Label → ℤ := if line then ![0,0,0,1,3] else ![0,1,4,9,16]

end DegreeInvariants.Cone

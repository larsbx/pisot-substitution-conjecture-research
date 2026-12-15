import Std

namespace Psc.GenericCoincidence

def bounds (lo hi : Rat) : List Rat → Rat × Rat
  | [] => (0,0)
  | a::p =>
    let (l,u) := bounds lo hi p
    (a + min (min (lo*l) (lo*u)) (min (hi*l) (hi*u)),
     a + max (max (lo*l) (lo*u)) (max (hi*l) (hi*u)))

def sign (lo hi : Rat) (p : List Rat) : Option Int :=
  if 0 < (bounds lo hi p).1 then some 1
  else if (bounds lo hi p).2 < 0 then some (-1)
  else if (bounds lo hi p).1 = 0 ∧ (bounds lo hi p).2 = 0 then some 0
  else none

end Psc.GenericCoincidence

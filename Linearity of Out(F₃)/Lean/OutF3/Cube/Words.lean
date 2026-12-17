/-!
Eight positions in Gray order 000,100,110,010,011,111,101,001.
True on a strand denotes a positive crossing, on a signed letter a positive letter.
The move table is for x ↦ y⁻¹ x and its forced effect on the inverse of x.
-/
namespace OutF3.Cube

abbrev Strand := Fin 7 × Bool
abbrev Word := List Strand

def flipCrossing (j : Strand) : Strand := (j.1, !j.2)

def invert (w : Word) : Word := w.reverse.map flipCrossing

/-- The twelve directed choices with positive multiplier y. -/
def positiveMove (x : Fin 3 × Bool) (y : Fin 3) : Word :=
  match x.1.val, x.2, y.val with
  | 0, true, 1 =>
    [(6, true), (5, true), (4, false), (5, false), (6, false), (2, true),
     (1, true), (0, true), (1, false), (2, false)]
  | 0, true, 2 =>
    [(3, true), (6, true), (5, true), (4, true), (3, true), (2, true),
     (1, true), (0, false), (1, false), (2, false), (3, false), (4, false),
     (5, false), (6, false)]
  | 1, true, 0 =>
    [(6, true), (0, false)]
  | 1, true, 2 =>
    [(5, false), (4, false), (3, false), (2, false), (1, false), (2, true),
     (3, true), (4, true), (5, true), (6, true), (5, true), (4, true),
     (3, true), (2, true), (1, true), (0, true), (1, false), (2, false),
     (3, false), (4, false), (5, false), (6, false)]
  | 2, true, 0 =>
    [(2, false), (0, true)]
  | 2, true, 1 =>
    [(1, true), (2, true), (1, true), (0, false), (1, false), (2, false)]
  | 0, false, 1 =>
    [(1, false), (5, true)]
  | 0, false, 2 =>
    [(5, false), (4, false), (3, false), (2, false), (1, true), (2, true),
     (3, true), (4, true), (5, true), (4, false), (3, false), (2, false),
     (3, true), (4, true)]
  | 1, false, 0 =>
    [(2, true), (4, false)]
  | 1, false, 2 =>
    [(3, false), (4, false), (3, false), (2, true), (3, true), (4, true)]
  | 2, false, 0 =>
    [(6, false), (4, true)]
  | 2, false, 1 =>
    [(6, true), (5, true), (4, true), (5, false), (6, false), (5, false)]
  | _, _, _ => []

def move (x y : Fin 3 × Bool) : Word :=
  if y.2 then positiveMove x y.1 else invert (positiveMove x y.1)

end OutF3.Cube

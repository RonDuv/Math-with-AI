import OutF3.Cube.Check
import OutF3.Nielsen.Moves

set_option autoImplicit false

namespace OutF3.Cube
open OutF3.Nielsen Expr

abbrev a := pos 0
abbrev b := pos 1
abbrev c := pos 2

/- Words for rotations in the ab and bc planes, inversion of c, and swaps. -/
namespace Codes
def turn (x y : Letter) : Expr := (mv y x)⁻¹ * mv x y * mv (bar y) x
def U := turn a b
def V := turn b c
def Z := Expr.flip
def Y := Z * V
def X := (Y * Z * Y) * U
end Codes

def U : Target := Codes.U.denote
def V : Target := Codes.V.denote
def Z : Target := D
def Y : Target := Z * V
def X : Target := (Y * Z * Y) * U

end OutF3.Cube

import OutF3.Cube.Codes

/-! The six Coxeter relations by kernel reduction of the verified checker. -/
set_option autoImplicit false

namespace OutF3.Cube
open Expr

set_option maxHeartbeats 6000000
set_option maxRecDepth 50000

theorem XX : X * X = 1 :=
  ok_sound (u := Codes.X * Codes.X) (by decide +kernel)

theorem YY : Y * Y = 1 :=
  ok_sound (u := Codes.Y * Codes.Y) (by decide +kernel)

theorem ZZ : Z * Z = 1 :=
  ok_sound (u := Codes.Z * Codes.Z) (by decide +kernel)

theorem XYX : X * Y * X = Y * X * Y :=
  eq_sound (Codes.X * Codes.Y * Codes.X) (Codes.Y * Codes.X * Codes.Y)
    (by decide +kernel)

theorem YZYZ : Y * Z * Y * Z = Z * Y * Z * Y :=
  eq_sound (Codes.Y * Codes.Z * Codes.Y * Codes.Z)
    (Codes.Z * Codes.Y * Codes.Z * Codes.Y) (by decide +kernel)

theorem XZ : X * Z = Z * X :=
  eq_sound (Codes.X * Codes.Z) (Codes.Z * Codes.X) (by decide +kernel)

end OutF3.Cube

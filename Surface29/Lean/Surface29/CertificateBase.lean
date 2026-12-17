import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Arithmetic for integral Hermitian forms of determinant −23 in the Eisenstein order.
The coefficient pair (x,y) represents x + y u with u² = u − 1.
-/

set_option autoImplicit false
namespace Surface29.Certificate

structure Eis where
  x : ℤ
  y : ℤ
deriving Repr, DecidableEq

namespace Eis
def add (r s : Eis) : Eis := ⟨r.x + s.x, r.y + s.y⟩
def neg (r : Eis) : Eis := ⟨-r.x, -r.y⟩
def mul (r s : Eis) : Eis :=
  ⟨r.x * s.x - r.y * s.y, r.x * s.y + r.y * s.x + r.y * s.y⟩
def bar (r : Eis) : Eis := ⟨r.x + r.y, -r.y⟩
def norm (r : Eis) : ℤ := r.x * r.x + r.x * r.y + r.y * r.y
def const (a : ℤ) : Eis := ⟨a, 0⟩
instance : Add Eis := ⟨add⟩
instance : Neg Eis := ⟨neg⟩
instance : Mul Eis := ⟨mul⟩
end Eis

structure Mat where
  a : Eis
  b : Eis
  c : Eis
  d : Eis
deriving Repr, DecidableEq

namespace Mat
def mul (g h : Mat) : Mat :=
  ⟨g.a * h.a + g.b * h.c, g.a * h.b + g.b * h.d,
   g.c * h.a + g.d * h.c, g.c * h.b + g.d * h.d⟩
instance : Mul Mat := ⟨mul⟩
def bar (g : Mat) : Mat := ⟨g.a.bar, g.b.bar, g.c.bar, g.d.bar⟩
def star (g : Mat) : Mat := ⟨g.a.bar, g.c.bar, g.b.bar, g.d.bar⟩
def det (g : Mat) : Eis := g.a * g.d + -(g.b * g.c)
def adj (g : Mat) : Mat := ⟨g.d, -g.b, -g.c, g.a⟩
def tr (g : Mat) : Eis := g.a + g.d
end Mat

def A : Mat := ⟨⟨1,1⟩, ⟨-1,0⟩, ⟨1,0⟩, ⟨0,0⟩⟩
def B : Mat := ⟨⟨0,2⟩, ⟨1,0⟩, ⟨1,0⟩, ⟨1,-1⟩⟩
def C : Mat := A.adj * (B * A.adj)
def D : Mat := C * A
def T : Mat := ⟨⟨1,-1⟩, ⟨-1,1⟩, ⟨-1,0⟩, ⟨1,1⟩⟩
def M : Mat := ⟨⟨1,0⟩, ⟨0,1⟩, ⟨1,0⟩, ⟨0,0⟩⟩

set_option maxHeartbeats 1000000 in
theorem matrix_identities :
    A.det = ⟨1,0⟩ ∧ B.det = ⟨1,0⟩ ∧ C.det = ⟨1,0⟩ ∧
    D.det = ⟨1,0⟩ ∧ T.det = ⟨1,0⟩ ∧ M.det.norm = 1 ∧
    T * A = B * T ∧ T * C = D * T ∧
    M * A.bar = C * M ∧ M * B.bar = D * M ∧
    A.tr = ⟨1,1⟩ ∧ C.tr = ⟨2,-1⟩ ∧ (A * C).tr = ⟨2,-1⟩ :=
  by decide +kernel

def letter : Bool → Mat
  | false => A
  | true => B

def block (i j k : Bool) := letter i * (letter j * letter k)

def diskQ (g : Mat) (p : Eis) : ℤ :=
  25 * (g.c * p + g.d).norm - 16 * g.c.norm

def diskH (g : Mat) (p : Eis) : Eis :=
  Eis.const 25 * (g.a * p + g.b) * (g.c * p + g.d).bar +
    -(Eis.const 16 * g.a * g.c.bar)

def diskGap (g : Mat) (p : Eis) : ℤ :=
  (4 * diskQ g p - 100)^2 - 25 * (diskH g p + -(Eis.const (diskQ g p) * p)).norm

def StrictDisk (g : Mat) (p : Eis) : Prop := 25 < diskQ g p ∧ 0 < diskGap g p

set_option maxHeartbeats 1000000 in
theorem block_checks (i j k : Bool) :
    (block i j k).det = ⟨1,0⟩ ∧
    StrictDisk (block i j k) ⟨0,2⟩ ∧ StrictDisk (block i j k).adj ⟨0,0⟩ := by
  unfold StrictDisk
  cases i <;> cases j <;> cases k <;> decide +kernel

structure Form where
  a : ℤ
  x : ℤ
  y : ℤ
  d : ℤ
deriving Repr, DecidableEq

def Form.mat (s : Form) : Mat :=
  let r : Eis := ⟨s.x,s.y⟩
  ⟨Eis.const s.a, r, r.bar, Eis.const s.d⟩

def Form.normalize (h : Mat) : Form :=
  if h.a.x > 0 then ⟨h.a.x,h.b.x,h.b.y,h.d.x⟩
  else ⟨-h.a.x,-h.b.x,-h.b.y,-h.d.x⟩

def pull (s : Form) (g : Mat) : Form := Form.normalize (g.star * (s.mat * g))

def N (x y : ℤ) : ℤ := x * x + x * y + y * y

def Meets (a n : ℤ) : Prop :=
  max (25 * (n + 23) - 16 * a * a) 0 ^ 2 ≤ 57500 * n

def Live (s : Form) : Prop :=
  0 < s.a ∧ s.a * s.d = N s.x s.y - 23 ∧
  Meets s.a (N s.x s.y) ∧ Meets s.a (N s.x (s.y + 2 * s.a))

end Surface29.Certificate

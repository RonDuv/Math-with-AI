import Ray.Steps
import Ray.Law

/-! A state machine with a decreasing output. Linear updates are invertible and
preserve the output, while the write update can decrease it. -/

set_option autoImplicit false
noncomputable section
namespace LiouvilleProblem.Ray

structure Machine (J Y : Type) where
  pay : Y → ℝ
  nonneg : ∀ y, 0 ≤ pay y
  le_one : ∀ y, pay y ≤ 1
  turn : J → Bool → Y → Y
  undo : ∀ j b y, turn j (!b) (turn j b y) = y
  preserve : ∀ j b y, pay (turn j b y) = pay y
  write : Y → Y
  decrease : ∀ y, pay (write y) ≤ pay y

variable {J Y : Type}
namespace Machine
variable (M : Machine J Y)

def mark (u : Mark J) (y : Y) : Y :=
  match u with
  | none => y
  | some (j,b) => M.turn j b y

def update (G : Geometry J) (x : Vertex J) (y : Y) (s : Option Color) : Y := by
  classical
  exact match s with
    | none => if x = root then M.write y else y
    | some c => M.mark (G.step x c).2 y

def run (G : Geometry J) (x : Vertex J) (y : Y) : List (Option Color) → ℝ
  | [] => M.pay y
  | s :: u => run G (G.go x s).1 (M.update G x y s) u

def applyMarks (y : Y) : List (J × Bool) → Y
  | [] => y
  | a :: u => applyMarks (M.turn a.1 a.2 y) u

def event {Ω : Type} (read : Ω → List (J × Bool)) (y : Y) : Option Ω → Y
  | none => M.write y
  | some x => M.applyMarks y (read x)

def runEvents {Ω : Type} (read : Ω → List (J × Bool)) (y : Y) :
    List (Option Ω) → ℝ
  | [] => M.pay y
  | a :: u => runEvents read (M.event read y a) u

end Machine
end LiouvilleProblem.Ray

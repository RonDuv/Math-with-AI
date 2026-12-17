import RankTest.Probability

/-! A line with pairwise disjoint even cycles attached to its positive side.
Unused coordinate pairs are isolated. A letter moves along every edge of its color.
The first oriented edge of each cycle carries a label, reversed on the way out. -/
set_option autoImplicit false
noncomputable section
namespace LiouvilleProblem.Ray
open Classical

/-- The first coordinate selects the line or one of the two types of cycles.
    The second is true on edges starting at an even coordinate. -/
abbrev Color := Option Bool × Bool

abbrev Vertex (J : Type) := ℤ ⊕ (J × ℕ)
abbrev Mark (J : Type) := Option (J × Bool)

structure Geometry (J : Type) where
  pos : J → ℕ
  len : J → ℕ
  kind : J → Bool
  pos_pos : ∀ j, 0 < pos j
  inj : Function.Injective pos
  len_ge : ∀ j, 4 ≤ len j
  len_even : ∀ j, len j % 2 = 0

variable {J : Type}
def root : Vertex J := .inl 0

def phase (z : ℤ) : Bool := decide (z%2 = 0)

def advance (b : Bool) (z : ℤ) : ℤ :=
  if phase z = b then z+1 else z-1

namespace Geometry
variable (G : Geometry J)

def joint (j : J) : Vertex J := .inl (G.pos j : ℤ)

def atCycle (j : J) (d : ℕ) : Vertex J :=
  if 0 < d ∧ d < G.len j then .inr (j,d) else G.joint j

def locate (z : ℤ) : Option J :=
  if h : ∃ j, (G.pos j : ℤ) = z then some h.choose else none

def depart (j : J) (b : Bool) : Vertex J × Mark J :=
  if b then (.inr (j,1), some (j,true)) else (.inr (j,G.len j-1), none)

def step (x : Vertex J) (c : Color) : Vertex J × Mark J :=
  match x, c.1 with
  | .inl z, none => (.inl (advance c.2 z), none)
  | .inl z, some t =>
    match G.locate z with
    | none => (x, none)
    | some j => if G.kind j = t then G.depart j c.2 else (x, none)
  | .inr _, none => (x, none)
  | .inr (j,d), some t =>
    if 0 < d ∧ d < G.len j ∧ G.kind j = t then
      if phase d = c.2 then (G.atCycle j (d+1), none)
      else (G.atCycle j (d-1), if d = 1 then some (j,false) else none)
    else (x, none)

/-- Both write choices act identically on the vertices and have no linear label. -/
def go (x : Vertex J) (s : Option Color) : Vertex J × Mark J :=
  match s with
  | none => (x, none)
  | some c => G.step x c

end Geometry

/-- Charges on the line are one. A write here is the unsplit symbol, with the fair
    choice of bit applied independently later. -/
def rate (ε : ℝ) (w : Bool → ℝ) : Option Color → ℝ
  | none => ε
  | some (none,_) => 1
  | some (some t,_) => w t

def total (ε : ℝ) (w : Bool → ℝ) : ℝ := ∑ s, rate ε w s

def chargeP (_ : Bool) : ℝ := 1
def chargeQ (t : Bool) : ℝ := if t then 8 else 1 / 8

end LiouvilleProblem.Ray

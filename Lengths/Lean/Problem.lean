import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
Proposed coordinate formulation of the original question. Check elaboration and
mathematical fidelity independently before using it. No boundary, mixing, comparison,
coding, compactness or length-spectrum theorem is built into the input.
-/
set_option autoImplicit false
noncomputable section
namespace Lengths

abbrev Vec (n : ℕ) := Fin n → ℝ

/-- A local parametrization. Values outside the indicated chart are irrelevant. -/
structure Patch (n : ℕ) (X : Type) where
  dom : Set (Vec n)
  place : Vec n → X
  coord : X → Vec n
  g : Vec n → Vec n → Vec n → ℝ
  conn : Vec n → Vec n → Vec n → Vec n

variable {n : ℕ} {X : Type} [MetricSpace X]

def SymBil {W : Type} [AddCommGroup W] [Module ℝ W] (f : Vec n → Vec n → W) : Prop :=
  (∀ u v, f u v = f v u) ∧
  (∀ u v w, f (u + v) w = f u w + f v w) ∧
  (∀ (r : ℝ) u v, f (r • u) v = r • f u v)

/-- With constant coordinate fields, R(u,v)w = [∇u,∇v]w. -/
def curvature (P : Patch n X) (p u v w : Vec n) : Vec n :=
  (fderiv ℝ (fun z => P.conn z v w) p) u -
  (fderiv ℝ (fun z => P.conn z u w) p) v +
  P.conn p u (P.conn p v w) - P.conn p v (P.conn p u w)

def AtPoint (P : Patch n X) (a b : ℝ) (p : Vec n) : Prop :=
  SymBil (P.g p) ∧ (∀ v, v ≠ 0 → 0 < P.g p v v) ∧
  SymBil (P.conn p) ∧
  (∀ u v w, (fderiv ℝ (fun z => P.g z v w) p) u =
    P.g p (P.conn p u v) w + P.g p v (P.conn p u w)) ∧
  ∀ u v : Vec n,
    let areaSq := P.g p u u * P.g p v v - (P.g p u v)^2
    let num := P.g p (curvature P p u v v) u
    0 < areaSq → -(b^2) * areaSq ≤ num ∧ num ≤ -(a^2) * areaSq

def LocalMetric (P : Patch n X) (a b : ℝ) : Prop :=
  IsOpen P.dom ∧ IsOpen (P.place '' P.dom) ∧
  ContinuousOn P.place P.dom ∧ ContinuousOn P.coord (P.place '' P.dom) ∧
  (∀ p ∈ P.dom, P.coord (P.place p) = p) ∧
  (∀ (k : ℕ) (u v : Vec n),
    ContDiffOn ℝ k (fun p => P.g p u v) P.dom ∧
    ContDiffOn ℝ k (fun p => P.conn p u v) P.dom) ∧
  ∀ p ∈ P.dom, AtPoint P a b p

def Overlap (P Q : Patch n X) : Prop :=
  let U := P.dom ∩ P.place ⁻¹' (Q.place '' Q.dom)
  let f := Q.coord ∘ P.place
  (∀ k : ℕ, ContDiffOn ℝ k f U) ∧
    ∀ p ∈ U, ∀ u v, P.g p u v = Q.g (f p) ((fderiv ℝ f p) u) ((fderiv ℝ f p) v)

/-- Length of one C¹ coordinate arc, parametrized on [0,1]. -/
def arcLength (P : Patch n X) (σ : ℝ → Vec n) : ℝ :=
  ∫ t in (0 : ℝ)..1, Real.sqrt
    (P.g (σ t) ((fderiv ℝ σ t) (1 : ℝ)) ((fderiv ℝ σ t) (1 : ℝ)))

def Arc (C : ℕ → Patch n X) (x y : X) (r : ℝ) : Prop :=
  ∃ (i : ℕ) (σ : ℝ → Vec n), ContDiff ℝ 1 σ ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, σ t ∈ (C i).dom) ∧
    (C i).place (σ 0) = x ∧ (C i).place (σ 1) = y ∧ r = arcLength (C i) σ

/-- Finite concatenations, with exact sum of lengths. -/
inductive Broken (C : ℕ → Patch n X) : X → X → ℝ → Prop where
  | trivial (x : X) : Broken C x x 0
  | step {x y z : X} {r s : ℝ} :
      Broken C x y r → Arc C y z s → Broken C x z (r + s)

/-- Lower bound and approximation, so an empty path family cannot set the distance. -/
def Induced (C : ℕ → Patch n X) : Prop :=
  ∀ x y : X, (∀ r, Broken C x y r → dist x y ≤ r) ∧
    ∀ ε : ℝ, 0 < ε → ∃ r, Broken C x y r ∧ r < dist x y + ε

/-- A countable smooth atlas for the given metric, with one global pinching pair. -/
def Pinched (X : Type) [MetricSpace X] : Prop :=
  ∃ (n : ℕ) (a b : ℝ) (C : ℕ → Patch n X), 2 ≤ n ∧ 0 < a ∧ a ≤ b ∧
    (∀ x : X, ∃ i : ℕ, x ∈ (C i).place '' (C i).dom) ∧
    (∀ i, LocalMetric (C i) a b) ∧ (∀ i j, Overlap (C i) (C j)) ∧ Induced C

abbrev Iso (X : Type) [MetricSpace X] := IsometryEquiv X X

/-- Isolation of the identity in the topology of pointwise convergence. -/
def DiscreteAction (G : Subgroup (Iso X)) : Prop :=
  ∃ (F : Finset X) (ε : ℝ), 0 < ε ∧
    ∀ g ∈ G, (∀ x ∈ F, dist (g x) x < ε) → g = 1

def translation (g : Iso X) : ℝ := ⨅ x : X, dist x (g x)

def Axis (g : Iso X) (α : ℝ → X) : Prop :=
  Isometry α ∧ 0 < translation g ∧ ∀ t : ℝ, g (α t) = α (t + translation g)

def Hyperbolic (g : Iso X) : Prop := ∃ α : ℝ → X, Axis g α

/-- The four possible pairs of ends are distinct across the two axes. -/
def Independent (α β : ℝ → X) : Prop :=
  ∀ s t : ℝ, (s = 1 ∨ s = -1) → (t = 1 ∨ t = -1) →
    ∀ R : ℝ, ∃ r : ℝ, 0 ≤ r ∧ R < dist (α (s * r)) (β (t * r))

def Nonelementary (G : Subgroup (Iso X)) : Prop :=
  ∃ g ∈ G, ∃ h ∈ G, ∃ α β : ℝ → X, Axis g α ∧ Axis h β ∧ Independent α β

def Nonarithmetic (G : Subgroup (Iso X)) : Prop :=
  ∀ c : ℝ, 0 < c → ∃ g ∈ G, Hyperbolic g ∧ ∀ k : ℤ, translation g ≠ (k : ℝ) * c

def Question : Prop :=
  ∀ (Y : Type) [m : MetricSpace Y], CompleteSpace Y → SimplyConnectedSpace Y →
    Pinched Y → ∀ G : Subgroup (Iso Y), DiscreteAction G → Nonelementary G → Nonarithmetic G

end Lengths
end

import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.BigOperators

/-!
# Separating the scalar coefficients of a transfer operator

The splitting needed below is algebraic. The projection along a unit-mean
vector is applied after a step. A high-frequency part continues and a
small return part starts a new term. The one-dimensional part removed by
the projection contributes the true mean of the unrestricted product.
-/
open Finset
set_option autoImplicit false
noncomputable section

namespace KLP.Renewal

variable {𝕜 V : Type*} [CommRing 𝕜] [AddCommGroup V] [Module 𝕜 V]

/-- Projection along the initial vector. -/
def center (m : V →ₗ[𝕜] 𝕜) (f : V) : Module.End 𝕜 V :=
  LinearMap.id - m.smulRight f

@[simp] theorem center_apply (m : V →ₗ[𝕜] 𝕜) (f x : V) :
    center m f x = x - m x • f := rfl

theorem center_of_zero (m : V →ₗ[𝕜] 𝕜) (f x : V) (hx : m x = 0) :
    center m f x = x := by simp [hx]

theorem center_of_smul (m : V →ₗ[𝕜] 𝕜) {f : V} (hf : m f = 1) (z : 𝕜) :
    center m f (z • f) = 0 := by simp [map_smul, hf]

/-- The operator indexed by s acts after s+1 steps. -/
def returns (C : ℕ → Module.End 𝕜 V) (f : V) : ℕ → V
  | 0 => f
  | n + 1 => ∑ p : ↥(antidiagonal n), C p.val.1 (returns C f p.val.2)
termination_by k => k
decreasing_by
  have h := Finset.mem_antidiagonal.mp p.property
  omega

@[simp] theorem returns_zero (C : ℕ → Module.End 𝕜 V) (f : V) :
    returns C f 0 = f := returns.eq_1 ..

theorem returns_succ (C : ℕ → Module.End 𝕜 V) (f : V) (n : ℕ) :
    returns C f (n + 1) = ∑ p ∈ antidiagonal n, C p.1 (returns C f p.2) := by
  rw [returns]
  conv_rhs => rw [← Finset.sum_attach, Finset.attach_eq_univ]


/-- A transfer, normalized initial vector, and decomposition into continued
and returning terms. The first step may include a multiple of the initial
vector, which is killed by centering. -/
structure Splitting (𝕜 V : Type*) [CommRing 𝕜] [AddCommGroup V] [Module 𝕜 V] where
  T : Module.End 𝕜 V
  f : V
  m : V →ₗ[𝕜] 𝕜
  unit : m f = 1
  G : ℕ → Module.End 𝕜 V
  E : ℕ → Module.End 𝕜 V
  start : ∀ x, G 0 x = x
  high : ∀ j x, m (G (j + 1) x) = 0
  first : ∀ x, ∃ a : 𝕜, T x = a • f + (E 0 x + G 1 x)
  more : ∀ j x, T (G (j + 1) x) = E (j + 1) x + G (j + 2) x

namespace Splitting
variable (s : Splitting 𝕜 V)

def Q := center s.m s.f

def F : ℕ → V := returns (fun j ↦ s.Q.comp (s.E j)) s.f

@[simp] theorem F_zero : s.F 0 = s.f := returns_zero ..

theorem F_succ (n : ℕ) :
    s.F (n+1) = ∑ p ∈ antidiagonal n, s.Q (s.E p.1 (s.F p.2)) :=
  returns_succ ..

theorem step_center (j : ℕ) (x : V) :
    s.Q (s.T (s.G j x)) = s.Q (s.E j x) + s.G (j+1) x := by
  have hh : ∀ j, s.Q (s.G (j+1) x) = s.G (j+1) x :=
    fun j => center_of_zero s.m s.f _ (s.high j x)
  cases j with
  | zero =>
    obtain ⟨a, ha⟩ := s.first x
    have hf : s.Q (a • s.f) = 0 := center_of_smul s.m s.unit a
    rw [s.start, ha, map_add, hf, zero_add, map_add, hh]
  | succ j =>
    rw [s.more, map_add, hh]

/-- The sum over the length of the last uninterrupted excursion. -/
def packet (n : ℕ) : V :=
  ∑ p ∈ antidiagonal n, s.G p.1 (s.F p.2)

@[simp] theorem packet_zero : s.packet 0 = s.f := by
  simp [packet, s.start]

theorem packet_succ (n : ℕ) : s.packet (n+1) = s.Q (s.T (s.packet n)) := by
  rw [packet, Finset.Nat.sum_antidiagonal_succ, s.start, s.F_succ, packet, map_sum, map_sum]
  simp only [s.step_center, sum_add_distrib]

/-- The true (possibly tilted) mean of the product. -/
def omega (n : ℕ) : 𝕜 := s.m ((s.T ^ n) s.f)

theorem expansion (n : ℕ) :
    (s.T ^ n) s.f = ∑ p ∈ antidiagonal n, (s.omega p.1) • s.packet p.2 := by
  induction n with
  | zero => simp [omega, s.unit]
  | succ n ih =>
    rw [Finset.Nat.sum_antidiagonal_succ', s.packet_zero]
    simp_rw [s.packet_succ, ← map_smul, ← map_sum]
    rw [← ih]
    change _ = s.omega (n+1) • s.f + s.Q (((s.T * s.T ^ n) : Module.End 𝕜 V) s.f)
    rw [← pow_succ', Q, center_apply, omega, add_sub_cancel]

theorem expansion_full (n : ℕ) :
    (s.T ^ n) s.f = ∑ p ∈ antidiagonal n, s.omega p.1 •
      ∑ q ∈ antidiagonal p.2, s.G q.1 (s.F q.2) :=
  s.expansion n

end Splitting
end KLP.Renewal

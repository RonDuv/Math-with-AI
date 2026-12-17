import Occupation10.CovGram

/-! Project an action preserving a semidefinite form to an invariant line or plane. -/

set_option autoImplicit false
open scoped Classical
namespace Occupation10.Cov
noncomputable section

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℝ V] {S : Finset G} {B : Gram V}

structure Action (S : Finset G) (B : Gram V) where
  A : G → V → V
  one : ∀ x, A 1 x = x
  mul : ∀ g h x, A (g*h) x = A g (A h x)
  isom : ∀ g x y, B.pair (A g x) (A g y) = B.pair x y
  b : G → V
  coc : ∀ g h, b (g*h) = b g + A g (b h)
  harm : ∀ g x, ∑ s ∈ S, (B.pair (b (g*s)) x - B.pair (b g) x) = 0

namespace Action
variable (P : Action S B) (u v : V)

theorem adjoint (g : G) (x y : V) : B.pair (P.A g x) y = B.pair x (P.A g⁻¹ y) := by
  rw [← P.isom g⁻¹ (P.A g x) y, ← P.mul, inv_mul_cancel, P.one]

@[simp] theorem q_act (g : G) (x : V) : B.q (P.A g x) = B.q x := P.isom g x x

@[simp] theorem pair_zero (g : G) (x : V) : B.pair (P.A g 0) x = 0 := by
  rw [P.adjoint, B.zero_left]

def Row (g : G) (t : V) : Prop :=
  ∀ x, B.pair (P.A g x) t = B.pair (P.A g u) t * B.pair x u +
    B.pair (P.A g v) t * B.pair x v

theorem row_mul {g h : G} {t : V} (hg : P.Row u v g t)
    (hh : P.Row u v h u ∧ P.Row u v h v) : P.Row u v (g*h) t := by
  intro x
  rw [P.mul, P.mul, P.mul, hg (P.A h x), hg (P.A h u), hg (P.A h v), hh.1 x, hh.2 x]
  ring

theorem row_all (hS : Marks S) (hu : B.q u = 1) (hv : v = 0 ∨ B.q v = 1)
    (ho : B.pair u v = 0) (hs : ∀ s ∈ S, P.Row u v s u ∧ P.Row u v s v) (g : G) :
    P.Row u v g u ∧ P.Row u v g v := by
  obtain ⟨w, hw, rfl⟩ := hS.2.2 g
  induction w with
  | nil =>
    constructor
    · intro x
      simp [P.one, show B.pair u u = 1 from hu, B.symm v u, ho]
    · intro x
      rcases hv with rfl|hv
      · simp
      · simp [P.one, show B.pair v v = 1 from hv, ho]
  | cons a w ih =>
    have ha := hs a (hw a (List.mem_cons_self ..))
    have hh := ih (fun t ht => hw _ (List.mem_cons_of_mem _ ht))
    rw [List.prod_cons]
    exact ⟨P.row_mul u v ha.1 hh, P.row_mul u v ha.2 hh⟩

theorem line_row (g : G) (hu : B.q u = 1)
    (he : B.q (P.A g⁻¹ u) = (B.pair (P.A g⁻¹ u) u)^2) : P.Row u 0 g u := by
  intro x
  rw [P.adjoint, P.adjoint, B.symm x, B.symm u, B.expand _ x u hu he]
  simp

theorem plane_row (g : G) (t : V) (hu : B.q u = 1) (hv : B.q v = 1)
    (ho : B.pair u v = 0)
    (he : B.q (P.A g⁻¹ t) = (B.pair (P.A g⁻¹ t) u)^2 + (B.pair (P.A g⁻¹ t) v)^2) :
    P.Row u v g t := by
  intro x
  rw [P.adjoint, P.adjoint, P.adjoint, B.symm x, B.symm u, B.symm v]
  exact B.expand2 _ x u v hu hv ho he

def matrix (hu : B.q u = 1) (hv : v = 0 ∨ B.q v = 1) (ho : B.pair u v = 0)
    (h : ∀ g, P.Row u v g u ∧ P.Row u v g v) : Plane G where
  a g := B.pair (P.A g u) u
  b g := B.pair (P.A g v) u
  c g := B.pair (P.A g u) v
  d g := B.pair (P.A g v) v + (1 - B.q v)
  oneA := by rw [P.one]; exact hu
  oneB := by rw [P.one, B.symm]; exact ho
  oneC := by rw [P.one]; exact ho
  oneD := by rw [P.one]; unfold Gram.q; ring
  mulA g k := by rw [P.mul, (h g).1]
  mulB g k := by
    rw [P.mul, (h g).1]
    rcases hv with rfl|hv
    · simp
    · simp [hv]
  mulC g k := by
    rw [P.mul, (h g).2]
    rcases hv with rfl|hv
    · simp
    · simp [hv]
  mulD g k := by
    rw [P.mul, (h g).2]
    rcases hv with rfl|hv
    · simp [Gram.q]
    · simp [hv]
  invA g := by rw [P.adjoint, inv_inv, B.symm]
  invB g := by rw [P.adjoint, inv_inv, B.symm]
  invC g := by rw [P.adjoint, inv_inv, B.symm]
  invD g := by rw [P.adjoint, inv_inv, B.symm]

theorem vanish (hS : Marks S) (hn : ¬ Indicable G) (hu : B.q u = 1)
    (hv : v = 0 ∨ B.q v = 1) (ho : B.pair u v = 0)
    (hs : ∀ s ∈ S, P.Row u v s u ∧ P.Row u v s v) :
    ∀ g, B.pair (P.b g) u = 0 ∧ B.pair (P.b g) v = 0 := by
  have : Group.FG G := marks_fg hS
  have h := P.row_all u v hS hu hv ho hs
  obtain ⟨H, hi, hh⟩ := (P.matrix u v hu hv ho h).finite_kernel hn
  have fix (g) (hg : g ∈ H) (x : V) :
      B.pair (P.A g x) u = B.pair x u ∧ B.pair (P.A g x) v = B.pair x v := by
    have hx := hh g hg (B.pair x u, B.pair x v)
    change (B.pair (P.A g u) u * B.pair x u + B.pair (P.A g v) u * B.pair x v,
      B.pair (P.A g u) v * B.pair x u + (B.pair (P.A g v) v + (1 - B.q v)) * B.pair x v)
      = (B.pair x u, B.pair x v) at hx
    have eq : (1 - B.q v) * B.pair x v = 0 := by
      rcases hv with rfl|hv
      · simp
      · simp [hv]
    rw [add_mul, eq, add_zero, ← (h g).1 x, ← (h g).2 x] at hx
    exact Prod.mk.inj hx
  intro g
  constructor
  · refine harmonic_vanish hS hn H (fun g => B.pair (P.b g) u) ?_ (fun g => P.harm g u) g
    intro a ha b
    rw [P.coc, B.add, (fix a ha _).1]
  · refine harmonic_vanish hS hn H (fun g => B.pair (P.b g) v) ?_ (fun g => P.harm g v) g
    intro a ha b
    rw [P.coc, B.add, (fix a ha _).2]

end Action
end
end Occupation10.Cov

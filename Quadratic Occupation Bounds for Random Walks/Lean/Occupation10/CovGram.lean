import Occupation10.CovInd
import Mathlib.Analysis.Real.Sqrt

/-! Elementary quadratic form facts for the limiting covariance. -/

set_option autoImplicit false
open scoped Classical
namespace Occupation10.Cov
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℝ V]

/-- A positive semidefinite real Gram form.  A nonzero null space is allowed. -/
structure Gram (V : Type) [AddCommGroup V] [Module ℝ V] where
  pair : V → V → ℝ
  symm : ∀ x y, pair x y = pair y x
  add : ∀ x y z, pair (x + y) z = pair x z + pair y z
  smul : ∀ (t : ℝ) x y, pair (t • x) y = t * pair x y
  pos : ∀ x, 0 ≤ pair x x

namespace Gram
variable (A B D : Gram V) (x y z u v : V)

def q (x : V) := A.pair x x

theorem nonneg : 0 ≤ A.q x := A.pos x

@[simp] theorem add_right : A.pair z (x+y) = A.pair z x + A.pair z y := by
  rw [A.symm, A.add, A.symm x, A.symm y]

@[simp] theorem smul_right (t : ℝ) : A.pair y (t • x) = t * A.pair y x := by
  rw [A.symm, A.smul, A.symm x]

@[simp] theorem zero_left : A.pair 0 x = 0 := by
  simpa using A.smul 0 (0 : V) x

@[simp] theorem zero_right : A.pair x 0 = 0 := by rw [A.symm, A.zero_left]

@[simp] theorem sub_left : A.pair (x-y) z = A.pair x z - A.pair y z := by
  rw [sub_eq_add_neg, A.add, ← neg_one_smul ℝ y, A.smul]
  ring

@[simp] theorem sub_right : A.pair z (x-y) = A.pair z x - A.pair z y := by
  rw [A.symm, A.sub_left, A.symm x, A.symm y]

@[simp] theorem q_smul (t : ℝ) : A.q (t • x) = t^2 * A.q x := by
  simp only [q, A.smul, A.smul_right]
  ring

theorem null (hx : A.q x = 0) : A.pair x y = 0 := by
  have hn := A.pos ((-(A.pair y y + 1)) • x + (2 * A.pair x y) • y)
  unfold q at hx
  simp only [A.add, A.smul, A.add_right, A.smul_right, hx, A.symm y x] at hn
  nlinarith [sq_nonneg (A.pair x y)]

theorem proj (hu : A.q u = 1) : A.q (x - (A.pair x u) • u) = A.q x - (A.pair x u)^2 := by
  unfold q at *
  simp only [A.sub_left, A.sub_right, A.smul, A.smul_right, A.symm u x, hu]
  ring

theorem bessel (hu : A.q u = 1) : (A.pair x u)^2 ≤ A.q x := by
  exact sub_nonneg.mp ((A.proj x u hu).symm ▸ A.nonneg (x - (A.pair x u) • u) :
    0 ≤ A.q x - (A.pair x u)^2)

theorem proj2 (hu : A.q u = 1) (hv : A.q v = 1) (ho : A.pair u v = 0) :
    A.q (x - (A.pair x u) • u - (A.pair x v) • v) =
      A.q x - (A.pair x u)^2 - (A.pair x v)^2 := by
  have h := A.proj (x - (A.pair x u) • u) v hv
  simpa only [A.proj x u hu, A.sub_left, A.smul, ho, mul_zero, sub_zero] using h

theorem bessel2 (hu : A.q u = 1) (hv : A.q v = 1) (ho : A.pair u v = 0) :
    (A.pair x u)^2 + (A.pair x v)^2 ≤ A.q x := by
  have h := A.nonneg (x - (A.pair x u) • u - (A.pair x v) • v)
  rw [A.proj2 x u v hu hv ho] at h
  linarith

theorem expand (hu : A.q u = 1) (he : A.q x = (A.pair x u)^2) :
    A.pair x y = A.pair x u * A.pair y u := by
  have h := A.null (x - (A.pair x u) • u) y (by rw [A.proj _ _ hu, he, sub_self])
  rw [A.sub_left, A.smul, A.symm u y] at h
  exact sub_eq_zero.mp h

theorem expand2 (hu : A.q u = 1) (hv : A.q v = 1) (ho : A.pair u v = 0)
    (he : A.q x = (A.pair x u)^2 + (A.pair x v)^2) :
    A.pair x y = A.pair x u * A.pair y u + A.pair x v * A.pair y v := by
  have h := A.null (x - (A.pair x u) • u - (A.pair x v) • v) y
    (by rw [A.proj2 _ _ _ hu hv ho, he]; ring)
  rw [A.sub_left, A.sub_left, A.smul, A.smul, A.symm u y, A.symm v y] at h
  linarith

/-- A nonnegative linear combination of two forms and one rank-one term, under
an explicitly given positivity hypothesis. -/
def aux (a b : ℝ) (h : ∀ x, D.q x - b * (B.pair x u)^2 ≤ a * B.q x) : Gram V where
  pair x y := a * B.pair x y - D.pair x y + b * B.pair x u * B.pair y u
  symm x y := by rw [B.symm x y, D.symm x y]; ring
  add x y z := by simp only [B.add, D.add]; ring
  smul t x y := by simp only [B.smul, D.smul]; ring
  pos x := by specialize h x; unfold q at h; linarith

theorem eigen (a : ℝ) (h : ∀ x, D.q x ≤ a * B.q x) (he : D.q u = a * B.q u) :
    D.pair u x = a * B.pair u x := by
  let F := B.aux D (0 : V) a 0 (by simpa using h)
  have hF : F.q u = 0 := by
    simp only [F, q, aux, zero_mul, add_zero]
    exact sub_eq_zero.mpr he.symm
  have hf := F.null u x hF
  simp only [F, aux, zero_mul, add_zero] at hf
  exact (sub_eq_zero.mp hf).symm

theorem eigen2 (a b : ℝ) (h : ∀ x, D.q x - b * (B.pair x u)^2 ≤ a * B.q x)
    (he : D.q v - b * (B.pair v u)^2 = a * B.q v)
    (ho : B.pair v u = 0) : D.pair v x = a * B.pair v x := by
  let F := B.aux D u a b h
  have hF : F.q v = 0 := by
    simp only [F, q, aux]
    unfold q at he
    linarith
  have hf := F.null v x hF
  simp only [F, aux, ho, mul_zero, zero_mul, add_zero] at hf
  exact (sub_eq_zero.mp hf).symm

/-- A trace bound only on triples, as needed for the maximal two directions. -/
def Trace3 : Prop :=
  ∀ u v z, B.q u = 1 → B.q v = 1 → B.q z = 1 →
    B.pair u v = 0 → B.pair z u = 0 → B.pair z v = 0 →
    D.q u + D.q v + D.q z ≤ 1

theorem trace_residual (ht : B.Trace3 D) (hle : ∀ x, D.q x ≤ B.q x)
    (hu : B.q u = 1) (hv : B.q v = 1) (ho : B.pair u v = 0)
    (hzu : B.pair z u = 0) (hzv : B.pair z v = 0) :
    D.q z ≤ (1 - D.q u - D.q v) * B.q z := by
  rcases (B.nonneg z).eq_or_lt with hz|hz
  · rw [← hz, mul_zero]
    exact (hle z).trans hz.ge
  have hs : (Real.sqrt (B.q z))⁻¹ ^ 2 = (B.q z)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt hz.le]
  have hh := ht u v ((Real.sqrt (B.q z))⁻¹ • z) hu hv
    (by rw [B.q_smul, hs, inv_mul_cancel₀ hz.ne'])
    ho (by rw [B.smul, hzu, mul_zero]) (by rw [B.smul, hzv, mul_zero])
  rw [D.q_smul, hs, ← div_eq_inv_mul] at hh
  exact (div_le_iff₀ hz).mp (by linarith)

theorem q_residual (a : ℝ) (hu : B.q u = 1) (he : ∀ x, D.pair u x = a * B.pair u x) :
    D.q (x - (B.pair x u) • u) = D.q x - a * (B.pair x u)^2 := by
  unfold q at *
  simp only [D.sub_left, D.sub_right, D.smul, D.smul_right, D.symm x u, he, B.symm u x, hu]
  ring

theorem q_bound (ht : B.Trace3 D) (hle : ∀ x, D.q x ≤ B.q x)
    (hu : B.q u = 1) (hv : B.q v = 1) (ho : B.pair u v = 0)
    (he : ∀ x, D.pair u x = D.q u * B.pair u x)
    (he' : ∀ x, D.pair v x = D.q v * B.pair v x) :
    D.q x ≤ D.q u * (B.pair x u)^2 + D.q v * (B.pair x v)^2 +
      (1 - D.q u - D.q v) * (B.q x - (B.pair x u)^2 - (B.pair x v)^2) := by
  let y := x - (B.pair x u) • u
  have hy : B.pair y v = B.pair x v := by simp [y, B.smul, ho]
  have hr := B.trace_residual D (y - (B.pair y v) • v) u v ht hle hu hv ho
    (by simp [y, B.smul, B.symm v u, ho, show B.pair u u = 1 from hu])
    (by simp [B.smul, show B.pair v v = 1 from hv])
  rw [B.q_residual D y v _ hv he', B.proj y v hv, hy] at hr
  unfold y at hr
  rw [B.q_residual D x u _ hu he, B.proj x u hu] at hr
  linarith

end Gram
end
end Occupation10.Cov

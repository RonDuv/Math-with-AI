import OutF3.Braid.Relations
import OutF3.Braid.Positive
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleNumber
import Mathlib.LinearAlgebra.Complex.Module

/-! # Complex specialization, invertibility, and positive separation -/

namespace OutF3.Braid.Krammer

open Polynomial

private theorem map_ev {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (z : R) (v : List Term) (i : Row) : f (ev z v i) = ev (f z) v i := by
  induction v with
  | nil => exact map_zero f
  | cons t v ih =>
    rw [ev_cons, ev_cons, Pi.add_apply, Pi.add_apply, map_add, ih]
    by_cases h : i = t.row <;> simp [Term.vec, Term.val, h]

private theorem specialize {R : Type} [CommRing R] (z : R) (w : Word) (i j : Row) :
    aeval z (prod (X : ℤ[X]) w i j) = prod z w i j := by
  rw [prod_apply, prod_apply]
  simpa using map_ev (aeval z : ℤ[X] →ₐ[ℤ] R).toRingHom X (run w j) i

/-- No loss of information about the constant term at a transcendental
specialization. This is applied only to positive words. -/
theorem constant_eq {z : ℂ} (hz : Transcendental ℤ z) {u v : Word}
    (h : prod z u = prod z v) : prod (0 : ℤ) u = prod (0 : ℤ) v := by
  ext i j
  have he : prod (X : ℤ[X]) u i j = prod (X : ℤ[X]) v i j :=
    (transcendental_iff_injective.mp hz) (by rw [specialize, specialize, h])
  rw [← specialize, ← specialize (0 : ℤ) v, he]

variable {z : ℂ}

theorem twist_unit (hz : z ≠ 0) : IsUnit (prod z twist) := by
  rw [prod_twist, Algebra.smul_def, mul_one]
  have h : IsUnit (2^280 * z^2) := isUnit_iff_ne_zero.mpr
    (mul_ne_zero (pow_ne_zero _ (by exact two_ne_zero)) (pow_ne_zero _ hz))
  exact h.map _

theorem gen_unit_of_prod (k : Fin 6) (w : Word) (hk : k ∈ w)
    (hw : IsUnit (prod z w)) : IsUnit (gen z k) := by
  induction w with
  | nil => simp at hk
  | cons i w ih =>
    rw [prod_cons, IsUnit.mul_iff] at hw
    rcases List.mem_cons.mp hk with rfl | h
    · exact hw.1
    · exact ih h hw.2

theorem mem_twist : ∀ k : Fin 6, k ∈ twist := by decide +kernel

/-- A product of square matrices over a field can be invertible only if all
its factors are. Here the full twist supplies such a product. -/
noncomputable def generator (hz : z ≠ 0) (k : Fin 6) : Matrix.GeneralLinearGroup Row ℂ :=
  (gen_unit_of_prod k twist (mem_twist k) (twist_unit hz)).unit

noncomputable def rho (hz : z ≠ 0) : B7 →* Matrix.GeneralLinearGroup Row ℂ :=
  lift (generator hz) (fun i j h => Units.ext (gen_far z i j h))
    (fun i j h => Units.ext (gen_near z i j h))

theorem rho_elt (hz : z ≠ 0) (w : Word) :
    (rho hz (elt w) : Mat ℂ) = prod z w := by
  induction w with
  | nil => simp
  | cons i w ih =>
    rw [elt_cons, map_mul, Units.val_mul, ih, prod_cons]
    unfold rho
    rw [lift_σ]
    rfl

theorem rho_twist (hz : z ≠ 0) (b : B7) :
    Commute (rho hz b) (rho hz fullTwist) := by
  refine Units.ext ?_
  rw [Units.val_mul, Units.val_mul, ← elt_twist, rho_elt, prod_twist,
    Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul]

theorem rho_positive (hz : Transcendental ℤ z) (v w : Word)
    (h : rho hz.ne_zero (elt v) = rho hz.ne_zero (elt w)) : elt v = elt w := by
  refine separate (rho hz.ne_zero) ?_ v w h
  intro u t he
  have hmat := congrArg (fun a : Matrix.GeneralLinearGroup Row ℂ => a.val) he
  change (rho hz.ne_zero (elt u)).val = (rho hz.ne_zero (elt t)).val at hmat
  rw [rho_elt, rho_elt] at hmat
  unfold test
  rw [constant_eq hz hmat]

noncomputable def parameter : ℂ := algebraMap ℝ ℂ (liouvilleNumber 2)

theorem parameter_transcendental : Transcendental ℤ parameter :=
  (transcendental_algebraMap_iff (S := ℝ) (A := ℂ) Complex.ofReal_injective).mpr
    (transcendental_liouvilleNumber (m := 2) (by decide))

end OutF3.Braid.Krammer

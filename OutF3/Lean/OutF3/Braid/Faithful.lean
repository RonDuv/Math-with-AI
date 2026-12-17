import OutF3.Braid.Complex
import Mathlib.GroupTheory.Subgroup.Centralizer

/-!
# From positive words to the braid group

Positive separation itself lets us infer centrality of the full twist from
the scalar calculation. Rotating its positive expression then absorbs the
inverse of any generator. No normal form or description of the center is
needed.
-/

namespace OutF3.Braid

open Krammer

theorem commute_twist (b : B7) : Commute b fullTwist := by
  apply Subgroup.mem_centralizer_singleton_iff.mp
  apply PresentedGroup.generated_by
  intro i
  apply Subgroup.mem_centralizer_singleton_iff.mpr
  change σ i * fullTwist = fullTwist * σ i
  have hz := parameter_transcendental
  have hm : rho hz.ne_zero (elt ([i] ++ twist)) = rho hz.ne_zero (elt (twist ++ [i])) := by
    simpa using (rho_twist hz.ne_zero (σ i)).eq
  simpa using rho_positive hz _ _ hm

namespace Krammer

private def Fraction (b : B7) : Prop := ∃ (n : ℕ) (w : Word), b * fullTwist ^ n = elt w

private theorem Fraction.mul {x y : B7} (hx : Fraction x) (hy : Fraction y) : Fraction (x * y) := by
  obtain ⟨m, v, hv⟩ := hx
  obtain ⟨n, w, hw⟩ := hy
  refine ⟨m + n, v ++ w, ?_⟩
  rw [elt_append, ← hv, ← hw, pow_add, mul_assoc x, ← mul_assoc y,
    ((commute_twist y).pow_right m).eq, mul_assoc, mul_assoc]

private theorem inv_fraction (i : Fin 6) : Fraction (σ i)⁻¹ := by
  obtain ⟨s, t, he⟩ := List.append_of_mem (mem_twist i)
  have hf : fullTwist = elt s * (σ i * elt t) := by
    rw [← elt_twist, he, elt_append, elt_cons]
  have hr : fullTwist = σ i * elt t * elt s := by
    apply mul_left_cancel (a := elt s)
    rw [(commute_twist (elt s)).eq, ← mul_assoc, ← hf]
  exact ⟨1, t ++ s, by rw [pow_one, hr, elt_append, mul_assoc, inv_mul_cancel_left]⟩

theorem positive_fraction (b : B7) : ∃ (n : ℕ) (w : Word), b * fullTwist ^ n = elt w := by
  have ho : Fraction 1 := ⟨0, [], by simp⟩
  let S : Subgroup B7 :=
    { carrier := {b | Fraction b ∧ Fraction b⁻¹}
      one_mem' := ⟨ho, by simpa using ho⟩
      mul_mem' := fun {x y} hx hy =>
        ⟨hx.1.mul hy.1, by rw [mul_inv_rev]; exact hy.2.mul hx.2⟩
      inv_mem' := fun {x} hx => ⟨hx.2, by rw [inv_inv]; exact hx.1⟩ }
  exact (PresentedGroup.generated_by rel S
    (fun i => ⟨⟨0, [i], by simp [σ]⟩, inv_fraction i⟩) b).1

private theorem power_positive (n : ℕ) : ∃ v : Word, fullTwist ^ n = elt v := by
  induction n with
  | zero => exact ⟨[], by simp⟩
  | succ n ih =>
    obtain ⟨v, hv⟩ := ih
    exact ⟨v ++ twist, by rw [elt_append, elt_twist, ← hv, pow_succ]⟩

theorem rho_injective {z : ℂ} (hz : Transcendental ℤ z) :
    Function.Injective (rho hz.ne_zero) := by
  intro x y he
  obtain ⟨n, w, hw⟩ := positive_fraction (x⁻¹ * y)
  obtain ⟨v, hv⟩ := power_positive n
  have hm : rho hz.ne_zero (elt w) = rho hz.ne_zero (elt v) := by
    rw [← hw, ← hv, map_mul, map_mul, map_inv, he, inv_mul_cancel, one_mul]
  have h := rho_positive hz w v hm
  rw [← hw, ← hv] at h
  exact inv_mul_eq_one.mp (mul_right_cancel (h.trans (one_mul _).symm))

end Krammer

/-- A specific faithful 21-dimensional complex representation of B7. -/
noncomputable def braidRep : B7 →* Matrix.GeneralLinearGroup (Fin 21) ℂ :=
  rho parameter_transcendental.ne_zero

theorem braidRep_injective : Function.Injective braidRep :=
  rho_injective parameter_transcendental

theorem linear_B7 : ∃ d : ℕ, 0 < d ∧
    ∃ ρ : B7 →* Matrix.GeneralLinearGroup (Fin d) ℂ, Function.Injective ρ :=
  ⟨21, by decide, braidRep, braidRep_injective⟩

end OutF3.Braid

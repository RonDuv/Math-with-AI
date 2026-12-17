import DoubleWeight.Product
import Power

/-!
A bounded harmonic function on the product has two sections. Subtracting
their equations multiplies the transition operator by `2a - 1`, of absolute
value strictly below one. The sections coincide and are harmonic on the base.
-/

open scoped BigOperators
set_option autoImplicit false

namespace LiouvilleProblem.DoubleWeight

open Reduction

variable {G : Type} [Group G] {μ : G →₀ ℝ} {a : ℝ}

/-- A strict scalar contraction of an averaging operator has no nonzero
bounded fixed point. -/
theorem contracted_zero (hμ : Admissible μ) {r : ℝ} (hr : |r| < 1)
    {u : G → ℝ} {B : ℝ} (hB : ∀ x, |u x| ≤ B)
    (hu : ∀ x, u x = r * Power.step μ u x) (x : G) : u x = 0 := by
  let S := Set.range (fun y => |u y|)
  have hb : BddAbove S := by
    refine ⟨B, ?_⟩
    rintro _ ⟨y, rfl⟩
    exact hB y
  have hle (y : G) : |u y| ≤ sSup S := le_csSup hb ⟨y, rfl⟩
  have hm : sSup S ≤ |r| * sSup S := by
    apply csSup_le (show S.Nonempty from ⟨|u 1|, 1, rfl⟩)
    rintro _ ⟨y, rfl⟩
    dsimp only
    rw [hu y, abs_mul]
    exact mul_le_mul_of_nonneg_left (Power.step_bounded hμ hle y) (abs_nonneg _)
  have hs : sSup S ≤ 0 := by
    by_contra! hs
    exact (not_lt_of_ge hm) (by simpa using mul_lt_mul_of_pos_right hr hs)
  exact abs_eq_zero.mp (le_antisymm ((hle x).trans hs) (abs_nonneg _))

theorem liouville_productLaw (hμ : Admissible μ) (hL : Liouville μ)
    (ha : 0 < a) (ha' : a < 1) : Liouville (productLaw μ a) := by
  rintro f ⟨C,hC⟩ hf ⟨x,b⟩ ⟨y,d⟩
  let u := fun s => f (s,1)
  let v := fun s => f (s,flip)
  have hu (z : G) : u z = eval μ (fun s => a * u (z*s) + (1-a) * v (z*s)) := by
    have h : u z = eval (productLaw μ a) (fun s => f ((z,1) * s)) := hf _
    rw [eval_productLaw μ ha ha'] at h
    simpa only [Prod.mk_mul_mk, one_mul] using h
  have hv (z : G) : v z = eval μ (fun s => a * v (z*s) + (1-a) * u (z*s)) := by
    have h : v z = eval (productLaw μ a) (fun s => f ((z,flip) * s)) := hf _
    rw [eval_productLaw μ ha ha'] at h
    simpa only [Prod.mk_mul_mk, mul_one, flip_mul] using h
  let D := fun s => u s - v s
  have hD (s : G) : |D s| ≤ C + C :=
    (abs_sub _ _).trans (add_le_add (hC _) (hC _))
  have he (z : G) : D z = (2*a-1) * Power.step μ D z := by
    change u z - v z = _
    rw [hu z, hv z]
    unfold eval Power.step Lift.mean
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    dsimp only [D]
    ring
  have hr : |2*a-1| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have huv (z : G) : u z = v z := sub_eq_zero.mp (contracted_zero hμ hr hD he z)
  have hbase (z : G) : u z = ∑ s ∈ μ.support, μ s * u (z * s) := by
    rw [hu z]
    refine Finset.sum_congr rfl fun s _ => ?_
    dsimp only
    rw [← huv (z * s)]
    ring
  have hsec (z : G) (j : Bit) : f (z,j) = u z := by
    rcases bit_cases j with rfl | rfl
    · rfl
    · exact (huv z).symm
  rw [hsec, hsec]
  exact hL u ⟨C, fun _ => hC _⟩ hbase x y

/-- A boost at `(c,1)` projects to the same boost at `c` on the base. -/
theorem liouville_of_boost_productLaw (ha : 0 < a) (ha' : a < 1) {c : G} {w : ℝ}
    (h : Liouville (boost (productLaw μ a) (c,1) w)) :
    Liouville (boost μ c w) := by
  rintro f ⟨C,hC⟩ hf x y
  let F := fun z : G × Bit => f z.1
  have hF (z : G × Bit) : F z = eval (boost (productLaw μ a) (c,1) w) (fun s => F (z * s)) := by
    have hb : f z.1 = eval (boost μ c w) (fun s => f (z.1 * s)) := hf _
    rw [eval_boost] at hb ⊢
    change f z.1 = (1+w)⁻¹ * (eval (productLaw μ a) (fun s => f (z.1 * s.1)) + w * f (z.1*c))
    rw [eval_project μ ha ha' (fun s => f (z.1 * s))]
    exact hb
  exact h F ⟨C, fun _ => hC _⟩ hF (x,1) (y,1)

end LiouvilleProblem.DoubleWeight

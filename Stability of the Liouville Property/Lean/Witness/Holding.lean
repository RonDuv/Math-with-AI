import Witness.Dropping

/-! Add one hold with the same mass as the write and renormalize.
    This expresses the law used in the finite estimator in terms of the
    seven actual masses and the last generator alone. -/
open scoped BigOperators
set_option autoImplicit false
noncomputable section

namespace LiouvilleProblem.Seven
open Classical Bank Boundary Ray RankTest

variable {A G : Type} [Fintype A] [Group G]

def held (ρ : G →₀ ℝ) (w : G) : G →₀ ℝ :=
  (1 + ρ w)⁻¹ • (ρ + Finsupp.single 1 (ρ w))

theorem pushed_atom {s : A → G} (hi : Function.Injective s) (P : Law A) (a : A) :
    pushed s P (s a) = P.val a := by
  rw [pushed_apply, mass, Law.prob, Law.cons _ 0]
  simp only [Law.zero,endpoint_cons,endpoint_nil,mul_one]
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
  · simp [bit]
  · intro b _ hne
    simp [bit,hi.ne hne]

theorem scaled_atom (P : Law A) (s : A → G) (m : ℝ) (x : G) :
    m * pushed s P x = ∑ a, (m * P.val a) * bit (s a = x) := by
  rw [pushed_apply, mass, Law.prob, Law.cons _ 0]
  simp only [Law.zero,endpoint_cons,endpoint_nil,mul_one,Finset.mul_sum,mul_assoc]

theorem twice_mass (W : Charge) (s : Option Color × Bool → G)
    (hid : s (none,false) = 1) (hm : ∀ c, s (some c,false) = s (some c,true)) (x : G) :
    (twice W).M * pushed s (joint (twice W).law fair) x =
    W.M * pushed (fun a => s (a,true)) W.law x + W.ε * bit (1 = x) := by
  rw [scaled_atom, scaled_atom]
  simp only [rescale, rescale_joint]
  rw [Fintype.sum_prod_type,Fintype.sum_option,Fintype.sum_option]
  have hr (c : Color) : rate (2 * W.ε) W.w (some c) = rate W.ε W.w (some c) := by
    rcases c with ⟨_|t,b⟩ <;> rfl
  simp only [Fintype.sum_bool, hid, hm, hr, show ∀ a, rate a W.w none = a from fun a => rfl]
  simp_rw [show ∀ a b : ℝ, a * (1/2) * b + a * (1/2) * b = a*b from fun a b => by ring]
  ring

theorem twice_total (W : Charge) : (twice W).M = W.M + W.ε := by
  have hr (c : Color) : rate (2 * W.ε) W.w (some c) = rate W.ε W.w (some c) := by
    rcases c with ⟨_|t,b⟩ <;> rfl
  simp only [Charge.M, total, Fintype.sum_option, twice, hr, show ∀ a, rate a W.w none = a from fun a => rfl]
  ring

theorem held_eq (W : Charge) (s : Option Color × Bool → G)
    (hid : s (none,false) = 1) (hm : ∀ c, s (some c,false) = s (some c,true))
    (hi : Function.Injective (fun a => s (a,true))) :
    held (pushed (fun a => s (a,true)) W.law) (s (none,true)) =
      pushed s (joint (twice W).law fair) := by
  have h : pushed (fun a => s (a,true)) W.law (s (none,true)) = W.ε / W.M :=
    pushed_atom hi W.law none
  ext x
  rw [held, h, Finsupp.smul_apply, smul_eq_mul, Finsupp.add_apply, Finsupp.single_apply]
  have hw := W.total_pos
  have hε := W.pos
  have hm' := twice_mass W s hid hm x
  rw [twice_total] at hm'
  have he : (if 1 = x then W.ε / W.M else 0) = W.ε / W.M * bit (1 = x) := by
    by_cases hx : 1 = x <;> simp [hx,bit]
  rw [he, mul_comm, ← div_eq_mul_inv, div_eq_iff (by positivity : 1 + W.ε / W.M ≠ 0)]
  field_simp
  linarith only [hm']

end LiouvilleProblem.Seven

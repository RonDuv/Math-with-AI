import Boundary.Bridge
import Ray.Law

/-! Remove the holding probability from the fair-bit law. Doubling the original
write rate gives each of the nontrivial write and the hold the desired rate.
The holding term vanishes in the harmonicity equation in differences. -/

open scoped BigOperators
set_option autoImplicit false
noncomputable section

namespace LiouvilleProblem.Seven
open Bank Boundary Ray RankTest

def twice (W : Charge) : Charge :=
  ⟨2 * W.ε, W.w, mul_pos zero_lt_two W.pos, W.w_pos⟩

variable {A G : Type} [Fintype A] [Group G]

private theorem harmonic_diff (P : Law A) (s : A → G) (f : G → ℝ) {z : ℝ} (hz : z ≠ 0) :
    Harmonic P s f ↔ ∀ x, ∑ a, (z * P.val a) * (f (x * s a) - f x) = 0 := by
  unfold Harmonic step
  refine forall_congr' fun x => ?_
  simp only [mul_assoc, ← Finset.mul_sum, mul_eq_zero, or_iff_right hz]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, P.norm, one_mul, sub_eq_zero]
  exact eq_comm

theorem rescale (W : Charge) (a : Option Color) :
    W.M * W.law.val a = rate W.ε W.w a :=
  mul_div_cancel₀ _ W.total_pos.ne'

theorem rescale_joint (W : Charge) (a : Option Color × Bool) :
    (twice W).M * (joint (twice W).law fair).val a =
      rate (2 * W.ε) W.w a.1 * (1/2) := by
  change (twice W).M * ((twice W).law.val a.1 * (1/2)) = _
  rw [← mul_assoc, rescale]
  rfl

theorem harmonic_drop (W : Charge) (s : Option Color × Bool → G)
    (hid : s (none,false) = 1) (hm : ∀ c, s (some c,false) = s (some c,true)) (f : G → ℝ) :
    Harmonic W.law (fun a => s (a,true)) f ↔ Harmonic (joint (twice W).law fair) s f := by
  rw [harmonic_diff _ _ _ W.total_pos.ne', harmonic_diff _ _ _ (twice W).total_pos.ne']
  simp only [rescale, rescale_joint]
  refine forall_congr' fun x => ?_
  rw [Fintype.sum_prod_type]
  refine iff_of_eq (congrArg (fun y : ℝ => y = 0) ?_)
  apply Finset.sum_congr rfl
  rintro (_|c) _
  · rw [Fintype.sum_bool]
    simp only [rate, hid, mul_one, sub_self, mul_zero, add_zero]
    ring
  · have hr : rate (2 * W.ε) W.w (some c) = rate W.ε W.w (some c) := by
      rcases c with ⟨_|t,b⟩ <;> rfl
    rw [Fintype.sum_bool]
    simp only [hm, hr]
    ring

variable {V : Type} [AddCommGroup V] [Module F V]
variable (g : Color → Tensor.Aut V) (v : V)

/-- Keep the nontrivial write and each of the six color moves. -/
def letter (a : Option Color) : generated (symbol g v) :=
  generator (symbol g v) (a,true)

theorem letter_closure : Subgroup.closure (Set.range (letter g v)) = ⊤ := by
  apply top_unique
  rw [← generator_closure (symbol g v)]
  apply (Subgroup.closure_le _).2
  rintro _ ⟨⟨_|c,b⟩,rfl⟩
  · cases b
    · exact (Subgroup.closure (Set.range (letter g v))).one_mem
    · exact Subgroup.subset_closure (Set.mem_range_self none)
  · exact Subgroup.subset_closure (Set.mem_range_self (some c))

theorem liouville_drop (W : Charge) :
    Liouville (pushed (letter g v) W.law) ↔
      Invariant (joint (twice W).law fair) (symbol g v) := by
  have hj := joint_pos _ _ (twice W).law_pos fair_pos
  rw [← liouville_iff_invariant _ _ hj]
  unfold Liouville
  refine forall_congr' fun f => ?_
  rw [harmonic_pushed_iff _ _ W.law_pos, harmonic_pushed_iff _ _ hj]
  rw [← harmonic_drop W (generator (symbol g v)) rfl (fun _ => rfl) f]
  rfl

end LiouvilleProblem.Seven

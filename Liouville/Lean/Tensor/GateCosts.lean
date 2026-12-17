import Tensor.Gate

/-! For a fixed history, charge the losses from keeping only small intervals
at retained times and using a finite table. -/
open scoped BigOperators TensorProduct
open LiouvilleProblem.RankTest Module
set_option autoImplicit false
noncomputable section
namespace LiouvilleProblem.Tensor
open Classical

theorem discard_cost {I : Type} [Fintype I] (bad : I → Prop) (R W : I → ℕ) {D : ℕ}
    (hD : 0 < D) (hR : ∀ i, R i ≤ W i) :
    (∑ i, (R i : ℝ)) ≤
      (∑ i ∈ Finset.univ.filter (fun i => ¬bad i ∧ W i ≤ D), (R i : ℝ)) +
      (∑ i, flag (bad i) * (W i : ℝ)) + 1/(D:ℝ) * ∑ i, (W i : ℝ)^2 := by
  rw [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have hr : (R i : ℝ) ≤ W i := Nat.cast_le.mpr (hR i)
  by_cases hi : bad i
  · simp [hi,flag]
    exact hr.trans (le_add_of_nonneg_right (by positivity))
  · by_cases hw : W i ≤ D
    · simp [hi,hw,flag]
      positivity
    · simp [hi,hw,flag]
      have hd : (D:ℝ) ≤ W i := Nat.cast_le.mpr (le_of_not_ge hw)
      refine hr.trans ?_
      rw [← div_eq_inv_mul, le_div_iff₀ (by positivity), sq]
      exact mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _)

theorem finite_loss {T : Type} [Finite T] (p : Law T) (F : T → ℝ)
    (bad : T → Prop) (a B δ : ℝ)
    (hB : 0 ≤ B) (hF : ∀ t, a ≤ F t + B * flag (bad t))
    (hbad : p.E (fun t => flag (bad t)) ≤ δ) : a ≤ p.E F + δ * B := by
  have h := (p.has_const a).le ((p.has_finite F).add
    ((p.has_finite (fun t => flag (bad t))).mul B)) hF
  rw [mul_comm δ]
  exact h.trans (add_le_add_right (mul_le_mul_of_nonneg_left hbad hB) _)

namespace Gate
variable {t : Test} {X Y A E J : Type} [AddCommGroup A] [Module F A]
    [AddCommGroup E] [Module F E] (q : Gate t X Y A E J) (z : A ⊗[F] E)
    {n k D l : ℕ}

def keep (y : Fin n → Y) (u : Fin (n+1) → LowerWord X) (k D : ℕ) :=
  Finset.univ.filter fun i : Fin (n+1) => ¬failed (q.cols y) k i.val ∧ writes (u i) ≤ D

variable [FiniteDimensional F A] [FiniteDimensional F E] [Finite J]
attribute [local instance] finite_aut

omit [FiniteDimensional F A] [FiniteDimensional F E] [Finite J] in
theorem kept_le (y : Fin n → Y) (u : Fin (n+1) → LowerWord X) (k D : ℕ) :
    (∑ i ∈ q.keep y u k D, (size q.lower z (u i) : ℝ)) ≤
      (∑ i, (writes (u i) : ℝ)) := by
  refine le_trans ?_ (Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      (Nat.cast_le (α := ℝ)).mpr (size_le q.lower z (u i))))
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.cast_nonneg _)

theorem kept_cost (y : Fin n → Y) (u : Fin (n+1) → LowerWord X)
    (hd : k*D + (n+1+l) + 1 ≤ finrank F E) (hk : 0 < k) :
    (∑ i ∈ q.keep y u k D, (size q.lower z (u i) : ℝ)) ≤
      (Law.uniform (J → Aut E)).E (fun T => q.rank z T y u) +
      1/(2^l:ℝ) * (∑ i, (writes (u i) : ℝ)) +
      flag (¬Function.Injective (q.index ∘ y)) * (∑ i, (writes (u i) : ℝ)) := by
  let p := Law.uniform (J → Aut E)
  let s := q.keep y u k D
  let bad := fun T => ¬independentSum s (fun i => q.cols y i.val)
    (q.localSpace z y u) (q.rotations T y u)
  have hnn : 0 ≤ p.E (fun T => q.rank z T y u) :=
    (p.has_finite _).nonneg (fun _ => Nat.cast_nonneg _)
  by_cases hidx : Function.Injective (q.index ∘ y)
  · rw [flag, ite_eq_right (not_not.mpr hidx), zero_mul, add_zero]
    apply finite_loss p _ bad
    · positivity
    · intro T
      by_cases hT : bad T
      · rw [flag, ite_eq_left hT, mul_one]
        exact (q.kept_le z y u k D).trans (le_add_of_nonneg_left (Nat.cast_nonneg _))
      · rw [flag, ite_eq_right hT, mul_zero, add_zero]
        exact q.retained_rank z T y u s (not_not.mp hT)
    · have hcard : Nat.card {T : J → Aut E // bad T} * 2^l ≤ Nat.card (J → Aut E) := by
        apply transverse_table (q.index ∘ y) hidx (q.step y u) (q.injective_step y u)
          s (q.cols y) (q.localSpace z y u) k D l _ hd hk
        · intro i hi
          exact (Finset.mem_filter.mp hi).2.1
        · intro i hi
          rw [local_size]
          exact (size_le _ _ _).trans (Finset.mem_filter.mp hi).2.2
      simpa using Law.uniform_flag_le bad (m := 2^l) (by positivity) hcard
  · rw [flag, ite_eq_left hidx, one_mul]
    exact (q.kept_le z y u k D).trans (le_add_of_nonneg_left (add_nonneg hnn (by positivity)))

theorem conditional_cost (y : Fin n → Y) (u : Fin (n+1) → LowerWord X)
    (hd : k*D + (n+1+l) + 1 ≤ finrank F E) (hk : 0 < k) (hD : 0 < D) :
    (∑ i, (size q.lower z (u i) : ℝ)) ≤
      (Law.uniform (J → Aut E)).E (fun T => q.rank z T y u) +
      1/(2^l:ℝ) * (∑ i, (writes (u i) : ℝ)) +
      flag (¬Function.Injective (q.index ∘ y)) * (∑ i, (writes (u i) : ℝ)) +
      (∑ i, flag (failed (q.cols y) k i.val) * (writes (u i) : ℝ)) +
      1/(D:ℝ) * (∑ i, (writes (u i) : ℝ)^2) :=
  by
    have h₁ := discard_cost (I := Fin (n+1)) (fun i => failed (q.cols y) k i.val)
      (fun i => size q.lower z (u i)) (fun i => writes (u i)) hD
      (fun i => size_le q.lower z (u i))
    have h₂ := q.kept_cost z y u hd hk
    unfold keep at h₂
    refine le_trans h₁ ?_
    exact add_le_add (add_le_add h₂ le_rfl) le_rfl

end Gate
end LiouvilleProblem.Tensor

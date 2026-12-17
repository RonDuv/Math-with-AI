import Occupation10.CovSequence

/-! The martingale variance computation with an explicit error for a small drift. -/
set_option autoImplicit false
open Filter
open scoped Classical Topology InnerProductSpace
namespace Occupation10.Cov
noncomputable section

variable {G E : Type} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {S : Finset G} {π : G →* E ≃ₗᵢ[ℝ] E}

namespace Violation
variable (T : Violation S π) (hS : Marks S)
include hS

theorem norm_block (n j : ℕ) :
    block S j (fun x => ‖T.b n x‖) ≤ j * Real.sqrt (S.card : ℝ) := by
  induction j with
  | zero => simp [block, T.one]
  | succ j ih =>
    rw [block_right]
    calc
      _ ≤ block S j (fun g => ‖T.b n g‖ + Real.sqrt (S.card : ℝ)) := by
        apply (mean_block hS j).mono
        intro g
        have h := avg_mono (S := S) (f := fun s => ‖T.b n (g*s)‖)
          (g := fun _ => ‖T.b n g‖ + Real.sqrt (S.card : ℝ)) (fun s hs => by
            rw [T.coc]
            exact (norm_add_le _ _).trans (add_le_add le_rfl
              (((π g).norm_map _).trans_le (T.generator n hs))))
        rwa [avg_const hS.1] at h
      _ ≤ _ := by
        rw [(mean_block hS j).add, (mean_block hS j).const,
          Nat.cast_succ, add_mul, one_mul]
        exact add_le_add ih le_rfl

theorem norm_times (n : ℕ) :
    times S n (fun x => ‖T.b n x‖) ≤ (n + 1 : ℝ) * Real.sqrt (S.card : ℝ) := by
  unfold times
  have h := avg_mono (S := Finset.range (n+1))
    (f := fun j => block S j (fun x => ‖T.b n x‖))
    (g := fun _ => (n + 1 : ℝ) * Real.sqrt (S.card : ℝ)) (fun j hj =>
      (T.norm_block hS n j).trans (mul_le_mul_of_nonneg_right
        (by exact_mod_cast (Finset.mem_range.mp hj).le) (Real.sqrt_nonneg _)))
  rwa [avg_const (by simp)] at h

theorem increment (n : ℕ) (g : G) :
    avg S (fun s => ⟪T.w n, T.b n (g*s)⟫_ℝ ^ 2) - ⟪T.w n, T.b n g⟫_ℝ ^ 2 ≤
      avg S (fun s => coeff π (T.w n) (T.b n s) g ^ 2) +
      (2 * err n ^ 2) * ‖T.b n g‖ := by
  let a := ⟪T.w n, T.b n g⟫_ℝ
  let f (s : G) := coeff π (T.w n) (T.b n s) g
  have e (s : G) : ⟪T.w n, T.b n (g*s)⟫_ℝ ^ 2 =
      a^2 + f s ^ 2 + (2*a) * f s := by
    unfold a f coeff
    rw [T.coc, inner_add_right]
    ring
  have h1 : |a| ≤ ‖T.b n g‖ := by
    simpa only [T.unit, one_mul] using abs_real_inner_le_norm (T.w n) (T.b n g)
  have h2 : |avg S f| ≤ (err n)^2 := by
    simpa only [f, coeff, T.unit, one_mul] using T.avg_drift n g (T.w n)
  have hab : a * avg S f ≤ ‖T.b n g‖ * err n ^ 2 :=
    (le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _))
  simp only [e, avg_add, avg_const hS.1, avg_mul]
  change a^2 + avg S (fun s => f s ^ 2) + 2*a * avg S f - a^2 ≤
    avg S (fun s => f s ^ 2) + 2 * err n ^ 2 * ‖T.b n g‖
  linarith only [hab]

theorem finite_estimate (n : ℕ) :
    2 / 5 ≤ avg S (fun s => ((T.forms hS).term n).q (T.b n s)) +
      (2 * Real.sqrt (S.card : ℝ)) * err n := by
  have ht := mean_times hS n
  have h := ht.mono (T.increment hS n)
  rw [telescope hS n (fun g => ⟪T.w n, T.b n g⟫_ℝ ^ 2), T.one, inner_zero_right,
    zero_pow (by decide : 2 ≠ 0), sub_zero, ht.add, ht.mul,
    ht.interchange S (fun s g => coeff π (T.w n) (T.b n s) g ^ 2)] at h
  simp only [forms, cov_q]
  refine (T.large n).le.trans (h.trans (add_le_add le_rfl ?_))
  calc
    _ ≤ (2 * err n ^ 2) * ((n + 1 : ℝ) * Real.sqrt (S.card : ℝ)) :=
      mul_le_mul_of_nonneg_left (T.norm_times hS n) (by positivity)
    _ = _ := by
      unfold err
      field_simp

theorem large_limit :
    2 / 5 ≤ avg S (fun s => (T.forms hS).limit.q (T.seqB hS s)) := by
  have ht := (tendsto_avg S (fun s _ => (T.forms hS).lim_q (T.seqB hS s))).add
    (err_tends.const_mul (2 * Real.sqrt (S.card : ℝ)))
  rw [mul_zero, add_zero] at ht
  exact ge_of_tendsto' ht (T.finite_estimate hS)

include T in
theorem impossible (hn : ¬ Indicable G) : False := by
  have h : Bad (T.action hS) (T.forms hS).limit := {
    le := (T.forms hS).limit_le
    trace := cov_trace π hS T.w T.unit
    stat := T.stationary hS
    energy := T.energy_limit hS
    large := T.large_limit hS
    best := (T.forms hS).best (T.w 0) (T.unit 0)
  }
  exact h.impossible hS hn

end Violation
end
end Occupation10.Cov

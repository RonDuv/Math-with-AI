import Occupation10.CovTrace

/-! The limiting action, its harmonic cocycle, and the stationary form. -/
set_option autoImplicit false
open Filter
open scoped Classical Topology InnerProductSpace
namespace Occupation10.Cov
noncomputable section

variable {G E : Type} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {S : Finset G} {π : G →* E ≃ₗᵢ[ℝ] E}

/-- A normalized sequence violating the target block estimate. -/
structure Violation (S : Finset G) (π : G →* E ≃ₗᵢ[ℝ] E) where
  b : ℕ → G → E
  w : ℕ → E
  unit : ∀ n, ‖w n‖ = 1
  one : ∀ n, b n 1 = 0
  coc : ∀ n g h, b n (g*h) = b n g + π g (b n h)
  energy : ∀ n, avg S (fun s => ‖b n s‖^2) = 1
  drift : ∀ n, ‖((S.card : ℝ)⁻¹ • ∑ s ∈ S, b n s)‖ ≤ (err n)^2
  large : ∀ n, 2 / 5 < block S (n+1) (fun g => ⟪w n, b n g⟫_ℝ ^ 2) * err n

def rot (π : G →* E ≃ₗᵢ[ℝ] E) (g : G) (x : Seq E) : Seq E :=
  ⟨fun n => π g (x.val n), by
    obtain ⟨a, _, h⟩ := exists_bound x
    exact ⟨a, fun n => ((π g).norm_map _).trans_le (h n)⟩⟩

theorem rot_isom (π : G →* E ≃ₗᵢ[ℝ] E) (g : G) (x y : Seq E) :
    (Forms.base E).pair (rot π g x) (rot π g y) = (Forms.base E).pair x y := by
  apply tendsto_nhds_unique (Forms.lim_inner _ _)
  apply (Forms.lim_inner x y).congr'
  exact Eventually.of_forall fun n => ((π g).inner_map_map (x.val n) (y.val n)).symm

namespace Violation
variable (T : Violation S π) (hS : Marks S)

theorem generator (n : ℕ) {s : G} (hs : s ∈ S) :
    ‖T.b n s‖ ≤ Real.sqrt (S.card : ℝ) := by
  have h : 0 < (S.card : ℝ) := by exact_mod_cast (Finset.card_pos.mpr ⟨s, hs⟩)
  have he := (div_eq_iff h.ne').mp (T.energy n)
  rw [one_mul] at he
  apply Real.le_sqrt_of_sq_le
  rw [← he]
  exact Finset.single_le_sum (f := fun t => ‖T.b n t‖^2) (fun _ _ => sq_nonneg _) hs

include hS in
theorem bdd (g : G) : ∃ c : ℝ, ∀ n, ‖T.b n g‖ ≤ c := by
  obtain ⟨w, hw, rfl⟩ := hS.2.2 g
  induction w with
  | nil => exact ⟨0, by simp [T.one]⟩
  | cons s w ih =>
    obtain ⟨c, hc⟩ := ih (fun x hx => hw _ (List.mem_cons_of_mem _ hx))
    refine ⟨Real.sqrt (S.card : ℝ) + c, fun n => ?_⟩
    rw [List.prod_cons, T.coc]
    exact (norm_add_le _ _).trans (add_le_add
      (T.generator n (hw _ (List.mem_cons_self ..))) (((π s).norm_map _).trans_le (hc n)))

def seqB (hS : Marks S) (g : G) : Seq E := ⟨fun n => T.b n g, T.bdd hS g⟩

theorem avg_drift (n : ℕ) (g : G) (w : E) :
    |avg S (fun s => ⟪w, π g (T.b n s)⟫_ℝ)| ≤ ‖w‖ * (err n)^2 := by
  let d := (S.card : ℝ)⁻¹ • ∑ s ∈ S, T.b n s
  have h := (abs_real_inner_le_norm w (π g d)).trans
    (mul_le_mul_of_nonneg_left (((π g).norm_map d).trans_le (T.drift n)) (norm_nonneg _))
  simpa only [d, map_smul, map_sum, real_inner_smul_right, inner_sum, avg, div_eq_inv_mul] using h

include hS in
theorem harmonic (g : G) (x : Seq E) :
    ∑ s ∈ S, ((Forms.base E).pair (T.seqB hS (g*s)) x -
      (Forms.base E).pair (T.seqB hS g) x) = 0 := by
  obtain ⟨c, hc, hx⟩ := exists_bound x
  have lim := tendsto_avg S (fun s _ =>
    (Forms.lim_inner (T.seqB hS (g*s)) x).sub (Forms.lim_inner (T.seqB hS g) x))
  have hz := zero_of_err lim (C := c) (by
    intro n
    change |avg S (fun s => ⟪T.b n (g*s), x.val n⟫_ℝ - ⟪T.b n g, x.val n⟫_ℝ)| ≤ _
    simp only [T.coc, real_inner_comm (x.val n), inner_add_right, add_sub_cancel_left]
    exact (T.avg_drift n g (x.val n)).trans
      (mul_le_mul (hx n) (show err n ^ 2 ≤ err n by nlinarith [err_pos n, err_le n]) (sq_nonneg _) hc))
  have hp : 0 < (S.card : ℝ) := by exact_mod_cast hS.1.card_pos
  exact (div_eq_zero_iff.mp hz).resolve_right hp.ne'

def action (hS : Marks S) : Action S (Forms.base E) where
  A := rot π
  one x := Subtype.ext (funext fun n => rep_one π (x.val n))
  mul g h x := Subtype.ext (funext fun n => rep_mul π g h (x.val n))
  isom := rot_isom π
  b := T.seqB hS
  coc g h := Subtype.ext (funext fun n => T.coc n g h)
  harm := T.harmonic hS

def forms (hS : Marks S) : Forms E := covForms π hS T.w T.unit

include hS in
theorem energy_limit :
    avg S (fun s => (Forms.base E).q (T.seqB hS s)) = 1 := by
  apply tendsto_nhds_unique (tendsto_avg S (fun s _ => Forms.lim_norm (T.seqB hS s)))
  exact (tendsto_const_nhds (x := (1:ℝ))).congr' (Eventually.of_forall fun n =>
    (T.energy n).symm)

include hS in
theorem shift_identity (n : ℕ) (x : E) :
    avg S (fun s => ((T.forms hS).term n).q (π s x)) - ((T.forms hS).term n).q x =
      (block S (n+1) (fun g => coeff π (T.w n) x g ^ 2) -
        coeff π (T.w n) x 1 ^ 2) * err n := by
  have h := telescope hS n (fun g => coeff π (T.w n) x g ^ 2)
  rw [(mean_times hS n).sub,
    (mean_times hS n).interchange S (fun s g => coeff π (T.w n) x (g*s) ^ 2)] at h
  simp only [forms, cov_q, coeff, rep_mul] at h ⊢
  exact h

include hS in
theorem stationary (x : Seq E) :
    avg S (fun s => (T.forms hS).limit.q (rot π s x)) = (T.forms hS).limit.q x := by
  obtain ⟨c, _, hc⟩ := exists_bound x
  rw [← sub_eq_zero]
  refine zero_of_err ((tendsto_avg S (fun s _ => (T.forms hS).lim_q (rot π s x))).sub
    ((T.forms hS).lim_q x)) (C := c^2) ?_
  intro n
  change |avg S (fun s => ((T.forms hS).term n).q (π s (x.val n))) -
    ((T.forms hS).term n).q (x.val n)| ≤ _
  rw [T.shift_identity hS, abs_mul, abs_of_pos (err_pos n)]
  apply mul_le_mul_of_nonneg_right _ (err_pos n).le
  let f (g : G) := coeff π (T.w n) (x.val n) g ^ 2
  have hf (g : G) : f g ≤ c^2 := by
    simpa only [f, sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
      ((coeff_bound π (T.unit n) (x.val n) g).trans (hc n)) 2
  have hn (g : G) : 0 ≤ f g := sq_nonneg _
  have hm := mean_block hS (n+1)
  change |block S (n+1) f - f 1| ≤ _
  exact abs_le.mpr ⟨by linarith only [hf 1, hm.nonneg hn],
    by linarith only [hm.le_const hf, hn 1]⟩

end Violation
end
end Occupation10.Cov

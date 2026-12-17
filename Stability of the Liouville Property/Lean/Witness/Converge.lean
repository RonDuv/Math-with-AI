import Boundary.Compact

/-!
# Pointwise limits of moving observables

An energy estimate at each starting point may have a different time shift.
The holding letter lets us remove these shifts without changing the limits.
-/

open scoped Topology
open Filter
set_option autoImplicit false

namespace LiouvilleProblem.Posterior
open Bank Boundary

private theorem abs_lt_of_weighted_sq_lt {a b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (h : c * a ^ 2 < c * b ^ 2) : |a| < b := by
  simpa only [abs_of_pos hb] using sq_lt_sq.mp ((mul_lt_mul_iff_right₀ hc).mp h)

/-- A drop of bounded decreasing energy controls the entire tail from any index. -/
private theorem limit_of_energy {u v : ℕ → ℝ} {c : ℝ} {k : ℕ}
    (hv : Antitone v) (hn : ∀ n, 0 ≤ v n) (hc : 0 < c)
    (he : ∀ n m : ℕ, c * (u n - u (n+m))^2 ≤ v (n+k) - v (n+m+k)) :
    ∃ z : ℝ, Tendsto u atTop (𝓝 z) := by
  have hb : BddBelow (Set.range v) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact hn i
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff'.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := exists_lt_of_ciInf_lt
    (show iInf v < iInf v + c * ε^2 from lt_add_of_pos_right _ (by positivity))
  refine ⟨N, ?_⟩
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [dist_comm, Real.dist_eq]
  apply abs_lt_of_weighted_sq_lt hε hc
  apply (he N m).trans_lt
  linarith only [hN, hv (Nat.le_add_right N k), ciInf_le hb (N+m+k)]

variable {A G : Type} [Fintype A] [Group G] (P : Law A) (s : A → G)

private theorem time_difference {i : A} (hi : s i = 1) (hpos : 0 < P.val i)
    (f : ℕ → G → ℝ) (hf : ∀ n x, |f n x| ≤ 1) (x : G) :
    Tendsto (fun n => walk P s n (f n) x - walk P s (n+1) (f n) x) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (P.val i * ε^2))
  rw [div_lt_iff₀ (by positivity)] at hN
  refine eventually_atTop.mpr ⟨N, ?_⟩
  intro n hn
  rw [Real.dist_eq, sub_zero]
  apply abs_lt_of_weighted_sq_lt hε (show 0 < (n+1 : ℝ) * P.val i by positivity)
  have hw := walk_smoothing P s hi (hf n) n x
  refine ((le_add_of_nonneg_right (sq_nonneg _)).trans hw).trans_lt ?_
  rw [mul_assoc]
  have hle : (N : ℝ) ≤ n := by exact_mod_cast hn
  exact hN.trans_le (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

private theorem remove_shift {i : A} (hi : s i = 1) (hpos : 0 < P.val i)
    (f : ℕ → G → ℝ) (hf : ∀ n x, |f n x| ≤ 1) (x : G) (k : ℕ) {z : ℝ}
    (h : Tendsto (fun n => walk P s n (f (n+k)) x) atTop (𝓝 z)) :
    Tendsto (fun n => walk P s n (f n) x) atTop (𝓝 z) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    apply ih
    apply (tendsto_add_atTop_iff_nat 1).mp
    have hd := time_difference P s hi hpos (fun n => f (n+k.succ)) (fun n => hf _) x
    have hs (n : ℕ) : n + 1 + k = n + k.succ := by omega
    simpa only [sub_sub_cancel, sub_zero, hs] using h.sub hd

/-- The unshifted walk averages converge at every point to one bounded
harmonic function, even when the energy comparison depends on the point. -/
theorem converges {i : A} (hi : s i = 1) (hpos : 0 < P.val i)
    (f : ℕ → G → ℝ) (hf : ∀ n x, |f n x| ≤ 1)
    (v : ℕ → ℝ) (hv : Antitone v) (hn : ∀ n, 0 ≤ v n)
    (he : ∀ x : G, ∃ k : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ n m : ℕ,
      c * (walk P s n (f (n+k)) x - walk P s (n+m) (f (n+m+k)) x)^2 ≤
        v (n+k) - v (n+m+k)) :
    ∃ F : G → ℝ, (∀ x, Tendsto (fun n => walk P s n (f n) x) atTop (𝓝 (F x))) ∧
      (∀ x, |F x| ≤ 1) ∧ Harmonic P s F := by
  have hlim (x : G) : ∃ z : ℝ, Tendsto (fun n => walk P s n (f n) x) atTop (𝓝 z) := by
    obtain ⟨k, c, hc, hx⟩ := he x
    obtain ⟨z, hz⟩ := limit_of_energy (u := fun n => walk P s n (f (n+k)) x)
      (k := k) hv hn hc hx
    exact ⟨z, remove_shift P s hi hpos f hf x k hz⟩
  choose F hF using hlim
  refine ⟨F, hF, ?_, ?_⟩
  · intro x
    exact le_of_tendsto (hF x).abs
      (Eventually.of_forall fun n => walk_bound P s (hf n) n x)
  · have h : Tendsto (fun n => walk P s n (f n)) atTop (𝓝 F) := tendsto_pi_nhds.mpr hF
    exact harmonic_limit P s hpos hi (n := id) (fun _ => le_rfl) hf h.mapClusterPt

end LiouvilleProblem.Posterior

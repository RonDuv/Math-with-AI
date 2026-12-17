import OrderT.Periodic

/-! Pointwise completeness for tuples, with uniform estimates. -/
set_option autoImplicit false
noncomputable section
namespace OrderT
open Filter Topology

theorem Slope.closed {L x y : ℝ} {v w : ℕ → ℝ}
    (hv : Tendsto v atTop (𝓝 x)) (hw : Tendsto w atTop (𝓝 y))
    (hs : ∀ᶠ n in atTop, Slope L (v n) (w n)) : Slope L x y :=
  ⟨le_of_tendsto_of_tendsto hw (hv.const_mul L) (hs.mono fun _ h => h.1),
   le_of_tendsto_of_tendsto hv (hw.const_mul L) (hs.mono fun _ h => h.2)⟩

theorem fixed (Φ : Input → Input)
    (contract : ∀ X Y ε, 0 ≤ ε → Near X Y ε → Near (Φ X) (Φ Y) (ε/2)) :
    ∃ X : Input, Φ X = X := by
  let start : Input := ⟨fun _ => 1,fun _ => ⟨Bi.ident.weaken (by norm_num),rfl⟩⟩
  let u := fun n : ℕ => Φ^[n] start
  have step (n : ℕ) : u (n+1) = Φ (u n) := Function.iterate_succ_apply' Φ n start
  let r : ℝ := 1/2
  have rr : 0 < r := by norm_num [r]
  have lim : Tendsto (fun n : ℕ => r^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one rr.le (by norm_num [r])
  have control (m n : ℕ) (h : m ≤ n) : Near (u n) (u m) (r^m) := by
    induction m generalizing n with
    | zero => rw [pow_zero]; exact Near.one _ _
    | succ m ih =>
      cases n with
      | zero => omega
      | succ n =>
        rw [step, step, pow_succ]
        rw [show r^m * r = r^m / 2 by unfold r; ring]
        exact contract _ _ _ (pow_nonneg rr.le m) (ih n (by omega))
  have cv (i : Fin 4) (t : ℝ) : ∃ y, Tendsto (fun n => (u n).val i t) atTop (𝓝 y) := by
    apply cauchySeq_tendsto_of_complete
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨m, hm⟩ := (lim.eventually (gt_mem_nhds hε)).exists
    refine ⟨m, fun n hn => ?_⟩
    rw [Real.dist_eq]
    exact (control m n hn i t).trans_lt hm
  choose f hf using cv
  have bi (i : Fin 4) : Bi 32 (f i) := by
    refine ⟨by norm_num,?_⟩
    intro x y h
    exact Slope.closed tendsto_const_nhds ((hf i y).sub (hf i x))
      (.of_forall fun n => ((u n).property i).1.slope h)
  have per (i : Fin 4) (t : ℝ) : f i (t+1) = f i t + 1 :=
    tendsto_nhds_unique_of_eventuallyEq (hf i _) ((hf i t).add_const 1)
      (.of_forall fun n => ((u n).val i).add_one t)
  have zero (i : Fin 4) : f i 0 = 0 :=
    tendsto_nhds_unique_of_eventuallyEq (hf i _) tendsto_const_nhds
      (.of_forall fun n => ((u n).property i).2)
  let X : Input := ⟨fun i => Lift.ofBi (f i) (bi i) (per i), fun i => ⟨bi i,zero i⟩⟩
  have hn (m : ℕ) : Near X (u m) (r^m) := by
    intro i t
    apply le_of_tendsto ((hf i t).sub
      (tendsto_const_nhds (x := (u m).val i t))).abs
    exact (eventually_ge_atTop m).mono fun n h => control m n h i t
  refine ⟨X, Subtype.ext ?_⟩
  funext i
  apply Lift.ext
  intro t
  have close (m : ℕ) : |(Φ X).val i t - (u (m+1)).val i t| ≤ r^m/2 := by
    rw [step]
    exact contract _ _ _ (pow_nonneg rr.le _) (hn m) i t
  have hh : |(Φ X).val i t - X.val i t| ≤ 0/2 := by
    exact le_of_tendsto_of_tendsto' (tendsto_const_nhds.sub
      ((hf i t).comp (tendsto_add_atTop_nat 1))).abs (lim.div_const 2) close
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (by simpa using hh) (abs_nonneg _)))

end OrderT

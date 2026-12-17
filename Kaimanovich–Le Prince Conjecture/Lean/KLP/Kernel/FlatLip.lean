import KLP.Kernel.Size
import KLP.Haar.PeriodLemmas

/-! Lipschitz estimates on compact sets of representatives. The constants are
taken in the same fixed entry norm before and after periodization. -/

open KLP.Haar Set Topology Filter
open scoped KLP.Haar.Borel Pointwise

set_option autoImplicit false
noncomputable section

namespace KLP.Kernel

variable {E : Type*} [NormedAddCommGroup E]

structure FlatLip (f : G 7 → E) : Prop where
  cont : Continuous f
  lip : ∀ {K : Set (G 7)}, IsCompact K →
    ∃ D : ℝ, 0 ≤ D ∧ ∀ x ∈ K, ∀ y ∈ K, ‖f x - f y‖ ≤ D * ‖flat x - flat y‖

theorem flatLip_of_bound {f : G 7 → E} {A : ℝ} (ha : 0 ≤ A)
    (h : ∀ x y, ‖f x - f y‖ ≤ A * ‖flat x - flat y‖) : FlatLip f := by
  refine ⟨continuous_iff_continuousAt.mpr (fun x => ?_),
    fun _ => ⟨_, ha, fun x _ y _ => h x y⟩⟩
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun _ => norm_nonneg _) (fun y => h y x) ?_)
  simpa only [sub_self, norm_zero, mul_zero] using
    (((continuous_flat.tendsto x).sub_const (flat x)).norm.const_mul A)

theorem compact_bound {X : Type*} [TopologicalSpace X] {f : X → E} {K : Set X}
    (hK : IsCompact K) (hf : Continuous f) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ x ∈ K, ‖f x‖ ≤ B := by
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  exact ⟨max 1 B, le_max_left _ _, fun x hx => (hB x hx).trans (le_max_right _ _)⟩

theorem compact_sizes {K : Set (G 7)} (hK : IsCompact K) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ x ∈ K, size x ≤ B ∧ size x⁻¹ ≤ B := by
  obtain ⟨B,hB,h⟩ := compact_bound (hK.union hK.inv) continuous_flat
  exact ⟨B,hB,fun x hx => ⟨h x (Or.inl hx),
    h x⁻¹ (Or.inr (show x⁻¹ ∈ K⁻¹ by simpa using hx))⟩⟩

theorem mul_diff_norm {F : Type*} [NormedRing F] (a b c d : F) :
    ‖a*b - c*d‖ ≤ ‖a-c‖ * ‖b‖ + ‖c‖ * ‖b-d‖ := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (c*b) _).trans ?_
  rw [← sub_mul, ← mul_sub]
  exact add_le_add (norm_mul_le _ _) (norm_mul_le _ _)

theorem flatLip_const (c : E) : FlatLip (fun _ => c) :=
  flatLip_of_bound (A := 0) le_rfl fun _ _ => by simp

theorem flatLip_size : FlatLip size :=
  flatLip_of_bound zero_le_one fun x y => by
    rw [Real.norm_eq_abs, one_mul]
    exact abs_norm_sub_norm_le _ _

namespace FlatLip

variable {f g : G 7 → E}

theorem add (hf : FlatLip f) (hg : FlatLip g) : FlatLip (fun x => f x + g x) := by
  refine ⟨hf.cont.add hg.cont, fun hK => ?_⟩
  obtain ⟨A,ha,h1⟩ := hf.lip hK
  obtain ⟨B,hb,h2⟩ := hg.lip hK
  refine ⟨_, add_nonneg ha hb, fun x hx y hy => ?_⟩
  rw [add_sub_add_comm, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h1 _ hx _ hy) (h2 _ hx _ hy))

theorem sub (hf : FlatLip f) (hg : FlatLip g) : FlatLip (fun x => f x - g x) := by
  refine ⟨hf.cont.sub hg.cont, fun hK => ?_⟩
  obtain ⟨A,ha,h1⟩ := hf.lip hK
  obtain ⟨B,hb,h2⟩ := hg.lip hK
  refine ⟨_, add_nonneg ha hb, fun x hx y hy => ?_⟩
  rw [sub_sub_sub_comm, add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (h1 _ hx _ hy) (h2 _ hx _ hy))

theorem mul {F : Type*} [NormedRing F] {f g : G 7 → F}
    (hf : FlatLip f) (hg : FlatLip g) : FlatLip (fun x => f x * g x) := by
  refine ⟨hf.cont.mul hg.cont, fun hK => ?_⟩
  obtain ⟨A,ha,h1⟩ := hf.lip hK
  obtain ⟨B,hb,h2⟩ := hg.lip hK
  obtain ⟨U,hu,h3⟩ := compact_bound hK hf.cont
  obtain ⟨V,hv,h4⟩ := compact_bound hK hg.cont
  refine ⟨A*V + U*B, by positivity, fun x hx y hy => ?_⟩
  refine (mul_diff_norm _ _ _ _).trans ?_
  rw [add_mul, mul_right_comm A, mul_assoc U]
  exact add_le_add (mul_le_mul (h1 _ hx _ hy) (h4 _ hx) (norm_nonneg _) (by positivity))
    (mul_le_mul (h3 _ hy) (h2 _ hx _ hy) (norm_nonneg _) (by positivity))

theorem posPart {f : G 7 → ℝ} (hf : FlatLip f) : FlatLip (fun x => max 0 (f x)) := by
  refine ⟨continuous_const.max hf.cont, fun hK => ?_⟩
  obtain ⟨A,ha,h⟩ := hf.lip hK
  refine ⟨_,ha, fun x hx y hy => ?_⟩
  rw [Real.norm_eq_abs, max_comm 0, max_comm 0]
  exact (abs_max_sub_max_le_abs _ _ _).trans (h _ hx _ hy)

theorem inv_ge_one {f : G 7 → ℝ} (hf : FlatLip f) (h1 : ∀ x, 1 ≤ f x) :
    FlatLip (fun x => (f x)⁻¹) := by
  have hp (x) := zero_lt_one.trans_le (h1 x)
  refine ⟨hf.cont.inv₀ (fun _ => (hp _).ne'), fun hK => ?_⟩
  obtain ⟨A,ha,h⟩ := hf.lip hK
  refine ⟨_,ha, fun x hx y hy => ?_⟩
  rw [Real.norm_eq_abs, inv_sub_inv (hp x).ne' (hp y).ne', abs_div, abs_mul,
    abs_of_pos (hp x), abs_of_pos (hp y), abs_sub_comm]
  exact (div_le_self (abs_nonneg _) (one_le_mul_of_one_le_of_one_le (h1 _) (h1 _))).trans
    (h _ hx _ hy)

theorem lift_period (Γ : Subgroup (G 7)) [DiscreteTopology Γ]
    (hf : FlatLip f) (hc : HasCompactSupport f) :
    FlatLip (fun x => period Γ f (invProj Γ x)) := by
  refine ⟨(continuous_period Γ hf.cont hc).comp (continuous_invProj Γ), ?_⟩
  intro K hK
  obtain ⟨s,hs⟩ := finite_period Γ hK hc
  let V := (fun γ : Γ => γ.val) '' (s : Set Γ)
  have hv : IsCompact V := s.finite_toSet.isCompact.image continuous_subtype_val
  obtain ⟨D,hD,hd⟩ := hf.lip (hv.mul hK)
  obtain ⟨B,hB,hb⟩ := compact_bound hv continuous_flat
  have hem (γ : Γ) (hγ : γ ∈ s) : γ.val ∈ V := ⟨γ,hγ,rfl⟩
  refine ⟨s.card * (D * (7 * B)), by positivity, fun x hx y hy => ?_⟩
  rw [period_eq_sum Γ (hs x hx), period_eq_sum Γ (hs y hy), ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  rw [mul_assoc (s.card : ℝ), ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun γ hγ => ?_
  have hγv := hem γ hγ
  refine (hd (γ • x) ⟨γ.val,hγv,x,hx,rfl⟩ (γ • y) ⟨γ.val,hγv,y,hy,rfl⟩).trans ?_
  rw [mul_assoc D]
  exact mul_le_mul_of_nonneg_left ((mul_left_diff γ.val x y).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hb γ.val hγv)
      (by norm_num)) (norm_nonneg _))) hD

end FlatLip
end KLP.Kernel

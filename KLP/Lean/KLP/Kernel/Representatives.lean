import KLP.Kernel.FlatLip

/-! Uniform finite formulas for the two periodizations at a neighboring
pair of quotient points. -/

open KLP.Haar Set
open scoped KLP.Haar.Borel Pointwise

set_option autoImplicit false
noncomputable section

namespace KLP.Kernel

variable {Γ : Subgroup (G 7)}

structure Reps (Γ : Subgroup (G 7)) (L : Set (G 7)) where
  K : Set (G 7)
  compact : IsCompact K
  B : ℝ
  one_le : 1 ≤ B
  s : Finset Γ
  witnesses : ∀ z : Z Γ, ∀ h : G 7, inc h ≤ 1 →
    ∃ x : G 7, invProj Γ x = z ∧
      (∀ γ ∈ s, γ • x ∈ K ∧ (γ • x) * h ∈ K ∧
        ‖flat ((γ • x) * h) - flat (γ • x)‖ ≤ B * inc h) ∧
      (∀ γ : Γ, γ ∉ s → γ • x ∉ L ∧ (γ • x) * h ∉ L)

variable {L : Set (G 7)} {E : Type*} [NormedAddCommGroup E]

namespace Reps

theorem exists_reps (Γ : Subgroup (G 7)) [DiscreteTopology Γ] [CompactSpace (Z Γ)]
    (hL : IsCompact L) : Nonempty (Reps Γ L) := by
  classical
  let U := (domain Γ).hull * {h : G 7 | inc h ≤ 1}
  have hu : IsCompact U := (domain Γ).compact.mul (compact_inc 1)
  have hf := finite_translates Γ hu hL
  let s := hf.toFinset
  let V := (fun γ : Γ => γ.val) '' (s : Set Γ)
  have hv : IsCompact V := s.finite_toSet.isCompact.image continuous_subtype_val
  obtain ⟨D,hd,hb⟩ := compact_bound (hv.mul hu) continuous_flat
  refine ⟨⟨_, hv.mul hu, 7 * D, by linarith, s, fun z h hh => ?_⟩⟩
  obtain ⟨y,rfl⟩ := invProj_surjective Γ z
  obtain ⟨g,hg,_⟩ := (domain Γ).reps y
  let x := g • y
  have hx : x ∈ (domain Γ).hull := (domain Γ).sub hg
  have hx' : x ∈ U := ⟨x,hx,1,show inc 1 ≤ 1 by simp,mul_one _⟩
  have hxh : x*h ∈ U := ⟨x,hx,h,hh,rfl⟩
  have hm (γ : Γ) : (γ • x) * h = γ • (x*h) := mul_assoc γ.val x h
  refine ⟨x,invProj_smul _ _,fun γ hγ => ?_, fun γ hγ => ?_⟩
  · have hγv : γ.val ∈ V := ⟨γ,hγ,rfl⟩
    have he : γ • x ∈ V * U := ⟨γ.val,hγv,x,hx',rfl⟩
    refine ⟨he,⟨γ.val,hγv,x*h,hxh,(hm γ).symm⟩, (right_move _ _).trans ?_⟩
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hb _ he)
      (by norm_num)) (inc_nonneg _)
  rw [hm γ]
  exact ⟨fun h1 => hγ (hf.mem_toFinset.mpr ⟨_,hx',h1⟩),
    fun h1 => hγ (hf.mem_toFinset.mpr ⟨_,hxh,h1⟩)⟩

variable (r : Reps Γ L)

theorem pos : 0 < r.B := zero_lt_one.trans_le r.one_le

theorem pair (z : Z Γ) {h : G 7} (hh : inc h ≤ 1) :
    ∃ x : Γ → G 7, (∀ γ ∈ r.s, x γ ∈ r.K ∧ x γ * h ∈ r.K ∧
        ‖flat (x γ * h) - flat (x γ)‖ ≤ r.B * inc h) ∧
      (∀ f : G 7 → E, Function.support f ⊆ L → period Γ f z = ∑ γ ∈ r.s, f (x γ)) ∧
      (∀ f : G 7 → E, Function.support f ⊆ L →
        period Γ f (zAct z h) = ∑ γ ∈ r.s, f (x γ * h)) := by
  obtain ⟨x,rfl,hx,hn⟩ := r.witnesses z h hh
  refine ⟨fun γ => γ • x,hx, fun f hf => period_eq_sum Γ ?_, fun f hf => ?_⟩
  · exact fun γ hγ => Classical.byContradiction fun he => (hn γ hγ).1 (hf he)
  rw [← invProj_mul]
  have he (γ : Γ) : γ • x * h = γ • (x * h) := mul_assoc γ.val x h
  simp only [he]
  refine period_eq_sum Γ fun γ hγ => ?_
  rw [← he]
  exact Classical.byContradiction fun hh => (hn γ hγ).2 (hf hh)

theorem single (z : Z Γ) :
    ∃ x : Γ → G 7, (∀ γ ∈ r.s, x γ ∈ r.K) ∧
      (∀ f : G 7 → E, Function.support f ⊆ L → period Γ f z = ∑ γ ∈ r.s, f (x γ)) := by
  obtain ⟨x,hx,hf,_⟩ := r.pair (E := E) z (show inc 1 ≤ 1 by simp)
  exact ⟨x, fun γ hγ => (hx _ hγ).1,hf⟩

theorem norm_period {f : G 7 → E} (hf : Function.support f ⊆ L) {D : ℝ}
    (h : ∀ x ∈ r.K, ‖f x‖ ≤ D) (z : Z Γ) :
    ‖period Γ f z‖ ≤ r.s.card * D := by
  obtain ⟨x,hx,hf'⟩ := r.single (E := E) z
  rw [hf' f hf, ← nsmul_eq_mul, ← Finset.sum_const]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun γ hγ => h _ (hx _ hγ))

theorem diff_period {f g : G 7 → E} (hf : Function.support f ⊆ L)
    (hg : Function.support g ⊆ L) {D : ℝ} (z : Z Γ) {h : G 7} (hh : inc h ≤ 1)
    (hd : ∀ x ∈ r.K, x * h ∈ r.K → ‖flat (x*h) - flat x‖ ≤ r.B * inc h →
      ‖g (x*h) - f x‖ ≤ D) :
    ‖period Γ g (zAct z h) - period Γ f z‖ ≤ r.s.card * D := by
  obtain ⟨x,hx,hf',hg'⟩ := r.pair (E := E) z hh
  rw [hg' g hg, hf' f hf, ← Finset.sum_sub_distrib, ← nsmul_eq_mul, ← Finset.sum_const]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun γ hγ => ?_)
  exact hd _ (hx γ hγ).1 (hx γ hγ).2.1 (hx γ hγ).2.2

end Reps

end KLP.Kernel

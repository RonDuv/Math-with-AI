import Tensor.Discount

/-! Comparison of finite and infinite record processes. -/
open LiouvilleProblem.RankTest Module
set_option autoImplicit false
noncomputable section
namespace LiouvilleProblem.Tensor

variable {X Y V W : Type} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]

theorem map_space (g : X → Aut V) (h : Y → Aut W) (v : V)
    (e : X → Y) (f : V →ₗ[F] W) (hg : ∀ x u, f (g x u) = h (e x) (f u))
    (u : List (Option X)) :
    (space g v u).map f = space h (f v) (u.map (Option.map e)) := by
  induction u with
  | nil => simp [space]
  | cons x u ih =>
    cases x with
    | none =>
      simp only [List.map_cons, Option.map_none, space, Submodule.map_sup,
        Submodule.map_span, Set.image_singleton, ih]
    | some x =>
      simp only [List.map_cons, Option.map_some, space, ← ih, ← Submodule.map_comp]
      have he : f.comp (g x).toLinearMap = (h (e x)).toLinearMap.comp f := by
        ext z
        exact hg x z
      rw [he]

theorem map_size (g : X → Aut V) (h : Y → Aut W) (v : V)
    (e : X → Y) (f : V →ₗ[F] W) (hf : Function.Injective f)
    (hg : ∀ x u, f (g x u) = h (e x) (f u)) (u : List (Option X)) :
    size g v u = size h (f v) (u.map (Option.map e)) := by
  unfold size
  rw [← map_space g h v e f hg u]
  exact (Submodule.equivMapOfInjective f hf _).finrank_eq

theorem map_survives (g : X → Aut V) (h : Y → Aut W) (v : V)
    (e : X → Y) (f : V →ₗ[F] W) (hf : Function.Injective f)
    (hg : ∀ x u, f (g x u) = h (e x) (f u)) (u : List (Option X)) :
    survives g v u = survives h (f v) (u.map (Option.map e)) := by
  unfold survives
  rw [← map_space g h v e f hg u]
  have hv : f v ∈ (space g v u).map f ↔ v ∈ space g v u := by
    constructor
    · rintro ⟨z,hz,he⟩
      exact (hf he) ▸ hz
    · exact fun hv => ⟨v,hv,rfl⟩
  rw [hv]

namespace Rates
variable (r : Rates X) (q : Rates Y) (g : X → Aut V) (v : V) {s t : ℝ}

theorem pivot_mono (hv : v ≠ 0) (hs : 0 < s) (hst : s ≤ t) : r.pivot g v s ≤ r.pivot g v t := by
  refine r.pivot_le_of_embedding r g v g v hv (hs.trans_le hst) hs id Function.injective_id
    (fun _ => le_rfl) (add_le_add_left hst _) ?_
  intro u
  simp

theorem rank_anti (hs : 0 < s) (hst : s ≤ t) : r.rank g v t ≤ r.rank g v s := by
  refine r.rank_le_of_embedding r g v g v (hs.trans_le hst) hs id Function.injective_id
    (fun _ => le_rfl) (add_le_add_left hst _) ?_
  intro u
  simp

theorem pivot_increment (hs : 0 < s) (hst : s ≤ t) :
    r.pivot g v t ≤ r.pivot g v s + (t-s)/s := by
  rw [← r.renewal g v (hs.trans_le hst), ← r.renewal g v hs]
  have h₁ := mul_le_mul_of_nonneg_left (r.rank_anti g v hs hst) (hs.trans_le hst).le
  have h₂ := mul_le_mul_of_nonneg_left (r.rank_le g v hs) (sub_nonneg.mpr hst)
  rw [← mul_div_assoc, mul_one] at h₂
  linarith

/-- If the lower process embeds and the extra rate is at most d, then the
probability with a stop of rate s changes by at most d/s. -/
theorem perturb (h : Y → Aut W) (hv : v ≠ 0)
    (e : X → Y) (he : Function.Injective e) (hw : ∀ x, r.wt x ≤ q.wt (e x))
    (f : V →ₗ[F] W) (hf : Function.Injective f)
    (hg : ∀ x u, f (g x u) = h (e x) (f u))
    (hs : 0 < s) {d : ℝ} (hd : 0 ≤ d) (hadd : q.total ≤ r.total + d) :
    |q.pivot h (f v) s - r.pivot g v s| ≤ d/s := by
  have hst : s ≤ s+d := le_add_of_nonneg_right hd
  have ht := hs.trans_le hst
  have hfv : f v ≠ 0 := fun h => hv (hf (h.trans (map_zero f).symm))
  have hden : s + q.total ≤ (s+d)+r.total := by linarith
  have h₁ := r.pivot_le_of_embedding q g v h (f v) hfv ht hs e he hw hden
    (map_survives g h v e f hf hg)
  have h₂ := r.rank_le_of_embedding q g v h (f v) ht hs e he hw hden
    (map_size g h v e f hf hg)
  have h₃ := r.pivot_mono g v hv hs hst
  have h₄ := r.pivot_increment g v hs hst
  rw [add_sub_cancel_left] at h₄
  have h₅ := mul_le_mul_of_nonneg_left h₂ hs.le
  have h₆ := mul_le_mul_of_nonneg_left (r.rank_le g v hs) hd
  rw [← mul_div_assoc, mul_one] at h₆
  have h₇ := r.rank_anti g v hs hst
  have h₈ := mul_le_mul_of_nonneg_left h₇ hd
  rw [q.renewal h (f v) hs] at h₅
  rw [← r.renewal g v ht] at h₃
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end Rates
end LiouvilleProblem.Tensor

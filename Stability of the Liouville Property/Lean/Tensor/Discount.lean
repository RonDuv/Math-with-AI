import Tensor.Renewal

/-! Partial sums of nonnegative increments. Discounting each prefix gives a
comparison principle valid even when new letters have arbitrary linear actions. -/
open scoped BigOperators
open LiouvilleProblem.RankTest Module
set_option autoImplicit false
noncomputable section
namespace LiouvilleProblem.Tensor

variable {X Y V W : Type} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]

def reverseEquiv (X : Type) : List X ≃ List X :=
  ⟨List.reverse, List.reverse, List.reverse_reverse, List.reverse_reverse⟩

theorem hs_snoc {f : List X → ℝ} {a : ℝ}
    (h : HasSum (fun z : X × List X => f (z.2 ++ [z.1])) a) :
    HasSum f (a + f []) := by
  apply (reverseEquiv X).hasSum_iff.mp
  apply hs_cons
  apply ((Equiv.refl X).prodCongr (reverseEquiv X)).hasSum_iff.mp
  apply h.congr_fun
  intro z
  simp [reverseEquiv]

namespace Rates

variable (r : Rates X) (q : Rates Y) {s t : ℝ}

def reach (s : ℝ) (u : List X) : ℝ := (u.map fun x => r.wt x/(s+r.total)).prod

theorem reach_cons (s : ℝ) (x : X) (u : List X) :
    r.reach s (x::u) = r.wt x / (s + r.total) * r.reach s u := by
  simp [reach]

theorem reach_nn (hs : 0 < s) (u : List X) : 0 ≤ r.reach s u := by
  induction u with
  | nil => simp [reach]
  | cons x u ih =>
    rw [reach_cons]
    exact mul_nonneg (div_nonneg (r.nn x) (r.total_pos hs).le) ih

theorem reach_le (hs : 0 < s) (ht : 0 < t) (e : X → Y)
    (hw : ∀ x, r.wt x ≤ q.wt (e x)) (hd : t + q.total ≤ s + r.total) (u : List X) :
    r.reach s u ≤ q.reach t (u.map e) := by
  induction u with
  | nil => simp [reach]
  | cons x u ih =>
    rw [reach_cons, List.map_cons, reach_cons]
    exact mul_le_mul (div_le_div₀ (q.nn _) (hw x) (q.total_pos ht) hd) ih
      (r.reach_nn hs _) (div_nonneg (q.nn _) (q.total_pos ht).le)

theorem stop_snoc (s : ℝ) (x : X) (u : List X) :
    r.stop s (u ++ [x]) = r.wt x / (s+r.total) * r.stop s u := by
  simp only [stop, List.map_append, List.prod_append, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil]
  ring

theorem hs_increments (hs : 0 < s) {f : List X → ℝ} {a : ℝ}
    (hf : ∀ u, 0 ≤ f u) (hz : f [] = 0) (ha : HasSum (fun u => r.stop s u * f u) a) :
    HasSum (fun u => r.reach s u * (f u - f u.dropLast)) a := by
  have hstop := r.total_pos hs
  have hx : HasSum (fun x => r.wt x / (s+r.total)) (r.total / (s+r.total)) :=
    r.hs.div_const _
  have hprev : HasSum (fun u => r.stop s u * f u.dropLast) ((r.total/(s+r.total))*a) := by
    have hpair := hs_mul (fun x => div_nonneg (r.nn x) hstop.le)
      (fun u => mul_nonneg (r.stop_nn hs u) (hf u)) hx ha
    have hp : HasSum (fun z : X × List X =>
        r.stop s (z.2 ++ [z.1]) * f (z.2 ++ [z.1]).dropLast) ((r.total/(s+r.total))*a) := by
      apply hpair.congr_fun
      intro z
      rw [stop_snoc, List.dropLast_concat, mul_assoc]
    simpa [hz] using hs_snoc (f := fun u => r.stop s u * f u.dropLast) hp
  have h := (ha.sub hprev).mul_left ((s+r.total)/s)
  rw [show (s+r.total)/s * (a - r.total/(s+r.total)*a) = a by field_simp; ring] at h
  apply h.congr_fun
  intro u
  rw [← mul_sub]
  unfold stop reach
  field_simp

theorem increments_le (hs : 0 < s) (ht : 0 < t) (e : X → Y) (he : Function.Injective e)
    (hw : ∀ x, r.wt x ≤ q.wt (e x)) (hd : t + q.total ≤ s + r.total)
    {f : List X → ℝ} {h : List Y → ℝ} {a b : ℝ}
    (hn : ∀ u, 0 ≤ h u) (hz : h [] = 0) (hm : ∀ u w, h u ≤ h (u ++ w))
    (heq : ∀ u, f u = h (u.map e))
    (ha : HasSum (fun u => r.stop s u * f u) a)
    (hb : HasSum (fun u => q.stop t u * h u) b) : a ≤ b := by
  have hinc (u : List Y) : 0 ≤ h u - h u.dropLast := by
    by_cases hu : u = []
    · simp [hu]
    · apply sub_nonneg.mpr
      simpa only [List.dropLast_concat_getLast hu] using hm u.dropLast [u.getLast hu]
  have hfa (u : List X) : 0 ≤ f u := by rw [heq]; exact hn _
  have hfz : f [] = 0 := by rw [heq]; exact hz
  refine hasSum_le_inj (List.map e) (List.map_injective_iff.mpr he)
    (fun w _ => mul_nonneg (q.reach_nn ht w) (hinc w)) ?_
    (r.hs_increments hs hfa hfz ha) (q.hs_increments ht hn hz hb)
  intro u
  rw [heq, heq, List.map_dropLast]
  exact mul_le_mul_of_nonneg_right (r.reach_le q hs ht e hw hd u) (hinc _)

theorem hs_loss (g : X → Aut V) (v : V) (hs : 0 < s) :
    HasSum (fun u => r.write.stop s u * (1 - survives g v u)) (1 - r.pivot g v s) := by
  apply ((r.write.hs_stop hs).sub (r.hs_pivot g v hs)).congr_fun
  intro u
  ring

theorem pivot_le_of_embedding (g : X → Aut V) (v : V) (h : Y → Aut W) (w : W)
    (hw' : w ≠ 0) (hs : 0 < s) (ht : 0 < t) (e : X → Y) (he : Function.Injective e)
    (hw : ∀ x, r.wt x ≤ q.wt (e x)) (hd : t + q.total ≤ s + r.total)
    (ha : ∀ u, survives g v u = survives h w (u.map (Option.map e))) :
    q.pivot h w t ≤ r.pivot g v s := by
  have hi : Function.Injective (Option.map e) := by
    rintro (_ | x) (_ | y) <;> simp [he.eq_iff]
  have hw₁ : ∀ x, r.write.wt x ≤ q.write.wt (Option.map e x) := by
    rintro (_ | x)
    · exact le_rfl
    · exact hw x
  have hd₁ : t + q.write.total ≤ s + r.write.total := by
    change t + (q.total+1) ≤ s + (r.total+1)
    linarith
  have hzero : 1 - survives h w [] = 0 := by simp [survives, flag, space, hw']
  have hle := r.write.increments_le q.write hs ht _ hi hw₁ hd₁
    (fun u => sub_nonneg.mpr (survives_le_one h w u)) hzero
    (fun u z => sub_le_sub_left (survives_append_le h w u z) _)
    (fun u => congrArg (fun x => 1-x) (ha u)) (r.hs_loss g v hs) (q.hs_loss h w ht)
  linarith

theorem rank_le_of_embedding (g : X → Aut V) (v : V) (h : Y → Aut W) (w : W)
    (hs : 0 < s) (ht : 0 < t) (e : X → Y) (he : Function.Injective e)
    (hw : ∀ x, r.wt x ≤ q.wt (e x)) (hd : t + q.total ≤ s + r.total)
    (ha : ∀ u, size g v u = size h w (u.map (Option.map e))) :
    r.rank g v s ≤ q.rank h w t := by
  have hi : Function.Injective (Option.map e) := by
    rintro (_ | x) (_ | y) <;> simp [he.eq_iff]
  have hw₁ : ∀ x, r.write.wt x ≤ q.write.wt (Option.map e x) := by
    rintro (_ | x)
    · exact le_rfl
    · exact hw x
  have hd₁ : t + q.write.total ≤ s + r.write.total := by
    change t + (q.total+1) ≤ s + (r.total+1)
    linarith
  have hzero : (size h w [] : ℝ) = 0 := by unfold size; rw [space, finrank_bot, Nat.cast_zero]
  refine r.write.increments_le q.write hs ht _ hi hw₁ hd₁
    (fun u => Nat.cast_nonneg (size h w u)) hzero ?_
    (fun u => congrArg Nat.cast (ha u)) (r.hs_rank g v hs) (q.hs_rank h w ht)
  intro u z
  exact Nat.cast_le.mpr (Submodule.finrank_mono (space_prefix h w u z))

end Rates
end LiouvilleProblem.Tensor

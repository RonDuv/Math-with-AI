import KLP.Shell.Shift

/-! The multiplicity estimate for arbitrary displacement boxes, and its
input version with a small positive exponential moment. -/
open KLP.Haar KLP.Exterior MeasureTheory
open scoped QuotientGroup KLP.Haar.Borel
set_option autoImplicit false
noncomputable section
namespace KLP.Shell

variable {Γ : Subgroup (G 7)}

def tOut (g : G 7) (k : rotations 7) := -sigma g⁻¹ k
def dOut (g : G 7) (k : rotations 7) := delta (kappa g) - delta (tOut g k)
def dIn (g : G 7) (k : rotations 7) := delta (kappa g) - delta (sigma g k)

theorem tOut_act (g : G 7) (k : rotations 7) : tOut g (act g k) = sigma g k := by
  rw [tOut, sigma_inverse, neg_neg]

theorem dOut_act (g : G 7) (k : rotations 7) : dOut g (act g k) = dIn g k := by
  rw [dOut, dIn, tOut_act]

theorem dIn_proj (g : G 7) (k : rotations 7) :
    defect (View.input.proj (g*k.val)) = dIn g k := by
  rw [defect, View.proj_delta, kappa_mul_right]
  rfl

theorem dOut_proj (g : G 7) (k : rotations 7) :
    defect (View.output.proj (g⁻¹*k.val)) = dOut g k := by
  rw [defect, View.proj_delta, kappa_mul_right, gauge.delta_inv, View.proj, weight_inv]
  rfl

theorem dIn_nonneg (g : G 7) (k : rotations 7) : 0 ≤ dIn g k :=
  (defect_nonneg _).trans_eq (dIn_proj _ _)

theorem dOut_nonneg (g : G 7) (k : rotations 7) : 0 ≤ dOut g k :=
  (defect_nonneg _).trans_eq (dOut_proj _ _)

theorem tOut_le (g : G 7) (k : rotations 7) : tOut g k ≤ kappa g := by
  simpa only [tOut_act, ← act_mul, mul_inv_cancel, act_one] using
    (show tOut g (act g (act g⁻¹ k)) ≤ kappa g by rw [tOut_act]; exact sigma_le_kappa _ _)

theorem dIn_dist (g : G 7) (k : rotations 7) : ‖kappa g - sigma g k‖ ≤ dIn g k := by
  rw [dIn, ← delta_sub]
  exact norm_le_delta (sub_nonneg.mpr (sigma_le_kappa _ _))

theorem dOut_dist (g : G 7) (k : rotations 7) : ‖kappa g - tOut g k‖ ≤ dOut g k := by
  rw [dOut, ← delta_sub]
  exact norm_le_delta (sub_nonneg.mpr (tOut_le _ _))

structure Packing (Γ : Subgroup (G 7)) (C : ℝ) : Prop where
  one_le : 1 ≤ C
  bound : ∀ (w : View) (S : Finset (G 7)) (f : G 7 → G 7),
    (∀ i ∈ S, f i ∈ Γ) → Function.Injective f →
    ∀ (k : rotations 7) (b : Weight 7) (L : ℝ), 1 ≤ L →
    (∀ i ∈ S, w.admissible b L (f i * k.val)) →
    ∑ i ∈ S, w.penalty (f i * k.val) ≤ C * L ^ 6

theorem exists_packing (Γ : Subgroup (G 7)) [DiscreteTopology Γ]
    [CompactSpace (G 7 ⧸ Γ)] : ∃ C, Packing Γ C := by
  obtain ⟨U,hU⟩ := exists_separated Γ
  obtain ⟨B,hB⟩ := hU.compact.exists_bound_of_continuousOn continuous_kappa.continuousOn
  let A := Real.exp (-31 * B - 1)
  have hA : 0 < (haarG 7).real U * A := mul_pos hU.pos (Real.exp_pos _)
  refine ⟨max 1 (mass / ((haarG 7).real U * A)), le_max_left _ _, ?_⟩
  intro w S f hf hinj k b L hL had
  have h0 : 0 < L := by linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  rw [div_mul_eq_mul_div, le_div_iff₀ hA]
  have hp := hU.sum_le S f hf hinj.injOn k.val (fun i => A * w.penalty (f i * k.val))
    (w.test_integrable b h0) (w.test_nonneg _ _)
    (fun i hi y hy => w.test_lower hL (had i hi) (hB y hy))
  rw [← Finset.mul_sum, w.test_integral _ h0] at hp
  linarith

variable {C : ℝ}

theorem Packing.output (h : Packing Γ C) (S : Finset (G 7)) (hs : ∀ g ∈ S, g ∈ Γ)
    (k : rotations 7) (b : Weight 7) {L : ℝ} (hL : 1 ≤ L)
    (ha : ∀ g ∈ S, ‖tOut g k - b‖ ≤ L + dOut g k) :
    ∑ g ∈ S, Real.exp (-(7/8) * dOut g k) ≤ C * L ^ 6 := by
  have hx (g : G 7) : weight (View.output.proj (g⁻¹ * k.val)) = tOut g k :=
    weight_inv _
  have hp := h.bound View.output S Inv.inv (fun g hg => Γ.inv_mem (hs g hg))
    inv_injective k b L hL (by simpa only [View.admissible, dOut_proj, hx] using ha)
  simpa only [View.penalty, View.cost, neg_zero, zero_sub, neg_mul, dOut_proj] using hp

theorem Packing.input (h : Packing Γ C) (S : Finset (G 7)) (hs : ∀ g ∈ S, g ∈ Γ)
    (k : rotations 7) (b : Weight 7) {L : ℝ} (hL : 1 ≤ L)
    (ha : ∀ g ∈ S, ‖sigma g k - b‖ ≤ L + dIn g k) :
    ∑ g ∈ S, Real.exp (-delta (kappa g) + dIn g k / 8) ≤ C * L ^ 6 := by
  have hx (g : G 7) : weight (View.input.proj (g * k.val)) = sigma g k := rfl
  refine le_trans (Finset.sum_le_sum ?_) (h.bound View.input S id hs Function.injective_id
    k b L hL (by simpa only [View.admissible, id_eq, dIn_proj, hx] using ha))
  intro g _
  rw [id_eq, View.penalty, View.cost, hx, dIn_proj, dIn]
  exact le_of_eq (congrArg Real.exp (by ring))

end KLP.Shell

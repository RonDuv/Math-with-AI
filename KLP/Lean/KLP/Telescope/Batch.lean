import KLP.Moving.Class

/-! Orthogonal finite sums of projected prefixes. -/
open KLP.Haar KLP.Prefix KLP.Spectral KLP.Moving Filter
open scoped KLP.Haar.Borel
set_option autoImplicit false
noncomputable section
namespace KLP.Telescope

variable {Γ : Subgroup (G 7)} [DiscreteTopology Γ] [CompactSpace (Z Γ)]

def batch (R : ℝ) (J : Finset Cell) (F : Cell → ZL2 Γ) :=
  ∑ B ∈ J, project Γ R B (F B)

theorem batch_norm_sq (R : ℝ) (J : Finset Cell) (F : Cell → ZL2 Γ) :
    ‖batch R J F‖^2 = ∑ B ∈ J, ‖project Γ R B (F B)‖^2 :=
  ((quotient Γ).column axis_ne).shell_sum_sq J R Function.injective_id F

theorem batch_sub (R : ℝ) (J : Finset Cell) (F H : Cell → ZL2 Γ) :
    batch R J (fun B => F B - H B) = batch R J F - batch R J H := by
  simp only [batch,map_sub,Finset.sum_sub_distrib]

theorem batch_sum {ι : Type*} (R : ℝ) (J : Finset Cell) (S : Finset ι)
    (F : ι → Cell → ZL2 Γ) :
    batch R J (fun B => ∑ i ∈ S, F i B) = ∑ i ∈ S, batch R J (F i) := by
  simp only [batch,map_sum]
  rw [Finset.sum_comm]

theorem batch_congr {R : ℝ} {J : Finset Cell} {F H : Cell → ZL2 Γ}
    (h : ∀ B ∈ J, F B = H B) : batch R J F = batch R J H :=
  Finset.sum_congr rfl fun B hB => congrArg _ (h B hB)

theorem batch_le {R : ℝ} {J : Finset Cell} {F : Cell → ZL2 Γ} {D : ℝ} (hD : 0 ≤ D)
    (h : ∑ B ∈ J, ‖F B‖^2 ≤ D^2) : ‖batch R J F‖ ≤ D := by
  refine le_of_sq_le_sq ?_ hD
  rw [batch_norm_sq]
  exact (Finset.sum_le_sum fun B _ =>
    pow_le_pow_left₀ (norm_nonneg _) (((quotient Γ).column axis_ne).shell_norm_le R B (F B)) 2
    ).trans h

theorem batch_const_sum_le (R : ℝ) (J : Finset Cell) (f : ZL2 Γ) :
    ∑ B ∈ J, ‖project Γ R B f‖^2 ≤ ‖f‖^2 := by
  have h := ((quotient Γ).column axis_ne).shell_parseval R f
  exact (h.summable.sum_le_tsum J (fun _ _ => sq_nonneg _)).trans_eq h.tsum_eq

theorem batch_const_le (R : ℝ) (J : Finset Cell) (f : ZL2 Γ) :
    ‖batch R J (fun _ => f)‖ ≤ ‖f‖ :=
  le_of_sq_le_sq (by rw [batch_norm_sq]; exact batch_const_sum_le R J f) (norm_nonneg _)

theorem le_of_batch_const_le {R D : ℝ} {f : ZL2 Γ} (hD : 0 ≤ D)
    (h : ∀ J : Finset Cell, ‖batch R J (fun _ => f)‖ ≤ D) : ‖f‖ ≤ D := by
  refine le_of_sq_le_sq ?_ hD
  refine le_of_tendsto (((quotient Γ).column axis_ne).shell_parseval R f) ?_
  exact .of_forall fun J => (batch_norm_sq R J (fun _ => f)).symm.trans_le
    (pow_le_pow_left₀ (norm_nonneg _) (h J) 2)

end KLP.Telescope

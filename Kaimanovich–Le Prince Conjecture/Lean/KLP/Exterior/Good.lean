import KLP.Exterior.Gauge
import KLP.Haar.Spaces

/-! A fixed open set of frames works in singular coordinates for every matrix. -/
open KLP.Haar Matrix MeasureTheory Set
open scoped KLP.Haar.Borel ENNReal
noncomputable section
namespace KLP.Exterior

theorem frame_mul (i : Index) (k l : K) :
    frame i (k*l) = extMat i k.val *ᵥ frame i l := by
  rw [frame, Subgroup.coe_mul, extMat_mul, Matrix.col_mul_eq_mulVec_col]
  rfl

theorem frame_one (i : Index) : frame i 1 = Pi.single (front i) 1 := by
  rw [frame, Subgroup.coe_one, extMat_one, ← Matrix.mulVec_single_one, Matrix.one_mulVec]

def nearFront : Set K := {k | ∀ i : Index, 1/2 < |frame i k (front i)|}

theorem nearFront_open : IsOpen nearFront := by
  rw [nearFront, ofPred_forall]
  refine isOpen_iInter_of_finite fun i => ?_
  have hc : Continuous (fun k : K => frame i k (front i)) :=
    (continuous_apply _).comp (continuous_frame i)
  exact isOpen_lt continuous_const hc.abs

theorem one_nearFront : (1 : K) ∈ nearFront := by
  intro i
  rw [frame_one, Pi.single_eq_same, abs_one]
  norm_num

theorem nearFront_pos : 0 < rotationHaar 7 nearFront := by
  apply Measure.measure_pos_of_nonempty_interior
  rw [nearFront_open.interior_eq]
  exact ⟨1,one_nearFront⟩

theorem len_a_lower (i : Index) (t : Weight 7) (v : Vec i) :
    Real.exp (t i) * |v (front i)| ≤ len (extMat i (a t).val *ᵥ v) := by
  rw [extMat_a]
  have h := abs_le_len (Matrix.diagonal (fun I : Face i => Real.exp (cost i t I)) *ᵥ v) (front i)
  rw [Matrix.mulVec_diagonal, cost_front, abs_mul, abs_of_pos (Real.exp_pos _)] at h
  exact h

/-- All exterior powers have at least half of maximal expansion. -/
def good (g : G 7) : Set K :=
  {x | ∀ i : Index, kappa g i - sigma g x i ≤ Real.log 2}

theorem good_closed (g : G 7) : IsClosed (good g) := by
  rw [good,ofPred_forall]
  refine isClosed_iInter fun i => ?_
  exact isClosed_le (continuous_const.sub ((continuous_apply i).comp (continuous_sigma g)))
    continuous_const

theorem good_of_nearFront {g : G 7} {k l x : K}
    (h : g = k.val * (a (kappa g)).val * l.val) (hx : l*x ∈ nearFront) : x ∈ good g := by
  intro i
  have he : Real.exp (kappa g i) * (1 / 2) ≤ Real.exp (sigma g x i) := by
    rw [← len_frame_action]
    conv_rhs => rw [h]
    rw [extMat_mul,extMat_mul,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,
      len_orthogonal (extMat_orthogonal i k),← frame_mul]
    exact (mul_le_mul_of_nonneg_left (hx i).le (Real.exp_pos _).le).trans (len_a_lower _ _ _)
  rw [sub_le_iff_le_add, ← Real.exp_le_exp, Real.exp_add,Real.exp_log (by norm_num : (0:ℝ) < 2)]
  linarith

theorem good_lower (g : G 7) : rotationHaar 7 nearFront ≤ rotationHaar 7 (good g) := by
  obtain ⟨_,k,l,h⟩ := svd g
  rw [← measure_preimage_mul (rotationHaar 7) l nearFront]
  exact measure_mono fun _ hx => good_of_nearFront h hx

theorem good_uniform : ∃ c : ℝ, 0 < c ∧ ∀ g : G 7, c ≤ (rotationHaar 7 (good g)).toReal := by
  have hfinite (s : Set K) : rotationHaar 7 s ≠ ∞ :=
    ne_of_lt (lt_of_le_of_lt ((measure_mono (subset_univ s)).trans_eq (rotationHaar_univ 7))
      ENNReal.one_lt_top)
  exact ⟨_, ENNReal.toReal_pos nearFront_pos.ne' (hfinite nearFront),
    fun g => ENNReal.toReal_mono (hfinite _) (good_lower g)⟩

end KLP.Exterior

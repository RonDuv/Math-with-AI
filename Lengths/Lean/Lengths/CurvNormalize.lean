import Lengths.CurvStandard
import Lengths.CurvLower

set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
open scoped ContDiff
open Filter Topology
namespace Lengths.Curv
open scoped Cached

/-! Reducing all two-planes to one compact set of Euclidean frames. -/

def JetBound (j : Jet) (u v : V) : Prop :=
  -(2^2) * area j.1 u v ≤ numerator j u v ∧
    numerator j u v ≤ -((1/2)^2) * area j.1 u v

def frames : Set (V × V) :=
  {q | q.1 ⬝ᵥ q.1 = 1 ∧ q.2 ⬝ᵥ q.2 = 1 ∧ q.1 ⬝ᵥ q.2 = 0}

theorem area_shear {b : Form} (hs : ∀ x y, b x y = b y x) (u v : V) (t : ℝ) :
    area b u (v + t • u) = area b u v := by
  simp only [area, map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hs v u]
  ring

theorem second_shear (h : DDForm) (u v : V) (t : ℝ) :
    secondPart h u (v + t • u) = secondPart h u v := by
  simp only [secondPart, map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  ring

theorem first_shear {b : Form} (hs : ∀ x y, b x y = b y x)
    (c : Christ) (u v : V) (t : ℝ) :
    firstPart b c u (v + t • u) = firstPart b c u v := by
  simp only [firstPart, map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
    hs (c u v) (c u u)]
  ring

theorem JetBound.of_shear {j : Jet} (hs : ∀ x y, j.1 x y = j.1 y x)
    {u v : V} {t : ℝ} (h : JetBound j u (v + t • u)) : JetBound j u v := by
  simpa only [JetBound, numerator, area_shear hs, second_shear, first_shear hs] using h

theorem area_scale (b : Form) (u v : V) (s t : ℝ) :
    area b (s • u) (t • v) = (s ^ 2 * t ^ 2) * area b u v := by
  simp only [area, map_smul, smul_apply, smul_eq_mul]
  ring

theorem numerator_scale (j : Jet) (u v : V) (s t : ℝ) :
    numerator j (s • u) (t • v) = (s ^ 2 * t ^ 2) * numerator j u v := by
  simp only [numerator, secondPart, firstPart, map_smul, smul_apply, smul_eq_mul]
  ring

theorem JetBound.of_scale {j : Jet} {u v : V} {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (h : JetBound j (s • u) (t • v)) : JetBound j u v := by
  have hp : 0 < s ^ 2 * t ^ 2 := mul_pos (pow_pos hs _) (pow_pos ht _)
  unfold JetBound at h
  rw [area_scale, numerator_scale] at h
  constructor
  · apply (mul_le_mul_iff_right₀ hp).mp
    rw [mul_left_comm]
    exact h.1
  · apply (mul_le_mul_iff_right₀ hp).mp
    rw [mul_left_comm (s ^ 2 * t ^ 2) (-((1/2 : ℝ)^2))]
    exact h.2

private theorem unit_length {u : V} (hu : u ≠ 0) :
    ((Real.sqrt (u ⬝ᵥ u))⁻¹ • u) ⬝ᵥ ((Real.sqrt (u ⬝ᵥ u))⁻¹ • u) = 1 := by
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    ← sq, inv_pow, Real.sq_sqrt (Hyp.dot_nn u), inv_mul_cancel₀ (Hyp.dot_pos hu).ne']

private theorem normalized_frame {u w : V} (hu : u ≠ 0) (hw : w ≠ 0) (hz : u ⬝ᵥ w = 0) :
    ((Real.sqrt (u ⬝ᵥ u))⁻¹ • u, (Real.sqrt (w ⬝ᵥ w))⁻¹ • w) ∈ frames := by
  refine ⟨unit_length hu, unit_length hw, ?_⟩
  change ((Real.sqrt (u ⬝ᵥ u))⁻¹ • u) ⬝ᵥ ((Real.sqrt (w ⬝ᵥ w))⁻¹ • w) = 0
  rw [smul_dotProduct, dotProduct_smul, hz, smul_zero, smul_zero]

private theorem bound_orthogonal {j : Jet} (hb : ∀ q ∈ frames, JetBound j q.1 q.2)
    {u w : V} (hu : u ≠ 0) (hw : w ≠ 0) (hz : u ⬝ᵥ w = 0) : JetBound j u w := by
  have h₁ : 0 < (Real.sqrt (u ⬝ᵥ u))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (Hyp.dot_pos hu))
  have h₂ : 0 < (Real.sqrt (w ⬝ᵥ w))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (Hyp.dot_pos hw))
  exact JetBound.of_scale (j := j) (u := u) (v := w) h₁ h₂
    (hb (_, _) (normalized_frame hu hw hz))

private theorem gram_orthogonal {b : Form} (hs : ∀ x y, b x y = b y x)
    (u v : V) (ha : 0 < area b u v) :
    ∃ t : ℝ, u ≠ 0 ∧ v + t • u ≠ 0 ∧ u ⬝ᵥ (v + t • u) = 0 := by
  have hu : u ≠ 0 := by
    intro e
    rw [e] at ha
    simp [area] at ha
  let t := -(u ⬝ᵥ v) / (u ⬝ᵥ u)
  refine ⟨t, hu, ?_, ?_⟩
  · intro e
    have h := area_shear hs u v t
    rw [e] at h
    rw [← h] at ha
    simp [area] at ha
  · unfold t
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ (Hyp.dot_pos hu).ne']
    exact add_neg_cancel _

theorem bound_of_frames {j : Jet} (hs : ∀ x y, j.1 x y = j.1 y x)
    (hb : ∀ q ∈ frames, JetBound j q.1 q.2) (u v : V) (ha : 0 < area j.1 u v) :
    JetBound j u v := by
  obtain ⟨t, hu, hw, hz⟩ := gram_orthogonal hs u v ha
  exact JetBound.of_shear (j := j) (u := u) (v := v) (t := t) hs
    (bound_orthogonal (j := j) hb hu hw hz)

end Lengths.Curv

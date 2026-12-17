import KLP.Scalar.Average

/-! Two separated shell patches in the direction of an arbitrary real frequency. -/
open KLP.Haar KLP.Exterior KLP.Shell
noncomputable section
namespace KLP.Scalar

variable {Γ : Subgroup (G 7)} {R L C : ℝ} {w : Walk Γ R L}

private theorem max_index (θ : Weight 7) : ∃ i : Index, |θ i| = ‖θ‖ := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun i => |θ i|) Finset.univ_nonempty
  exact ⟨i, le_antisymm (norm_le_pi_norm _ _)
    ((pi_norm_le_iff_of_nonneg (abs_nonneg (θ i))).mpr fun j => hi j (Finset.mem_univ j))⟩

private theorem axis_phase (θ : Weight 7) (hL : 0 < L) :
    ∃ t : Weight 7, ‖t‖ ≤ L/4 ∧ ‖phase L θ t‖ = ‖θ‖/4 := by
  obtain ⟨i,hi⟩ := max_index θ
  let t : Weight 7 := Pi.single i (L/4)
  refine ⟨t,(pi_norm_le_iff_of_nonneg (by positivity)).mpr ?_,?_⟩
  · intro j
    by_cases h : j = i
    · subst j
      rw [show t = Pi.single i (L/4) from rfl,Pi.single_eq_same,Real.norm_eq_abs,
        abs_of_pos (by positivity : 0 < L/4)]
    · rw [show t = Pi.single i (L/4) from rfl, Pi.single_eq_of_ne h,norm_zero]
      positivity
  · have hsum : (∑ j, θ j * t j) = θ i * (L/4) := by
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
      · simp [t]
      · intro j _ hji
        simp [t,Pi.single_eq_of_ne hji]
    rw [phase_apply,hsum,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
      show θ i * (L/4) / L = θ i / 4 by field_simp,abs_div,hi]
    norm_num

/-- One of two patch centers is uniformly separated from a prescribed complex value. -/
theorem separated_center (θ : Weight 7) (hθ : ‖θ‖ ≤ 1) (hL : 0 < L) (R : ℝ) (z : ℂ) :
    ∃ b : Weight 7, ‖b-center R‖ ≤ L/4 ∧ ‖θ‖/16 ≤ ‖wave L θ b - z‖ := by
  obtain ⟨t,ht,he⟩ := axis_phase θ hL
  have hh : ‖phase L θ (center R+t-center R)‖ = ‖θ‖/4 := by
    rw [add_sub_cancel_left,he]
  have hs := wave_lower (L := L) θ (center R+t) (center R) (by rw [hh]; linarith)
  rw [hh] at hs
  have htriangle := norm_sub_le_norm_sub_add_norm_sub (wave L θ (center R+t)) z (wave L θ (center R))
  rw [norm_sub_rev z] at htriangle
  rcases le_total (‖θ‖/16) ‖wave L θ (center R) - z‖ with h|h
  · exact ⟨center R, by rw [sub_self,norm_zero]; positivity, h⟩
  · exact ⟨center R+t, by rw [add_sub_cancel_left]; exact ht, by linarith⟩

def patchMass (C : ℝ) := (1/1024:ℝ)^6 / C

theorem patchMass_pos (hC : 0 < C) : 0 < patchMass C := by unfold patchMass; positivity

theorem patch_weight (h : Bounds w C) (hL : 1024*C ≤ L)
    (b : Weight 7) (hb : ‖b-center R‖ ≤ L/4) :
    patchMass C ≤ ∑ g ∈ w.patchSet b (L/1024), w.p g := by
  have hl := w.L_pos
  have hi := h.inner b (L/1024) (by linarith) (by linarith)
  rw [show L/1024/L = 1/1024 by field_simp, mul_comm C] at hi
  exact (div_le_iff₀ h.pos).mpr hi

end KLP.Scalar

import KLP.Energy.Kernel

/-! The positive kernel tests two finite real measures against a single
small window of real tilts. -/
open KLP.Haar KLP.Scalar MeasureTheory
open scoped ComplexConjugate
set_option autoImplicit false
noncomputable section
namespace KLP.Energy

variable {ι ι' : Type*} (a L : ℝ) (I : Finset ι) (J : Finset ι')
    (b : ι → ℝ) (c : ι' → ℝ) (s : ι → Weight 7) (t : ι' → Weight 7)

theorem pair_expand (θ : Weight 7) :
    ((∑ i ∈ I, (b i : ℂ) * wave L θ (s i)) *
    conj (∑ j ∈ J, (c j : ℂ) * wave L θ (t j))).re =
    ∑ i ∈ I, ∑ j ∈ J, (b i * c j) * (wave L θ (s i - t j)).re := by
  rw [map_sum, Finset.sum_mul, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, Complex.conj_ofReal, wave_sub]
  rw [show (b i : ℂ) * wave L θ (s i) * (c j * conj (wave L θ (t j))) =
    ((b i * c j : ℝ) : ℂ) * (wave L θ (s i) * conj (wave L θ (t j))) by
      rw [Complex.ofReal_mul]; ring, Complex.re_ofReal_mul]

theorem pair_integrable :
    Integrable (fun θ => ((∑ i ∈ I, (b i : ℂ) * wave L θ (s i)) *
      conj (∑ j ∈ J, (c j : ℂ) * wave L θ (t j))).re) (window a) := by
  simp_rw [pair_expand]
  exact integrable_finsetSum _ (fun _ _ => integrable_finsetSum _ (fun _ _ =>
    (integrable_re _ _ _).const_mul _))

theorem pair_identity :
    (∫ θ, ((∑ i ∈ I, (b i : ℂ) * wave L θ (s i)) *
      conj (∑ j ∈ J, (c j : ℂ) * wave L θ (t j))).re ∂window a) =
    ∑ i ∈ I, ∑ j ∈ J, (b i * c j) * kernel a L (s i - t j) := by
  have hi (i : ι) (j : ι') : Integrable (fun θ =>
    (b i * c j) * (wave L θ (s i - t j)).re) (window a) :=
      (integrable_re _ _ _).const_mul _
  simp_rw [pair_expand]
  rw [integral_finsetSum I (fun i _ => integrable_finsetSum J (fun j _ => hi i j))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum J (fun j _ => hi i j)]
  simp_rw [integral_const_mul, kernel]

theorem square_eq (z : ℂ) : ‖z‖ ^ 2 = (z * conj z).re := by
  rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]

theorem pair_le_square (z w : ℂ) :
    (z * conj w).re ≤ ‖z‖ ^ 2 + ‖w‖ ^ 2 := by
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_mul, Complex.norm_conj]
  nlinarith [sq_nonneg (‖z‖-‖w‖)]

end KLP.Energy

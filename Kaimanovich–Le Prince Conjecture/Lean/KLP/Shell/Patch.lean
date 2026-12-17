import KLP.Shell.Envelope

/-! Exact weighted volume of a QR patch. The t box has side L,
the strict upper entries lie in a box of side one. -/
open KLP.Haar KLP.Exterior MeasureTheory Metric Set
open scoped ENNReal QuotientGroup KLP.Haar.Borel
set_option autoImplicit false
noncomputable section
namespace KLP.Shell

section Box
variable {ι : Type*} [Fintype ι]

def box (b : ι → ℝ) (L : ℝ) :=
  (closedBall b (L/2)).indicator (fun _ => (1:ℝ))

theorem box_bounds (b : ι → ℝ) (L : ℝ) (t : ι → ℝ) : 0 ≤ box b L t ∧ box b L t ≤ 1 := by
  rw [box, Set.indicator]
  split <;> simp

theorem box_ne {b t : ι → ℝ} {L : ℝ} (h : box b L t ≠ 0) : ‖t-b‖ ≤ L/2 := by
  exact (dist_eq_norm t b) ▸ (mem_closedBall.mp (Set.indicator_apply_ne_zero.mp h).1)

theorem box_integrable (b : ι → ℝ) (L : ℝ) : Integrable (box b L) := by
  rw [box, integrable_indicator_iff measurableSet_closedBall]
  exact integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne

theorem box_integral (b : ι → ℝ) {L : ℝ} (hL : 0 ≤ L) :
    (∫ t, box b L t) = L ^ Fintype.card ι := by
  rw [box, integral_indicator_const _ measurableSet_closedBall,
    measureReal_def, Real.volume_pi_closedBall _ (by positivity : 0 ≤ L/2)]
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), ENNReal.toReal_ofReal (pow_nonneg hL _),
    smul_eq_mul, mul_one]

end Box

def tile (b : Weight 7) (L : ℝ) (p : positive 7) : ℝ :=
  box b L (weight p) * box 0 1 (nAfter p)

theorem tile_an (b : Weight 7) (L : ℝ) (x : Weight 7 × NCoords 7) :
    tile b L (an 7 x) = box b L x.1 * box 0 1 x.2 := by
  change tile b L (a x.1 * unipotent x.2) = _
  simp [tile, weight_mul]

theorem tile_integrable (b : Weight 7) (L : ℝ) :
    Integrable (tile b L) (leftP 7) := by
  rw [leftP, (an 7).measurableEmbedding.integrable_map_iff]
  simp only [Function.comp_def, tile_an]
  exact (box_integrable b L).mul_prod (box_integrable _ _)

theorem tile_integral (b : Weight 7) {L : ℝ} (hL : 0 ≤ L) :
    (∫ p, tile b L p ∂leftP 7) = L ^ 6 := by
  rw [leftP, (an 7).measurableEmbedding.integral_map]
  simp only [tile_an]
  rw [chartVolume, integral_prod_mul, box_integral b hL, box_integral _ zero_le_one]
  simp

def patch (b : Weight 7) (L : ℝ) (x : G 7) := compensated (tile b L) (pPart x)

theorem patch_integrable (b : Weight 7) (L : ℝ) : Integrable (patch b L) (haarG 7) := by
  rw [haarG, (coordinates 7).measurableEmbedding.integrable_map_iff]
  have he : patch b L ∘ (coordinates 7) = compensated (tile b L) ∘ Prod.snd := by
    ext ⟨k,p⟩
    simp [patch]
  rw [he]
  exact (compensated_integrable (tile_integrable b L)).comp_snd _

theorem patch_integral (b : Weight 7) {L : ℝ} (hL : 0 ≤ L) :
    (∫ x, patch b L x ∂haarG 7) = L ^ 6 := by
  rw [integral_haarG]
  have he (z : rotations 7 × positive 7) :
      patch b L (coordinates 7 z) = compensated (tile b L) z.2 := by
    rcases z with ⟨k,p⟩
    simp [patch]
  simp only [he]
  rw [integral_fun_snd, compensated_integral, tile_integral b hL]
  simp [measureReal_def, rotationHaar_univ]

end KLP.Shell

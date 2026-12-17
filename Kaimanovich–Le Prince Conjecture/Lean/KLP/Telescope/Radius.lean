import KLP.Moving.Class
import KLP.Kernel.Mask

/-! Moving radial windows in the six normalized log frequencies. -/
open KLP.Haar KLP.Exterior KLP.Shell KLP.Prefix KLP.Moving
set_option autoImplicit false
noncomputable section
namespace KLP.Telescope

def scaled (R : ℝ) (p : ℕ) (B : Cell) (t : Weight 7) : Weight 7 :=
  (p:ℝ)⁻¹ • (rate R t - label B)

def radial (D : ℝ) (x : Weight 7) := Kernel.mask 1 (‖x‖/D)

theorem continuous_scaled (R : ℝ) (p : ℕ) (B : Cell) : Continuous (scaled R p B) :=
  ((continuous_gaps.const_smul R⁻¹).sub (continuous_const (y := label B))).const_smul (p:ℝ)⁻¹

theorem continuous_radial (D : ℝ) : Continuous (radial D) :=
  (Kernel.continuous_mask _).comp (continuous_norm.div_const _)

theorem radial_unit (D : ℝ) (x : Weight 7) : radial D x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨Kernel.mask_nonneg _ _,Kernel.mask_le_one _ _⟩

theorem radial_one {D : ℝ} (hD : 0 < D) {x : Weight 7} (h : ‖x‖ ≤ D) :
    radial D x = 1 := Kernel.mask_one ((div_le_one hD).mpr h)

theorem radial_zero {D : ℝ} (hD : 0 < D) {x : Weight 7} (h : 2*D ≤ ‖x‖) :
    radial D x = 0 := Kernel.mask_zero ((le_div_iff₀ hD).mpr (by linarith))

theorem radial_lip {D : ℝ} (hD : 1 ≤ D) (x y : Weight 7) :
    |radial D x - radial D y| ≤ ‖x-y‖ := by
  refine (Kernel.mask_diff _ _ _).trans ?_
  rw [← sub_div,abs_div,abs_of_pos (zero_lt_one.trans_le hD)]
  exact (div_le_self (abs_nonneg _) hD).trans (abs_norm_sub_norm_le _ _)

variable {Γ : Subgroup (G 7)} {R L D : ℝ} {p : ℕ}

theorem scaled_norm (hp : 0 < p) (B : Cell) (t : Weight 7) :
    ‖scaled R p B t‖ = ‖rate R t - label B‖ / p := by
  rw [scaled,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),div_eq_inv_mul]

theorem scaled_le (hp : 0 < p) (B : Cell) (t : Weight 7) :
    ‖scaled R p B t‖ ≤ D ↔ ‖rate R t - label B‖ ≤ D*p := by
  rw [scaled_norm hp,div_le_iff₀ (by positivity : (0:ℝ) < p)]

theorem le_scaled (hp : 0 < p) (B : Cell) (t : Weight 7) :
    D ≤ ‖scaled R p B t‖ ↔ D*p ≤ ‖rate R t - label B‖ := by
  rw [scaled_norm hp,le_div_iff₀ (by positivity : (0:ℝ) < p)]

theorem scaled_diff (hR : 1 ≤ R) (hp : 0 < p) (B : Cell) (s t : Weight 7) :
    ‖scaled R p B s - scaled R p B t‖ ≤ 4 * ‖s-t‖ := by
  have hp' : (1:ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p from hp)
  rw [scaled,scaled,← smul_sub,sub_sub_sub_cancel_right,norm_smul,Real.norm_eq_abs,
    abs_of_pos (by positivity), ← div_eq_inv_mul]
  exact (div_le_self (norm_nonneg _) hp').trans ((rate_diff (zero_lt_one.trans_le hR) _ _).trans
    (mul_le_mul_of_nonneg_right (div_le_self (by norm_num) hR) (norm_nonneg _)))

def near (R D : ℝ) (p : ℕ) (B : Cell) : Mask :=
  fun g => ⟨fun k => radial D (scaled R p B (tOut g k)),
    (continuous_radial D).comp ((continuous_scaled R p B).comp (Walk.continuous_tOut g))⟩

theorem near_eval (B : Cell) (g : G 7) (k : K) :
    near R D p B g k = radial D (scaled R p B (tOut g k)) := rfl

theorem near_unit (B : Cell) (g : G 7) (k : K) :
    near R D p B g k ∈ Set.Icc (0:ℝ) 1 := radial_unit _ _

theorem near_one (hp : 0 < p) (hD : 0 < D) {B : Cell} {g : G 7} {k : K}
    (h : ‖rate R (tOut g k) - label B‖ ≤ D*p) : near R D p B g k = 1 :=
  radial_one hD ((scaled_le hp _ _).mpr h)

theorem near_zero (hp : 0 < p) (hD : 0 < D) {B : Cell} {g : G 7} {k : K}
    (h : 2*D*p ≤ ‖rate R (tOut g k) - label B‖) : near R D p B g k = 0 :=
  radial_zero hD ((le_scaled hp _ _).mpr h)

theorem near_lip (hp : 0 < p) (hD : 1 ≤ D) (hR : 1 ≤ R)
    (B : Cell) (g : G 7) (k l : K) :
    |near R D p B g k - near R D p B g l| ≤ 4*‖tOut g k - tOut g l‖ :=
  (radial_lip hD _ _).trans (scaled_diff hR hp B _ _)

theorem near_supported (hp : 0 < p) (hD : 0 < D)
    (S : Finset (G 7)) (B : Cell) :
    Prefix.Supported S R (2*D*p) 0 1 B (near R D p B) := by
  intro g _ k
  have hu := near_unit (R:=R) (D:=D) (p:=p) B g k
  exact ⟨(abs_of_nonneg hu.1).trans_le hu.2, fun h =>
    ⟨(not_le.mp (fun hs => h (near_zero hp hD hs))).le,dOut_nonneg _ _⟩⟩

theorem rate_norm (hR : 0 < R) {t : Weight 7} {x : ℝ} (h : ‖t‖ ≤ 7*R*x) :
    ‖rate R t‖ ≤ 28*x := by
  rw [rate,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),← div_eq_inv_mul,
    div_le_iff₀ hR]
  linarith [gaps_le t]

theorem product_rate (w : Walk Γ R L) {n : ℕ} {g : G 7}
    (hg : g ∈ w.products n) (k : K) : ‖rate R (tOut g k)‖ ≤ 28*n :=
  rate_norm w.R_pos ((norm_tOut_le g k).trans (w.product_size hg))

theorem near_full (w : Walk Γ R L) (hp : 0 < p) (hD : 0 < D)
    {n : ℕ} {B : Cell} (hB : ‖label B‖ ≤ D*p/2) (hn : 28*(n:ℝ) ≤ D*p/2)
    {g : G 7} (hg : g ∈ w.products n) (k : K) : near R D p B g k = 1 :=
  near_one hp hD ((norm_sub_le _ _).trans (by linarith [product_rate w hg k]))

end KLP.Telescope

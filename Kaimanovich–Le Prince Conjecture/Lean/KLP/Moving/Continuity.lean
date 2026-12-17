import KLP.Moving.Class
import KLP.Moving.Scale

/-! All time increments can be read on the two compact chart coordinates
once the triangular increment is kept fixed. -/
open KLP.Haar KLP.Exterior KLP.Shell KLP.Kernel KLP.Prefix KLP.Sampling
set_option autoImplicit false
noncomputable section
namespace KLP.Moving

variable {x y g : G 7} {b : ℝ} {p : positive 7}

theorem size_source {x : G 7} (h : pPart x ∈ pRegion b) :
    size x ≤ Real.exp b ∧ size x⁻¹ ≤ Real.exp b := by
  have hk : ‖kappa x‖ ≤ b := by
    rw [← factor x, kappa_mul_left]
    exact h
  exact ⟨size_of_kappa hk, size_of_kappa ((gauge.inv_norm x).trans_le hk)⟩

structure Near (b : ℝ) (x y : G 7) : Prop where
  size1 : size x ≤ Real.exp (2*b)
  size2 : size y⁻¹ ≤ Real.exp (2*b)
  diff : ‖flat x - flat y‖ ≤ Real.exp (-170*b)

theorem near_of_move (hb : Large b) (hy : pPart y ∈ pRegion b)
    {v : G 7} (hv : inc v ≤ Real.exp (-178*b)) : Near b (y*v) y := by
  obtain ⟨h,h'⟩ := size_source hy
  have hd : ‖flat (y*v) - flat y‖ ≤ Real.exp (-170*b) :=
    (right_move y v).trans ((exp_product (exp_product hb.seven h (size_nonneg _)) hv
      (inc_nonneg _)).trans (Real.exp_le_exp.mpr (by linarith [hb.pos])))
  refine ⟨?_,h'.trans (Real.exp_le_exp.mpr (by linarith [hb.pos])),hd⟩
  refine (norm_le_norm_sub_add (flat (y*v)) (flat y)).trans ?_
  rw [two_mul]
  exact hb.sum_le (hd.trans (Real.exp_le_exp.mpr (by linarith [hb.pos]))) h

theorem Near.weight_bound (h : Near b x y) (hb : Large b) :
    ‖Haar.weight (pPart x) - Haar.weight (pPart y)‖ ≤ Real.exp (-140*b) := by
  have hn := hb.pos
  refine (hb.weight_lip (by positivity) h.size1 h.size2).trans ?_
  exact (exp_product le_rfl h.diff (norm_nonneg _)).trans
    (Real.exp_le_exp.mpr (by linarith))

variable {Γ : Subgroup (G 7)} {R L : ℝ} {w : Walk Γ R L}

theorem Near.shifted_weight (h : Near b x y) (hb : Large b) (hR : 7*R ≤ b)
    {s : G 7} (hs : s ∈ w.S) :
    ‖weight (pPart (s*x)) - weight (pPart (s*y))‖ ≤ Real.exp (-120*b) := by
  have hn := hb.pos
  have hh := (w.step_size hs).trans hR
  have hs₁ := size_of_kappa hh
  have hs₂ := size_of_kappa ((gauge.inv_norm s).trans_le hh)
  have h₁ : size (s*x) ≤ Real.exp (4*b) := by
    refine (size_mul _ _).trans ((exp_product
      (exp_product hb.seven hs₁ (size_nonneg _)) h.size1 (size_nonneg _)).trans_eq ?_)
    congr 1
    ring
  have h₂ : size (s*y)⁻¹ ≤ Real.exp (4*b) := by
    rw [mul_inv_rev]
    refine (size_mul _ _).trans ((exp_product (exp_product hb.seven h.size2
      (size_nonneg _)) hs₂ (size_nonneg _)).trans_eq ?_)
    congr 1
    ring
  have h₃ := (mul_left_diff s x y).trans (exp_product (exp_product hb.seven hs₁
    (size_nonneg _)) h.diff (norm_nonneg _))
  exact (hb.weight_lip (by positivity) h₁ h₂).trans ((exp_product le_rfl h₃
    (norm_nonneg _)).trans (Real.exp_le_exp.mpr (by linarith)))


theorem near_close (hb : Large b) (hR : 7*R ≤ b) (hx : Near b x y)
    (hy : Near b (endPoint g x p) (endPoint g y p)) :
    Close w g (kPart x) (kPart y) (Real.exp (-110*b)) := by
  have hn := hb.pos
  constructor
  · rw [time_end g x p, time_end g y p, sub_sub_sub_comm, add_sub_add_right_eq_sub]
    refine (norm_sub_le _ _).trans ((hb.sum_le (hx.weight_bound hb) (hy.weight_bound hb)).trans ?_)
    exact Real.exp_le_exp.mpr (by linarith)
  · intro s hs
    rw [sigma_end s g x p, sigma_end s g y p, sub_sub_sub_comm]
    refine (norm_sub_le _ _).trans ((hb.sum_le (hy.shifted_weight hb hR hs)
      ((hy.weight_bound hb).trans (Real.exp_le_exp.mpr (by linarith)))).trans ?_)
    exact Real.exp_le_exp.mpr (by linarith)

theorem Close.symm {d : ℝ} {k l : K} (h : Close w g k l d) : Close w g l k d :=
  ⟨by rw [norm_sub_rev]; exact h.1, fun s hs => by rw [norm_sub_rev]; exact h.2 s hs⟩

end KLP.Moving

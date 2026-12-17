import Occupation10.CovMean

/-! Compression of rank-one covariance to three test vectors. -/
set_option autoImplicit false
open Filter
open scoped Classical Topology InnerProductSpace
namespace Occupation10.Cov
noncomputable section

variable {G E : Type} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {S : Finset G} (π : G →* E ≃ₗᵢ[ℝ] E)

theorem rep_mul (g h : G) (x : E) : π (g*h) x = π g (π h x) := by
  rw [map_mul]
  rfl

theorem rep_one (x : E) : π 1 x = x := by
  rw [map_one]
  rfl

def coeff (w x : E) (g : G) : ℝ := ⟪w, π g x⟫_ℝ

theorem coeff_bound {w : E} (hw : ‖w‖ = 1) (x : E) (g : G) :
    |coeff π w x g| ≤ ‖x‖ := by
  simpa only [coeff, hw, one_mul, LinearIsometryEquiv.norm_map] using
    abs_real_inner_le_norm w (π g x)

def covForms (hS : Marks S) (w : ℕ → E) (hw : ∀ n, ‖w n‖ = 1) : Forms E where
  term n := {
    pair x y := times S n (fun g => coeff π (w n) x g * coeff π (w n) y g)
    symm x y := by
      congr 1
      funext g
      exact mul_comm _ _
    add x y z := by
      simp only [coeff, map_add, inner_add_right, add_mul, (mean_times hS n).add]
    smul c x y := by
      simp only [coeff, map_smul, real_inner_smul_right, mul_assoc, (mean_times hS n).mul]
    pos x := (mean_times hS n).nonneg (fun _ => mul_self_nonneg _)
  }
  bound n x y := by
    apply (mean_times hS n).abs_le_const
    intro g
    rw [abs_mul]
    exact mul_le_mul (coeff_bound π (hw n) _ _) (coeff_bound π (hw n) _ _)
      (abs_nonneg _) (norm_nonneg _)

theorem cov_q (hS : Marks S) (w : ℕ → E) (hw : ∀ n, ‖w n‖ = 1) (n : ℕ) (x : E) :
    ((covForms π hS w hw).term n).q x = times S n (fun g => coeff π (w n) x g ^ 2) := by
  simp only [Gram.q, covForms, sq]

/-- The finite-level trace test is polynomial, so exact orthogonality is only
needed after taking the limit. -/
def test {V : Type} [AddCommGroup V] [Module ℝ V] (B D : Gram V) (x y z : V) :=
  (2 - B.q x) * D.q x + (2 - B.q y) * D.q y + (2 - B.q z) * D.q z -
  2 * (B.pair x y * D.pair x y + B.pair z x * D.pair z x + B.pair z y * D.pair z y)

theorem test_pt {w : E} (hw : ‖w‖ = 1) (x y z : E) (g : G) :
    (2 - ⟪x,x⟫_ℝ) * (coeff π w x g * coeff π w x g) +
    (2 - ⟪y,y⟫_ℝ) * (coeff π w y g * coeff π w y g) +
    (2 - ⟪z,z⟫_ℝ) * (coeff π w z g * coeff π w z g) -
    2 * (⟪x,y⟫_ℝ * (coeff π w x g * coeff π w y g) +
      ⟪z,x⟫_ℝ * (coeff π w z g * coeff π w x g) +
      ⟪z,y⟫_ℝ * (coeff π w z g * coeff π w y g)) ≤ 1 := by
  let r := w - coeff π w x g • π g x - coeff π w y g • π g y - coeff π w z g • π g z
  have hr : 0 ≤ ⟪r, r⟫_ℝ := real_inner_self_nonneg
  have hww : ⟪w,w⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hw, one_pow]
  unfold r coeff at hr
  unfold coeff
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    LinearIsometryEquiv.inner_map_map, real_inner_comm w (π g x), real_inner_comm w (π g y),
    real_inner_comm w (π g z), real_inner_comm x y, real_inner_comm z x, real_inner_comm z y,
    hww] at hr
  linarith only [hr]

theorem test_le (hS : Marks S) (w : ℕ → E) (hw : ∀ n, ‖w n‖ = 1)
    (x y z : E) (n : ℕ) :
    test ((Forms.innerForms E).term n) ((covForms π hS w hw).term n) x y z ≤ 1 := by
  have h := (mean_times hS n).le_const (test_pt π (hw n) x y z)
  simp only [(mean_times hS n).sub, (mean_times hS n).add, (mean_times hS n).mul] at h
  exact h

theorem limit_test (B D : Forms E) (x y z : Seq E) :
    Tendsto (fun n => test (B.term n) (D.term n) (x.val n) (y.val n) (z.val n)) U
      (𝓝 (test B.limit D.limit x y z)) := by
  have hj (t : Seq E) := ((B.lim_q t).const_sub 2).mul (D.lim_q t)
  have hk (u v : Seq E) := (B.lim_pair u v).mul (D.lim_pair u v)
  exact (((hj x).add (hj y)).add (hj z)).sub
    ((((hk x y).add (hk z x)).add (hk z y)).const_mul 2)

theorem cov_trace (hS : Marks S) (w : ℕ → E) (hw : ∀ n, ‖w n‖ = 1) :
    (Forms.base E).Trace3 (covForms π hS w hw).limit := by
  intro x y z hx hy hz hxy hzx hzy
  have h := le_of_tendsto_of_tendsto'
    (limit_test (Forms.innerForms E) (covForms π hS w hw) x y z)
    (tendsto_const_nhds (x := (1:ℝ)))
    (fun n => test_le π hS w hw (x.val n) (y.val n) (z.val n) n)
  unfold test at h
  change (2 - (Forms.base E).q x) * _ + _ + _ - _ ≤ 1 at h
  rw [hx, hy, hz, hxy, hzx, hzy] at h
  linarith

end
end Occupation10.Cov

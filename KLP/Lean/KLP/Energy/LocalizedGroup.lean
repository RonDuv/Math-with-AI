import KLP.Energy.Group
import KLP.Energy.Local

/-! Uniform localized control of the squared group coefficients at any
time below the current induction level. -/
open KLP.Haar KLP.Exterior KLP.Energy KLP.Renewal MeasureTheory
open scoped KLP.Haar.Borel QuotientGroup Classical
set_option autoImplicit false
noncomputable section
namespace KLP.Shell.Walk

variable {Γ : Subgroup (G 7)} {R L C c B a T M : ℝ} {w : Walk Γ R L} {N n : ℕ}

def cost (C c a : ℝ) := 17 * (testCost C a / c)

structure Controls (w : Walk Γ R L) (C c B a : ℝ) : Prop where
  bounds : Bounds w C
  exp : C ≤ Real.exp (R/32)
  c_pos : 0 < c
  good : ∀ g : G 7, c ≤ (rotationHaar 7).real (good g)
  volume : VolumeBound B
  B_pos : 0 < B
  a_pos : 0 < a
  a_le : 2*a ≤ 1
  width : 24*a*(7*R) ≤ L

theorem Controls.nonneg (h : w.Controls C c B a) : 0 ≤ cost C c a :=
  mul_nonneg (by norm_num) (div_nonneg (testCost_nonneg h.bounds.pos.le _) h.c_pos.le)

theorem pair_decay {M A : ℝ} (hM : 0 ≤ M) (hA : 0 ≤ A) (m : ℕ) :
    A * (M * decay (m+1))^2 + A * (M * decay m)^2 ≤
      17 * A * (M * decay (m+1))^2 := by
  have hd := pow_le_pow_left₀ (mul_nonneg hM (decay_nonneg m))
    (mul_le_mul_of_nonneg_left (decay_compare (by omega : m+1 ≤ 2*m+1)) hM) 2
  linarith [mul_le_mul_of_nonneg_left hd hA]

variable [DiscreteTopology Γ] [CompactSpace (G 7 ⧸ Γ)]


theorem Controls.subset_square (h : w.Controls C c B a)
    (hM : 1 ≤ M) (hpos : 0 < n) {A : ℝ} (hA : 0 ≤ A)
    {S : Finset (G 7)} (hS : S ⊆ w.products n)
    {U : Set K} (hU : ∀ g ∈ S, goodOut g ⊆ U)
    (hE : ∀ j ≤ n, (∫ k in U, w.angular a j k ∂rotationHaar 7) ≤
      A * (M * decay j)^2) :
    ∑ g ∈ S, w.square n g ≤ cost C c a * (L^6)⁻¹ * (M * decay n)^2 * A := by
  cases n with
  | zero => omega
  | succ m =>
    refine (group_square h.bounds h.a_pos h.width h.c_pos h.good m hS hU).trans ?_
    have hn := (add_le_add (hE (m+1) le_rfl) (hE m (Nat.le_succ _))).trans
      (pair_decay (zero_le_one.trans hM) hA m)
    refine (mul_le_mul_of_nonneg_left hn (mul_nonneg
      (div_nonneg (testCost_nonneg h.bounds.pos.le _) h.c_pos.le) (by positivity))).trans_eq ?_
    rw [cost]
    ring

theorem IH.total (ih : w.IH a M N) (h : w.Controls C c B a)
    (hM : 1 ≤ M) (hpos : 0 < n) (hn : n < N) :
    ∑ g ∈ w.products n, w.square n g ≤ cost C c a * (L^6)⁻¹ * (M * decay n)^2 := by
  simpa only [mul_one] using h.subset_square hM hpos zero_le_one (Finset.Subset.refl _)
    (U := Set.univ) (fun g _ => Set.subset_univ _)
    (fun j hj => by rw [setIntegral_univ, one_mul]; exact ih j (hj.trans_lt hn))

theorem IH.local_group (ih : w.IH a M N) (h : w.Controls C c B a)
    (hM : 1 ≤ M) (hpos : 0 < n) (hn : n < N) (s : ℕ) (hs : 704*T ≤ R*s)
    {S : Finset (G 7)} (hS : S ⊆ w.products n) (y : K)
    (hU : ∀ g ∈ S, ∀ z ∈ good g⁻¹, flagDist (act g⁻¹ z) y ≤ Real.exp (-T)) :
    ∑ g ∈ S, w.square n g ≤
      (cost C c a * (L^6)⁻¹ * (M * decay n)^2 * ballCost C B s) * Real.exp (-T)^21 := by
  have he : (∑ g ∈ S.image Inv.inv, w.square n g) = ∑ g ∈ S, w.square n g := by
    rw [Finset.sum_image inv_injective.injOn]
    simp only [square_inv]
  rw [← he, mul_assoc _ (ballCost C B s)]
  refine h.subset_square hM hpos (mul_nonneg (ballCost_nonneg h.bounds.pos.le h.B_pos.le _)
    (by positivity)) ?_ (U := flagBall y (Real.exp (-T))) ?_
    (fun j hj => ih.ball h.bounds h.exp h.volume h.B_pos.le h.a_pos.le h.a_le hM (hj.trans_lt hn) s hs y)
  · intro g hg
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hg
    exact w.product_inv n x (hS hx)
  · intro g hg z hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hg
    change flagDist y z ≤ _
    rw [flagDist_symm]
    have hz' : act (x⁻¹)⁻¹ z ∈ good x⁻¹ := hz
    simpa only [← act_mul, mul_inv_cancel, act_one] using hU x hx (act (x⁻¹)⁻¹ z) hz'

end KLP.Shell.Walk

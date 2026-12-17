import KLP.Prefix.Basic
import KLP.Moving.Class

/-! Conditional averaging over the decompositions of a product h s. -/
open KLP.Haar KLP.Exterior KLP.Shell KLP.Prefix
open scoped Classical Pointwise
set_option autoImplicit false
noncomputable section
namespace KLP.Telescope

abbrev Pair := G 7 × G 7

variable {Γ : Subgroup (G 7)} {R L : ℝ} (w : Walk Γ R L)

def paths (n : ℕ) (g : G 7) :=
  ((w.products n) ×ˢ w.S).filter fun a => a.1*a.2 = g

theorem path_iff (n : ℕ) (g : G 7) (a : Pair) :
    a ∈ paths w n g ↔ (a.1 ∈ w.products n ∧ a.2 ∈ w.S) ∧ a.1*a.2 = g := by
  rw [paths,Finset.mem_filter,Finset.mem_product]

def joint (n : ℕ) (a : Pair) := w.coeff n a.1 * w.p a.2

theorem joint_sum (n : ℕ) (g : G 7) :
    ∑ a ∈ paths w n g, joint w n a = w.coeff (n+1) g := by
  rw [paths,Finset.sum_filter,Finset.sum_product,Walk.coeff]
  rfl

def cond (n : ℕ) (g : G 7) (a : Pair) := joint w n a / w.coeff (n+1) g

theorem cond_nonneg (n : ℕ) (g : G 7) (a : Pair) : 0 ≤ cond w n g a :=
  div_nonneg (mul_nonneg (w.coeff_nonneg _ _) (w.p_nonneg _)) (w.coeff_nonneg _ _)

theorem cond_sum {n : ℕ} {g : G 7} (hg : g ∈ w.products (n+1)) :
    ∑ a ∈ paths w n g, cond w n g a = 1 := by
  unfold cond
  rw [← Finset.sum_div,joint_sum,div_self (w.coeff_pos _ hg).ne']

def post (n : ℕ) (b : Mask) : Mask :=
  fun g => ∑ a ∈ paths w n g, cond w n g a • b a.1

theorem post_eval (n : ℕ) (b : Mask) (g : G 7) (k : K) :
    post w n b g k = ∑ a ∈ paths w n g, cond w n g a * b a.1 k := by
  simp only [post,ContinuousMap.sum_apply, ContinuousMap.smul_apply,smul_eq_mul]

theorem post_const {n : ℕ} {g : G 7} (hg : g ∈ w.products (n+1)) {b : Mask} {k : K}
    {c : ℝ} (h : ∀ a ∈ paths w n g, b a.1 k = c) : post w n b g k = c := by
  rw [post_eval]
  calc
    _ = ∑ a ∈ paths w n g, cond w n g a * c :=
      Finset.sum_congr rfl fun a ha => congrArg (_ * ·) (h a ha)
    _ = c := by rw [← Finset.sum_mul,cond_sum w hg,one_mul]

theorem post_unit {n : ℕ} {g : G 7} (hg : g ∈ w.products (n+1)) {b : Mask} {k : K}
    (h : ∀ a ∈ paths w n g, b a.1 k ∈ Set.Icc (0:ℝ) 1) :
    post w n b g k ∈ Set.Icc (0:ℝ) 1 := by
  rw [post_eval]
  exact ⟨Finset.sum_nonneg (fun a ha => mul_nonneg (cond_nonneg _ _ _ _) (h a ha).1),
    (Finset.sum_le_sum fun a ha => mul_le_of_le_one_right
      (cond_nonneg w n g a) (h a ha).2).trans_eq (cond_sum w hg)⟩

theorem post_diff {n : ℕ} {g : G 7} (hg : g ∈ w.products (n+1)) {b : Mask} {k l : K}
    {c : ℝ} (h : ∀ a ∈ paths w n g, |b a.1 k - b a.1 l| ≤ c) :
    |post w n b g k - post w n b g l| ≤ c := by
  rw [post_eval,post_eval,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ a ∈ paths w n g, cond w n g a * c := by
      refine Finset.sum_le_sum fun a ha => ?_
      rw [← mul_sub,abs_mul,abs_of_nonneg (cond_nonneg _ _ _ _)]
      exact mul_le_mul_of_nonneg_left (h a ha) (cond_nonneg _ _ _ _)
    _ = c := by rw [← Finset.sum_mul,cond_sum w hg,one_mul]

theorem paths_collapse (n : ℕ) (f : Pair → ℂ) :
    (∑ g ∈ w.products (n+1), ∑ a ∈ paths w n g, f a) =
      ∑ h ∈ w.products n, ∑ s ∈ w.S, f (h,s) := by
  simp only [paths,Finset.sum_filter]
  rw [Finset.sum_comm,Finset.sum_product]
  refine Finset.sum_congr rfl fun h hh => Finset.sum_congr rfl fun s hs => ?_
  have hm : h*s ∈ w.products (n+1) := by
    rw [Walk.products_succ]
    exact Finset.mem_mul.mpr ⟨h,hh,s,hs,rfl⟩
  simp [hm]

theorem post_weighted {n : ℕ} {g : G 7} (hg : g ∈ w.products (n+1))
    (b : Mask) (k : K) (f : G 7 → ℂ) :
    (post w n b g k : ℂ) * (w.coeff (n+1) g * f g) =
      ∑ a ∈ paths w n g, (b a.1 k : ℂ) * (joint w n a * f (a.1*a.2)) := by
  rw [post_eval,Complex.ofReal_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun a ha => ?_
  have he := ((path_iff w n g a).mp ha).2
  have hp : (w.coeff (n+1) g : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (w.coeff_pos _ hg).ne'
  rw [he,cond,Complex.ofReal_mul,Complex.ofReal_div]
  field_simp

theorem post_transfer (n : ℕ) (b : Mask) (k : K) (τ : P →* ℂ) (f : K → ℂ) :
    (∑ g ∈ w.products (n+1), (post w n b g k : ℂ) *
      (w.coeff (n+1) g * tiltedPush τ g f k)) =
      ∑ h ∈ w.products n, (b h k : ℂ) *
        (w.coeff n h * tiltedPush τ h (tiltedTransfer τ w.S w.p f) k) := by
  have he := Finset.sum_congr (Eq.refl (w.products (n+1)))
    (fun g hg => post_weighted w hg b k (fun g => tiltedPush τ g f k))
  rw [he,paths_collapse]
  refine Finset.sum_congr rfl fun h _ => ?_
  simp only [tiltedPush_mul]
  simp only [tiltedPush,tiltedTransfer,Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [joint,Complex.ofReal_mul]
  ring

end KLP.Telescope

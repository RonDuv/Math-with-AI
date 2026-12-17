import KLP.Products.Weights

/-! Finite disintegration at any time and exact inversion symmetry. -/
open KLP.Haar
open scoped Classical Pointwise
set_option autoImplicit false
noncomputable section
namespace KLP.Shell.Walk

variable {Γ : Subgroup (G 7)} {R L : ℝ} (w : Walk Γ R L)
variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

def avg (n : ℕ) (f : G 7 → E) : E := ∑ g ∈ w.products n, w.coeff n g • f g

@[simp] theorem avg_zero (f : G 7 → E) : w.avg 0 f = f 1 := by
  simp [avg, coeff]

theorem avg_succ (n : ℕ) (f : G 7 → E) :
    w.avg (n+1) f = ∑ h ∈ w.products n, ∑ s ∈ w.S,
      (w.coeff n h * w.p s) • f (h*s) := by
  rw [avg]
  simp only [coeff, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h hh => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hmem : h*s ∈ w.products (n+1) := by
    rw [products_succ]
    exact Finset.mem_mul.mpr ⟨h,hh,s,hs,rfl⟩
  rw [Finset.sum_eq_single_of_mem (h*s) hmem]
  · rw [ite_eq_left rfl]
  · intro g _ hne
    rw [ite_eq_right (Ne.symm hne), zero_smul]

theorem avg_one (f : G 7 → E) :
    w.avg 1 f = ∑ s ∈ w.S, w.p s • f s := by
  rw [avg_succ]
  simp [coeff]

theorem avg_right (n : ℕ) (f : G 7 → E) :
    w.avg (n+1) f = w.avg n (fun h => w.avg 1 (fun s => f (h*s))) := by
  rw [avg_succ, avg]
  simp only [avg_one, Finset.smul_sum, mul_smul]

theorem avg_sum {ι : Type*} (n : ℕ) (S : Finset ι) (f : ι → G 7 → E) :
    w.avg n (fun g => ∑ i ∈ S, f i g) = ∑ i ∈ S, w.avg n (f i) := by
  simp only [avg, Finset.smul_sum]
  exact Finset.sum_comm

theorem avg_smul (n : ℕ) (a : ℝ) (f : G 7 → E) :
    w.avg n (fun g => a • f g) = a • w.avg n f := by
  simp only [avg, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => smul_comm ..

theorem avg_add (m n : ℕ) (f : G 7 → E) :
    w.avg (m+n) f = w.avg m (fun g => w.avg n (fun h => f (g*h))) := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [Nat.add_succ, avg_right, ih]
    simp only [w.avg_right n, mul_assoc]

theorem avg_comm (m n : ℕ) (f : G 7 → G 7 → E) :
    w.avg m (fun g => w.avg n (f g)) = w.avg n (fun h => w.avg m (fun g => f g h)) := by
  simp only [avg, Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => smul_comm ..

theorem avg_left (n : ℕ) (f : G 7 → E) :
    w.avg (n+1) f = w.avg 1 (fun s => w.avg n (fun g => f (s*g))) := by
  rw [Nat.add_comm, avg_add]

theorem avg_one_inv (f : G 7 → E) :
    w.avg 1 (fun g => f g⁻¹) = w.avg 1 f := by
  rw [avg_one, avg_one]
  refine Finset.sum_nbij' Inv.inv Inv.inv
    (fun g hg => (w.mem_inv g).mpr hg) (fun g hg => (w.mem_inv g).mpr hg)
    (fun g _ => inv_inv g) (fun g _ => inv_inv g) (fun g _ => ?_)
  rw [w.p_inv]

theorem avg_inv (n : ℕ) (f : G 7 → E) :
    w.avg n (fun g => f g⁻¹) = w.avg n f := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [avg_right, avg_left, w.avg_comm 1 n (fun s g => f (s*g))]
    simp only [mul_inv_rev]
    rw [ih (fun g => w.avg 1 (fun s => f (s⁻¹*g)))]
    exact congrArg (w.avg n) (funext fun g => w.avg_one_inv (fun s => f (s*g)))

theorem avg_const (n : ℕ) (x : E) : w.avg n (fun _ => x) = x := by
  induction n with
  | zero => exact w.avg_zero _
  | succ n ih =>
    rw [avg_left]
    simp only [ih, avg_one, ← Finset.sum_smul, w.p_sum, one_smul]

theorem coeff_sum (n : ℕ) : ∑ g ∈ w.products n, w.coeff n g = 1 := by
  simpa only [avg, smul_eq_mul, mul_one] using w.avg_const n (1:ℝ)

end KLP.Shell.Walk

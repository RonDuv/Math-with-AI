import Occupation10.Walk
import Mathlib.Analysis.Real.Sqrt

/-! Counting measure and elementary displacement bounds. -/
set_option autoImplicit false
open scoped Classical InnerProductSpace
noncomputable section
namespace Occupation10

variable {G : Type}

@[simp] theorem total_zero : total (0 : G →₀ ℝ) = 0 := by simp [total]

theorem total_add (f g : G →₀ ℝ) : total (f+g) = total f + total g :=
  Finsupp.sum_add_index' (h := fun _ a => a) (fun _ => rfl) (fun _ _ _ => rfl)

theorem total_smul (c : ℝ) (f : G →₀ ℝ) : total (c • f) = c * total f := by
  change (c • f).sum (fun _ a => a) = _
  rw [Finsupp.sum_smul_index (fun _ => rfl)]
  simp only [Finsupp.sum, total, Finset.mul_sum]

theorem total_sum {ι : Type} (s : Finset ι) (f : ι → G →₀ ℝ) :
    total (∑ i ∈ s, f i) = ∑ i ∈ s, total (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, total_add, ih]

theorem total_nonneg {f : G →₀ ℝ} (hf : ∀ x, 0 ≤ f x) : 0 ≤ total f :=
  Finset.sum_nonneg (fun x _ => hf x)

theorem one_le_volume {f : G →₀ ℝ} (hf : ∀ x, 0 ≤ f x) (hne : f ≠ 0) :
    1 ≤ volume f := by
  have hn := norm_pos_iff.mpr hne
  rw [volume, le_div_iff₀ (sq_pos_of_pos hn), one_mul, norm_sq_count]
  unfold total
  conv_rhs => rw [sq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f := fun j => f j) (fun j _ => hf j) hi) (hf i)

theorem avg_mono {S : Finset G} {f g : G → ℝ} (h : ∀ x ∈ S, f x ≤ g x) :
    avg S f ≤ avg S g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum h) (Nat.cast_nonneg _)

theorem avg_const {S : Finset G} (hs : S.Nonempty) (c : ℝ) :
    avg S (fun _ => c) = c := by
  have h : (0 : ℝ) < S.card := by exact_mod_cast hs.card_pos
  rw [avg, Finset.sum_const, nsmul_eq_mul, mul_comm, mul_div_cancel_right₀ _ h.ne']

theorem avg_add (S : Finset G) (f g : G → ℝ) :
    avg S (fun s => f s + g s) = avg S f + avg S g := by
  simp only [avg, Finset.sum_add_distrib, add_div]

theorem avg_sub (S : Finset G) (f g : G → ℝ) :
    avg S (fun s => f s - g s) = avg S f - avg S g := by
  simp only [avg, Finset.sum_sub_distrib, sub_div]

theorem avg_mul (S : Finset G) (c : ℝ) (f : G → ℝ) :
    avg S (fun s => c * f s) = c * avg S f := by
  simp only [avg, ← Finset.mul_sum, mul_div_assoc]

theorem avg_sum {ι : Type} (T : Finset ι) (S : Finset G) (f : ι → G → ℝ) :
    avg S (fun x => ∑ i ∈ T, f i x) = ∑ i ∈ T, avg S (f i) := by
  simp only [avg, ← Finset.sum_div]
  rw [Finset.sum_comm]

variable [Group G]

theorem energy_nonneg (S : Finset G) (f : G →₀ ℝ) : 0 ≤ energy S f :=
  div_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (Nat.cast_nonneg _)

theorem disp_mul_le (f : G →₀ ℝ) (x y : G) :
    ‖rho (x * y) f - f‖ ≤ ‖rho x f - f‖ + ‖rho y f - f‖ := by
  rw [map_mul]
  change ‖rho x (rho y f) - f‖ ≤ _
  calc
    _ ≤ ‖rho x (rho y f) - rho x f‖ + ‖rho x f - f‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ = _ := by rw [← map_sub, LinearIsometryEquiv.norm_map, add_comm]

@[simp] theorem disp_one (f : G →₀ ℝ) : ‖rho 1 f - f‖ = 0 := by
  rw [map_one]
  change ‖f - f‖ = 0
  simp

@[simp] theorem disp_inv (f : G →₀ ℝ) (x : G) :
    ‖rho x⁻¹ f - f‖ = ‖rho x f - f‖ := by
  rw [← (rho x).norm_map (rho x⁻¹ f - f), map_sub]
  change ‖(rho x * rho x⁻¹) f - rho x f‖ = _
  rw [← map_mul, mul_inv_cancel, map_one]
  exact norm_sub_rev _ _

theorem generator_displacement {S : Finset G} (f : G →₀ ℝ) {s : G} (hs : s ∈ S) :
    ‖rho s f - f‖ ≤ Real.sqrt (S.card * energy S f) := by
  have hc : (0 : ℝ) < S.card := by exact_mod_cast (Finset.card_pos.mpr ⟨s, hs⟩)
  apply Real.le_sqrt_of_sq_le
  rw [energy, avg, mul_div_cancel₀ _ hc.ne']
  exact Finset.single_le_sum (f := fun x => ‖rho x f - f‖^2) (fun _ _ => sq_nonneg _) hs

theorem word_displacement {S : Finset G} (f : G →₀ ℝ) (w : List G)
    (hw : ∀ s ∈ w, s ∈ S) :
    ‖rho w.prod f - f‖ ≤ (w.length : ℝ) * Real.sqrt (S.card * energy S f) := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [List.prod_cons, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
    exact (disp_mul_le _ _ _).trans (add_le_add
      (generator_displacement f (hw a (List.mem_cons_self ..)))
      (ih (fun s hs => hw s (List.mem_cons_of_mem _ hs))))

end Occupation10

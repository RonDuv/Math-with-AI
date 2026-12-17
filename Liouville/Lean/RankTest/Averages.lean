import RankTest.Basic

/-! Finite independent averages, concatenation of words and terminal pivot probabilities. -/

open scoped BigOperators
open Module
set_option autoImplicit false
noncomputable section
namespace LiouvilleProblem.RankTest

open Classical

variable {A V : Type} [AddCommGroup V] [Module F V]
variable {i j n : ℕ}

def concat (A : Type) (i j : ℕ) :
    ((Fin i → A) × (Fin j → A)) ≃ (Fin (i+j) → A) where
  toFun xy := Fin.append xy.1 xy.2
  invFun z := ((fun a => z (Fin.castAdd j a)), fun a => z (Fin.natAdd i a))
  left_inv := by
    rintro ⟨x,y⟩
    simp
  right_inv := by
    intro z
    exact Fin.append_castAdd_natAdd

theorem avg_split [Fintype A] (ρ : A → ℝ) (f : (Fin (i+j) → A) → ℝ) :
    avg ρ (i+j) f =
      avg ρ i (fun x => avg ρ j fun y => f (Fin.append x y)) := by
  unfold avg
  rw [← Equiv.sum_comp (concat A i j), Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  simp only [concat, Equiv.coe_fn_mk]
  rw [Fin.prod_univ_add]
  simp [mul_assoc]

theorem avg_const [Fintype A] (ρ : A → ℝ) (hρ : ∑ a, ρ a = 1) (n : ℕ) (c : ℝ) :
    avg ρ n (fun _ => c) = c := by
  unfold avg
  rw [← Finset.sum_mul, ← Fintype.prod_sum (fun (_ : Fin n) (a : A) => ρ a)]
  simp [hρ]

theorem avg_le [Fintype A] (ρ : A → ℝ) (hρ : ∀ a, 0 ≤ ρ a)
    {f g : (Fin n → A) → ℝ} (h : ∀ x, f x ≤ g x) :
    avg ρ n f ≤ avg ρ n g :=
  Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x)
    (Finset.prod_nonneg fun _ _ => hρ _)

theorem avg_left [Fintype A] (ρ : A → ℝ) (f : (Fin n → A) → ℝ) (c : ℝ) :
    avg ρ n (fun x => c * f x) = c * avg ρ n f := by
  unfold avg
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem avg_right [Fintype A] (ρ : A → ℝ) (f : (Fin n → A) → ℝ) (c : ℝ) :
    avg ρ n (fun x => f x * c) = avg ρ n f * c := by
  unfold avg
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm

theorem avg_sum [Fintype A] {ι : Type} (s : Finset ι) (ρ : A → ℝ)
    (f : ι → (Fin n → A) → ℝ) :
    avg ρ n (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, avg ρ n (f i) := by
  unfold avg
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

def path (g : A → V ≃ₗ[F] V) (v : V) (x : Fin n → A) (a : ℕ) : V :=
  firstProduct g x a v

theorem list_append (g : A → V ≃ₗ[F] V) (x : Fin i → A) (y : Fin j → A) :
    List.ofFn (g ∘ (Fin.append x y)) = List.ofFn (g ∘ x) ++ List.ofFn (g ∘ y) := by
  rw [List.ofFn_add]
  simp [Function.comp_def]

theorem path_append_left (g : A → V ≃ₗ[F] V) (v : V)
    (x : Fin i → A) (y : Fin j → A) (a : ℕ) (ha : a ≤ i) :
    path g v (Fin.append x y) a = path g v x a := by
  unfold path firstProduct
  rw [list_append, List.take_append_of_le_length (by simpa using ha)]

theorem path_append_right (g : A → V ≃ₗ[F] V) (v : V)
    (x : Fin i → A) (y : Fin j → A) (a : ℕ) :
    path g v (Fin.append x y) (i+a) = firstProduct g x i (path g v y a) := by
  unfold path firstProduct
  rw [list_append, List.take_append]
  rw [List.take_of_length_le (l := List.ofFn (g ∘ x)) (i := i+a) (by simp),
      List.take_of_length_le (l := List.ofFn (g ∘ x)) (i := i) (by simp)]
  simp

theorem pivot_anti [Fintype A] (ρ : A → ℝ) (hρ : ∀ a, 0 ≤ ρ a)
    (hn : ∑ a, ρ a = 1) (g : A → V ≃ₗ[F] V) (v : V) :
    Antitone (pivot ρ g v) := by
  intro i n hin
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hin
  unfold pivot
  rw [avg_split]
  apply avg_le ρ hρ
  intro x
  rw [← avg_const ρ hn j (if v ∈ later (trajectory g v x) then 0 else 1)]
  apply avg_le ρ hρ
  intro y
  have hle : later (trajectory g v x) ≤ later (trajectory g v (Fin.append x y)) := by
    apply Submodule.span_mono
    rintro _ ⟨b, rfl⟩
    refine ⟨Fin.castAdd j b, ?_⟩
    exact path_append_left _ _ _ _ _ b.isLt
  split
  · split <;> norm_num
  next h =>
    split
    next hv => exact (h (hle hv)).elim
    · exact le_rfl


end LiouvilleProblem.RankTest

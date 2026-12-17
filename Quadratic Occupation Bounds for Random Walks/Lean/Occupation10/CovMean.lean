import Occupation10.CovLimit
import Occupation10.Elementary

/-! Linear averages over words and the Cesàro telescoping identity. -/
set_option autoImplicit false
open scoped Classical InnerProductSpace
namespace Occupation10.Cov
noncomputable section

variable {G : Type}

/-- Properties needed of a finite probability average. -/
structure Mean (M : (G → ℝ) → ℝ) : Prop where
  mono : ∀ {f g}, (∀ x, f x ≤ g x) → M f ≤ M g
  const : ∀ c, M (fun _ => c) = c
  add : ∀ f g, M (fun x => f x + g x) = M f + M g
  mul : ∀ c f, M (fun x => c * f x) = c * M f

namespace Mean

variable {M : (G → ℝ) → ℝ} (h : Mean M)
include h

theorem sub (f g : G → ℝ) : M (fun x => f x - g x) = M f - M g := by
  simp_rw [sub_eq_add_neg, ← neg_one_mul (g _)]
  rw [h.add, h.mul, neg_one_mul]

theorem nonneg {f : G → ℝ} (hf : ∀ x, 0 ≤ f x) : 0 ≤ M f := by
  rw [← h.const 0]
  exact h.mono hf

theorem le_const {f : G → ℝ} {c : ℝ} (hf : ∀ x, f x ≤ c) : M f ≤ c := by
  rw [← h.const c]
  exact h.mono hf

theorem abs_le_const {f : G → ℝ} {c : ℝ} (hf : ∀ x, |f x| ≤ c) : |M f| ≤ c := by
  exact abs_le.mpr ⟨(h.const (-c)).symm.trans_le (h.mono (fun x => (abs_le.mp (hf x)).1)),
    h.le_const fun x => (abs_le.mp (hf x)).2⟩

theorem sum {ι : Type} (T : Finset ι) (f : ι → G → ℝ) :
    M (fun x => ∑ i ∈ T, f i x) = ∑ i ∈ T, M (f i) := by
  induction T using Finset.induction_on with
  | empty => simp [h.const]
  | @insert i T hi ih =>
    simp only [Finset.sum_insert hi, h.add, ih]

theorem interchange {ι : Type} (T : Finset ι) (f : ι → G → ℝ) :
    M (fun x => avg T (fun i => f i x)) = avg T (fun i => M (f i)) := by
  simp only [avg, div_eq_inv_mul, h.mul, h.sum]

end Mean

theorem mean_avg {ι : Type} (T : Finset ι) (hne : T.Nonempty)
    {M : ι → (G → ℝ) → ℝ} (h : ∀ i, Mean (M i)) :
    Mean (fun f => avg T (fun i => M i f)) where
  mono hf := avg_mono fun i _ => (h i).mono hf
  const c := by simp only [(h _).const, avg_const hne]
  add f g := by simp only [(h _).add, avg_add]
  mul c f := by simp only [(h _).mul, avg_mul]

variable [Group G] {S : Finset G}

theorem mean_block (hS : Marks S) (n : ℕ) : Mean (block S n) := by
  induction n with
  | zero =>
    exact ⟨fun h => h 1, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  | succ n ih =>
    have ha (s : G) : Mean (fun f => block S n (fun x => f (s*x))) :=
      ⟨fun h => ih.mono (fun x => h (s*x)), ih.const,
        fun f g => ih.add (fun x => f (s*x)) (fun x => g (s*x)),
        fun c f => ih.mul c (fun x => f (s*x))⟩
    exact mean_avg S hS.1 ha

theorem block_right (S : Finset G) (n : ℕ) (f : G → ℝ) :
    block S (n+1) f = block S n (fun x => avg S (fun s => f (x*s))) := by
  induction n generalizing f with
  | zero => simp [block]
  | succ n ih =>
    change avg S (fun s => block S (n+1) (fun x => f (s*x))) =
      avg S (fun s => block S n (fun x => avg S (fun t => f (s*x*t))))
    simp only [ih, mul_assoc]

def times (S : Finset G) (n : ℕ) (f : G → ℝ) :=
  avg (Finset.range (n+1)) (fun j => block S j f)

theorem mean_times (hS : Marks S) (n : ℕ) : Mean (times S n) :=
  mean_avg (Finset.range (n+1)) (by simp) (mean_block hS)

theorem telescope (hS : Marks S) (n : ℕ) (f : G → ℝ) :
    times S n (fun x => avg S (fun s => f (x*s)) - f x) =
      (block S (n+1) f - f 1) * err n := by
  unfold times avg
  have hj (j : ℕ) :
      block S j (fun x => avg S (fun s => f (x*s)) - f x) =
        block S (j+1) f - block S j f := by
    rw [(mean_block hS j).sub, block_right]
  change (∑ j ∈ Finset.range (n+1),
    block S j (fun x => avg S (fun s => f (x*s)) - f x)) / _ = _
  simp only [hj, Finset.sum_range_sub (fun j => block S j f), Finset.card_range,
    Nat.cast_add, Nat.cast_one, err]
  rw [mul_one_div]
  rfl

end
end Occupation10.Cov

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Positive series on words and the moments of a geometric count. -/
open scoped BigOperators
set_option autoImplicit false
noncomputable section
namespace LiouvilleProblem.Tensor

variable {X Y : Type}

theorem hs_sigma {β : X → Type} {f : (Σ x, β x) → ℝ}
    {g : X → ℝ} {a : ℝ} (hf : ∀ z, 0 ≤ f z)
    (h : ∀ x, HasSum (fun y => f ⟨x,y⟩) (g x)) (ht : HasSum g a) :
    HasSum f a := by
  apply ht.sigma_of_hasSum h
  rw [summable_sigma_of_nonneg hf]
  exact ⟨fun x => (h x).summable, ht.summable.congr fun x => (h x).tsum_eq.symm⟩

theorem hs_pair {f : X × Y → ℝ} {g : X → ℝ} {a : ℝ} (hf : ∀ z, 0 ≤ f z)
    (h : ∀ x, HasSum (fun y => f (x,y)) (g x)) (ht : HasSum g a) :
    HasSum f a := by
  have hs : Summable f := by
    rw [summable_prod_of_nonneg hf]
    exact ⟨fun x => (h x).summable, ht.summable.congr fun x => (h x).tsum_eq.symm⟩
  apply hs.hasSum_iff.mpr
  rw [hs.tsum_prod]
  refine Eq.trans ?_ ht.tsum_eq
  exact tsum_congr fun x => (h x).tsum_eq

theorem hs_mul {f : X → ℝ} {g : Y → ℝ} {a b : ℝ}
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ y, 0 ≤ g y)
    (hx : HasSum f a) (hy : HasSum g b) :
    HasSum (fun z : X × Y => f z.1 * g z.2) (a * b) := by
  exact hs_pair (fun z => mul_nonneg (hf _) (hg _))
    (fun x => hy.mul_left (f x)) (hx.mul_right b)

theorem hs_tuple (n : ℕ) (f : Fin n → X → ℝ) (a : Fin n → ℝ)
    (hf : ∀ i x, 0 ≤ f i x) (h : ∀ i, HasSum (f i) (a i)) :
    HasSum (fun x : Fin n → X => ∏ i, f i (x i)) (∏ i, a i) := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [Fin.prod_univ_succ]
    apply (Fin.consEquiv (fun _ : Fin (n+1) => X)).hasSum_iff.mp
    have hs := ih (fun i => f i.succ) (fun i => a i.succ)
      (fun i => hf i.succ) (fun i => h i.succ)
    apply (hs_mul (hf 0) (fun x => Finset.prod_nonneg fun i _ => hf i.succ _) (h 0) hs).congr_fun
    intro z
    simp [Fin.prod_univ_succ]

theorem hs_power_tuple (n : ℕ) (f : X → ℝ) (a : ℝ)
    (hf : ∀ x, 0 ≤ f x) (h : HasSum f a) :
    HasSum (fun x : Fin n → X => ∏ i, f (x i)) (a^n) := by
  simpa using hs_tuple n (fun _ => f) (fun _ => a) (fun _ => hf) (fun _ => h)

def geom (s b : ℝ) (n : ℕ) : ℝ := s/(s+b) * (b/(s+b))^n

variable {s b : ℝ}

theorem geom_nonneg (hs : 0 < s) (hb : 0 ≤ b) (n : ℕ) : 0 ≤ geom s b n := by
  unfold geom
  positivity

theorem geom_ratio (hs : 0 < s) (hb : 0 ≤ b) : b/(s+b) < 1 :=
  (div_lt_one (by positivity)).mpr (by linarith)

theorem geom_norm (hs : 0 < s) (hb : 0 ≤ b) : ‖b/(s+b)‖ < 1 := by
  rw [Real.norm_of_nonneg (by positivity)]
  exact geom_ratio hs hb

theorem geom_compl (hs : 0 < s) (hb : 0 ≤ b) : 1-b/(s+b) = s/(s+b) := by
  have hp : 0 < s+b := by positivity
  field_simp
  ring

theorem geom_total (hs : 0 < s) (hb : 0 ≤ b) : HasSum (geom s b) 1 := by
  have hp : 0 < s+b := by positivity
  have h := (hasSum_geometric_of_lt_one (by positivity) (geom_ratio hs hb)).mul_left (s/(s+b))
  rw [geom_compl hs hb, mul_inv_cancel₀ (by positivity)] at h
  exact h

theorem geom_first (hs : 0 < s) (hb : 0 ≤ b) :
    HasSum (fun n : ℕ => geom s b n * n) (b/s) := by
  have hp : 0 < s+b := by positivity
  have hr : 0 < 1 - b/(s+b) := sub_pos.mpr (geom_ratio hs hb)
  have he : s/(s+b) * (b/(s+b)/(1-b/(s+b))^2) = b/s := by
    rw [geom_compl hs hb]
    field_simp
  rw [← he]
  apply ((hasSum_coe_mul_geometric_of_norm_lt_one (geom_norm hs hb)).mul_left (s/(s+b))).congr_fun
  intro n
  unfold geom
  ring

theorem geom_sq (hs : 0 < s) (hb : 0 ≤ b) :
    HasSum (fun n : ℕ => geom s b n * (n:ℝ)^2) (b/s*(1+2*(b/s))) := by
  have hp : 0 < s+b := by positivity
  have hr : 0 < 1 - b/(s+b) := sub_pos.mpr (geom_ratio hs hb)
  have he : s/(s+b) * (b/(s+b)*(1+b/(s+b))/(1-b/(s+b))^3) =
      b/s*(1+2*(b/s)) := by
    rw [geom_compl hs hb]
    field_simp
    ring
  rw [← he]
  apply ((hasSum_sq_mul_geometric_of_norm_lt_one (geom_norm hs hb)).mul_left (s/(s+b))).congr_fun
  intro n
  unfold geom
  ring

theorem geom_intervals (hs : 0 < s) (hb : 0 ≤ b) :
    HasSum (fun n : ℕ => geom s b n * ((n:ℝ)+1)) (1+b/s) := by
  apply ((geom_total hs hb).add (geom_first hs hb)).congr_fun
  intro n
  ring

theorem geom_pairs (hs : 0 < s) (hb : 0 ≤ b) :
    HasSum (fun n : ℕ => geom s b n * (n * ((n:ℝ)+1))) (2*(b/s)*(1+b/s)) := by
  rw [show 2*(b/s)*(1+b/s) = b/s*(1+2*(b/s)) + b/s by ring]
  apply ((geom_sq hs hb).add (geom_first hs hb)).congr_fun
  intro n
  ring

end LiouvilleProblem.Tensor

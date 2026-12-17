import Sanity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Kernels of the simple walk, and the exact exponential bound. -/

set_option autoImplicit false
open scoped Classical
noncomputable section
namespace Return08
open Finset Filter Topology
variable {G : Type} [Group G] {S : Finset G}

lemma degree_pos (hm : Marking S) : 0 < (S.card : ℝ) :=
  Nat.cast_pos.mpr (card_pos.mpr hm.1)

lemma fin_le {ι : Type} {f : ι → ℝ} {v : ℝ} (hf : HasSum f v)
    (h : ∀ i, 0 ≤ f i) (F : Finset ι) : ∑ i ∈ F, f i ≤ v :=
  (hf.summable.sum_le_tsum F fun i _ => h i).trans_eq hf.tsum_eq

lemma term_le {ι : Type} {f : ι → ℝ} {v : ℝ} (hf : HasSum f v)
    (h : ∀ i, 0 ≤ f i) (i : ι) : f i ≤ v :=
  (hf.summable.le_tsum i fun j _ => h j).trans_eq hf.tsum_eq

lemma radius_rate (hm : Marking S) : spectralRadius S ∈ Rates S := by
  obtain ⟨h, hb⟩ := rates_valid hm
  refine IsClosed.csInf_mem ?_ ⟨1, h⟩ hb
  have he : Rates S = Set.Ici (0 : ℝ) ∩
      ⋂ n : ℕ, {r : ℝ | returnProb S n ≤ r ^ n} := by
    ext r
    simp only [Rates, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Ici, Set.mem_iInter]
  rw [he]
  exact isClosed_Ici.inter (isClosed_iInter fun n =>
    isClosed_le continuous_const (continuous_pow n))

/-- The n-step kernel, with the second vertex translated to the identity. -/
def walk (S : Finset G) (n : ℕ) (x y : G) : ℝ := toIdentity S n (y⁻¹ * x)

lemma walk_zero (S : Finset G) (x y : G) :
    walk S 0 x y = if x = y then 1 else 0 := by
  simp [walk, toIdentity, inv_mul_eq_one, eq_comm]

lemma walk_diag (S : Finset G) (n : ℕ) (x : G) :
    walk S n x x = returnProb S n := by simp [walk, returnProb]

lemma walk_step (S : Finset G) (n : ℕ) (x y : G) :
    walk S (n+1) x y = (∑ s ∈ S, walk S n (x*s) y) / (S.card : ℝ) := by
  simp only [walk, step_right, mul_assoc]

lemma walk_nonneg (hm : Marking S) (n : ℕ) (x y : G) :
    0 ≤ walk S n x y := (prob_interval hm n _).1

lemma walk_last (hm : Marking S) (n : ℕ) (x y : G) :
    walk S (n+1) x y = (∑ s ∈ S, walk S n x (y*s)) / (S.card : ℝ) := by
  induction n generalizing x y with
  | zero =>
    rw [walk_step]
    congr 1
    refine sum_nbij' (·⁻¹) (·⁻¹) hm.2.2.1 hm.2.2.1
      (fun _ _ => inv_inv _) (fun _ _ => inv_inv _) ?_
    intro s _
    simp only [walk_zero, eq_mul_inv_iff_mul_eq]
  | succ n ih =>
    rw [walk_step]
    conv_lhs => simp only [ih]
    conv_rhs => simp only [walk_step S n]
    simp only [div_eq_mul_inv, ← sum_mul]
    rw [sum_comm]

lemma walk_symm (hm : Marking S) (n : ℕ) (x y : G) :
    walk S n x y = walk S n y x := by
  induction n generalizing x y with
  | zero => simp only [walk_zero, eq_comm]
  | succ n ih =>
    rw [walk_step, walk_last hm]
    exact congrArg (· / (S.card : ℝ)) (sum_congr rfl fun _ _ => ih _ _)

lemma walk_add (S : Finset G) (n m : ℕ) (x y : G) :
    HasSum (fun z => walk S n x z * walk S m z y) (walk S (n+m) x y) := by
  induction n generalizing x with
  | zero =>
    rw [zero_add]
    refine (hasSum_ite_eq' x (walk S m x y)).congr_fun ?_
    intro z
    by_cases h : x = z <;> simp [walk_zero, h]
  | succ n ih =>
    rw [Nat.succ_add, walk_step]
    have h := hasSum_sum (s := S) (f := fun s z => walk S n (x*s) z * walk S m z y)
      (a := fun s => walk S (n+m) (x*s) y) (fun s _ => ih (x*s))
    refine (h.div_const (S.card : ℝ)).congr_fun ?_
    intro z
    rw [walk_step, ← sum_mul, div_mul_eq_mul_div]

lemma walk_dot (hm : Marking S) (n m : ℕ) (a : G) :
    HasSum (fun x => walk S n a x * walk S m a x) (returnProb S (n+m)) := by
  rw [← walk_diag S (n+m) a]
  exact (walk_add S n m a a).congr_fun fun x => by rw [walk_symm hm m]

lemma walk_bound (hm : Marking S) (n : ℕ) (x y : G) :
    walk S n x y ≤ spectralRadius S ^ n := by
  apply le_of_sq_le_sq _ (pow_nonneg (radius_rate hm).1 _)
  have h := term_le (walk_dot hm n n x)
    (fun z => mul_self_nonneg (walk S n x z)) y
  rw [sq, sq, ← pow_add]
  exact h.trans ((radius_rate hm).2 _)

lemma walk_word (hm : Marking S) (w : List G) (hw : ∀ s ∈ w, s ∈ S) (x : G) :
    0 < walk S w.length x (x * w.prod) := by
  induction w generalizing x with
  | nil => simp [walk_zero]
  | cons s w ih =>
    rw [List.length_cons, List.prod_cons, ← mul_assoc, walk_step]
    apply div_pos _ (degree_pos hm)
    exact sum_pos' (fun _ _ => walk_nonneg hm _ _ _)
      ⟨s, hw s (by simp), ih (fun t ht => hw t (by simp [ht])) (x*s)⟩

lemma walk_reach (hm : Marking S) (x y : G) : ∃ n, 0 < walk S n x y := by
  obtain ⟨w, hw, hw'⟩ := hm.2.2.2 (x⁻¹ * y)
  exact ⟨w.length, by simpa [hw'] using walk_word hm w hw x⟩

lemma radius_pos (hm : Marking S) : 0 < spectralRadius S := by
  obtain ⟨s, hs⟩ := hm.1
  have h : 0 < walk S 1 1 s := by
    simpa using walk_word hm [s] (by simpa using hs) 1
  simpa using h.trans_le (walk_bound hm _ _ _)

end Return08
end

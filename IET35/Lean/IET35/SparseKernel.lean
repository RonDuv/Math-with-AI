import IET35.SparseCone
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! A finite kernel proof of invariance. Weight a forward step by a factor
depending on the letter and the arrival point. Opposite perturbations on
the two letters keep each column sum at most one. The number of possible
endpoints then bounds the growth of the weighted walk. -/

set_option autoImplicit false
noncomputable section

namespace IET35.Sparse

private def K (ρ : Action) (p : Point → ℝ) : ℕ → Point → Point → ℝ
  | 0, x, y => if x = y then 1 else 0
  | n+1, x, y =>
    ((1+p (gen ρ false x))*K ρ p n (gen ρ false x) y +
      (1-p (gen ρ true x))*K ρ p n (gen ρ true x) y)/2

private theorem K_nonneg (ρ : Action) (p : Point → ℝ) (hp : ∀ x, |p x| ≤ 1/2)
    (n : ℕ) (x y : Point) : 0 ≤ K ρ p n x y := by
  induction n generalizing x with
  | zero => rw [K]; split <;> norm_num
  | succ n ih =>
    rw [K]
    have ha : 0 ≤ 1 + p (gen ρ false x) := by
      linarith [(abs_le.mp (hp (gen ρ false x))).1]
    have hb : 0 ≤ 1 - p (gen ρ true x) := by
      linarith [(abs_le.mp (hp (gen ρ true x))).2]
    exact div_nonneg (add_nonneg (mul_nonneg ha (ih _)) (mul_nonneg hb (ih _))) (by norm_num)

private theorem sum_image_le (s t : Finset Point) (q : Equiv.Perm Point)
    (h : s.image q ⊆ t) (f : Point → ℝ) (hf : ∀ z, 0 ≤ f z) :
    ∑ x ∈ s, f (q x) ≤ ∑ z ∈ t, f z := by
  rw [← Finset.sum_image q.injective.injOn]
  exact Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => hf _)

private theorem sum_half (s : Finset Point) (f g : Point → ℝ) :
    ∑ x ∈ s, (f x + g x)/2 = ((∑ x ∈ s, f x) + (∑ x ∈ s, g x))/2 := by
  rw [← Finset.sum_add_distrib, div_eq_mul_inv, Finset.sum_mul]
  simp only [div_eq_mul_inv]

private theorem K_column (ρ : Action) (p : Point → ℝ) (hp : ∀ x, |p x| ≤ 1/2)
    (n : ℕ) (s : Finset Point) (y : Point) : ∑ x ∈ s, K ρ p n x y ≤ 1 := by
  induction n generalizing s with
  | zero =>
    by_cases hy : y ∈ s <;> simp [K, hy]
  | succ n ih =>
    let t := s.image (gen ρ false) ∪ s.image (gen ρ true)
    let f := fun z => (1+p z)*K ρ p n z y
    let g := fun z => (1-p z)*K ρ p n z y
    have ha := sum_image_le s t (gen ρ false) Finset.subset_union_left f
      (fun z => mul_nonneg (by linarith [(abs_le.mp (hp z)).1]) (K_nonneg ρ p hp n z y))
    have hb := sum_image_le s t (gen ρ true) Finset.subset_union_right g
      (fun z => mul_nonneg (by linarith [(abs_le.mp (hp z)).2]) (K_nonneg ρ p hp n z y))
    calc
      _ = ((∑ x ∈ s, f (gen ρ false x)) + (∑ x ∈ s, g (gen ρ true x)))/2 :=
        sum_half s (fun x => f (gen ρ false x)) (fun x => g (gen ρ true x))
      _ ≤ ((∑ z ∈ t, f z) + (∑ z ∈ t, g z))/2 := by linarith
      _ = ∑ z ∈ t, K ρ p n z y := by
        rw [← sum_half]
        apply Finset.sum_congr rfl
        intro z _
        unfold f g
        ring
      _ ≤ 1 := ih t

private theorem K_le (ρ : Action) (p : Point → ℝ) (hp : ∀ x, |p x| ≤ 1/2)
    (n : ℕ) (x y : Point) : K ρ p n x y ≤ 1 := by
  simpa using K_column ρ p hp n {x} y

private theorem exp_midpoint (a b : ℝ) :
    Real.exp ((a+b)/2) ≤ (Real.exp a + Real.exp b)/2 := by
  let z := (a+b)/2
  have ha := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (a-z)) (Real.exp_pos z).le
  have hb := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (b-z)) (Real.exp_pos z).le
  rw [← Real.exp_add, show z + (a-z) = a by ring] at ha
  rw [← Real.exp_add, show z + (b-z) = b by ring] at hb
  unfold z at ha hb
  linarith

private theorem exp_factor (s t : ℝ) (hs : |s| ≤ |t|) (ht : |t| ≤ 1/2) :
    Real.exp (s - 2*t^2) ≤ 1 + s := by
  have hl := (abs_le.mp (hs.trans ht)).1
  have hpos : 0 < 1 + s := by linarith
  have hmul : 1 ≤ (1-(s-2*s^2)) * (1+s) := by
    nlinarith [mul_nonneg (show 0 ≤ 1+2*s by linarith) (sq_nonneg s)]
  have hdiv := (inv_le_iff_one_le_mul₀ hpos).mpr hmul
  rw [← Real.le_log_iff_exp_le hpos]
  linarith [Real.one_sub_inv_le_log_of_pos hpos, sq_le_sq.mpr hs]

/-- Expected cumulative reward over n steps. -/
def score (ρ : Action) (f : Vec) : ℕ → Vec
  | 0 => 0
  | n+1 => f + P ρ (score ρ f n)

theorem score_eval {ρ : Action} (m : State ρ) (f : Vec) (n : ℕ) :
    m.eval (score ρ f n) = n * m.eval f := by
  induction n with
  | zero => simp [score]
  | succ n ih =>
    rw [score, map_add, m.stat, ih, Nat.cast_succ]
    ring

/-- Every term in the kernel is nonnegative. Summing over any set containing all
possible endpoints majorizes the exponential of the expected reward. -/
private theorem score_row (ρ : Action) (f : Vec) (p : Point → ℝ) (t : ℝ)
    (hp : ∀ x, |p x| ≤ |t|) (ht : |t| ≤ 1/2)
    (hf : ∀ x, f.val x = (p (gen ρ false x) - p (gen ρ true x))/2 - 2*t^2)
    (n : ℕ) (x : Point) (s : Finset Point)
    (hs : ∀ w : Word, wl w ≤ n → ρ w x ∈ s) :
    Real.exp ((score ρ f n).val x) ≤ ∑ y ∈ s, K ρ p n x y := by
  induction n generalizing x with
  | zero =>
    have hx : x ∈ s := by simpa using hs 1 (by simp)
    change Real.exp 0 ≤ _
    simp [K, hx]
  | succ n ih =>
    have hnext (i : Bool) (w : Word) (hw : wl w ≤ n) :
        ρ w (gen ρ i x) ∈ s := by
      rw [gen, ← Equiv.Perm.mul_apply, ← map_mul]
      apply hs
      exact (wl_mul_le ..).trans (by rw [wl_of]; omega)
    let u := gen ρ false x
    let v := gen ρ true x
    let g := score ρ f n
    have hu := ih u (hnext false)
    have hv := ih v (hnext true)
    have ha := exp_factor (p u) t (hp u) ht
    have hb := exp_factor (-p v) t (by rw [abs_neg]; exact hp v) ht
    rw [← sub_eq_add_neg] at hb
    have h₁ := mul_le_mul ha hu (Real.exp_pos _).le ((Real.exp_pos _).le.trans ha)
    have h₂ := mul_le_mul hb hv (Real.exp_pos _).le ((Real.exp_pos _).le.trans hb)
    let a := p u - 2*t^2
    let b := -p v - 2*t^2
    have he : (score ρ f (n+1)).val x = ((a + g.val u) + (b + g.val v))/2 := by
      rw [score]
      change f.val x + (P ρ g).val x = _
      rw [P_val, hf]
      unfold a b u v
      ring
    rw [he]
    calc
      _ ≤ (Real.exp (a+g.val u) + Real.exp (b+g.val v))/2 := exp_midpoint _ _
      _ ≤ ((1+p u)*(∑ y ∈ s, K ρ p n u y) + (1-p v)*(∑ y ∈ s, K ρ p n v y))/2 := by
        rw [Real.exp_add, Real.exp_add]
        exact div_le_div_of_nonneg_right (add_le_add h₁ h₂) (by norm_num)
      _ = ∑ y ∈ s, K ρ p (n+1) x y := by
        rw [Finset.mul_sum, Finset.mul_sum, ← sum_half]
        rfl

private theorem sublinear_log (d : ℕ) (c : ℝ)
    (h : ∀ n : ℕ, (n:ℝ) * c ≤ (d:ℝ) * Real.log ((n:ℝ)+2)) : c ≤ 0 := by
  by_contra! hc
  obtain ⟨m, hm⟩ := exists_nat_gt (4*(d:ℝ)/c + 2)
  have hn : (2:ℝ) ≤ m := by
    have : 0 ≤ 4*(d:ℝ)/c := by positivity
    linarith
  have hmc : 4*(d:ℝ) < m*c :=
    (div_lt_iff₀ hc).mp (by linarith : 4*(d:ℝ)/c < m)
  have hlog : Real.log ((m:ℝ)^2+2) ≤ 4*(m:ℝ) := by
    calc
      _ ≤ Real.log (((m:ℝ)+2)^2) := Real.log_le_log (by positivity) (by nlinarith)
      _ ≤ _ := by
        rw [Real.log_pow]
        push_cast
        linarith [Real.log_le_self (show 0 ≤ (m:ℝ)+2 by positivity)]
  have hmain := h (m^2)
  push_cast at hmain
  have hi := hmain.trans (mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ (d:ℝ)))
  linarith [mul_lt_mul_of_pos_left hmc (show (0:ℝ) < m by linarith)]

theorem reward_nonpos {ρ : Action} (m : State ρ) (ha : PolyAction ρ)
    (f : Vec) (p : Point → ℝ) (t : ℝ) (hp : ∀ x, |p x| ≤ |t|) (ht : |t| ≤ 1/2)
    (hf : ∀ x, f.val x = (p (gen ρ false x) - p (gen ρ true x))/2 - 2*t^2) :
    m.eval f ≤ 0 := by
  obtain ⟨d, hd⟩ := ha
  apply sublinear_log d
  intro n
  rw [← score_eval]
  refine (m.mono _ (const ((d:ℝ) * Real.log ((n:ℝ)+2))) ?_).trans_eq (m.norm _)
  intro x
  obtain ⟨s, hcard, hs⟩ := (hd n).2 x
  have ht' (y : Point) : |p y| ≤ 1/2 := (hp y).trans ht
  change (score ρ f n).val x ≤ (d:ℝ) * Real.log ((n:ℝ)+2)
  rw [← Real.log_pow, Real.le_log_iff_exp_le (by positivity)]
  calc
    _ ≤ ∑ y ∈ s, K ρ p n x y := score_row ρ f p t hp ht hf n x s hs
    _ ≤ ∑ _ ∈ s, (1:ℝ) := Finset.sum_le_sum fun y _ => K_le ρ p ht' n x y
    _ = (s.card:ℝ) := by simp
    _ ≤ _ := by exact_mod_cast hcard

end IET35.Sparse

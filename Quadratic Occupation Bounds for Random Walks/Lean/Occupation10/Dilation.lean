import Occupation10.Normalize

/-! A single fixed expansion factor for displacement balls suffices. -/
set_option autoImplicit false
open scoped Classical InnerProductSpace Pointwise
noncomputable section
namespace Occupation10
variable {G : Type} [Group G] {S : Finset G}

/-- The radii to be compared may shrink along with the residual. -/
def Dilation (S : Finset G) : Prop :=
  ∃ (L : ℕ) (c δ : ℝ), 2 ≤ L ∧ 0 < c ∧ c ≤ 1 ∧ 0 < δ ∧
    ∀ (v : G →₀ ℝ) (b : ℝ), ‖v‖ = 1 → 0 < b → b ≤ c →
      0 < energy S v → energy S v ≤ δ * b^2 →
      defect S v * b^2 ≤ c^2 * (energy S v)^2 →
      2 * (L : ℝ)^2 * (dball v (b / L)).card ≤ (dball v b).card

theorem power_subset_dball {v : G →₀ ℝ} (hv : v ≠ 0) {b t : ℝ} (hb : b ≤ ‖v‖)
    (n : ℕ) (h : (n : ℝ) * t ≤ b) : (dball v t)^n ⊆ dball v b := by
  suffices ∀ x ∈ (dball v t)^n, ‖rho x v - v‖ ≤ (n : ℝ)*t from
    fun _ hx => (mem_dball hb hv).mpr ((this _ hx).trans h)
  clear h
  induction n with
  | zero =>
    intro x hx
    rw [pow_zero, Finset.mem_one] at hx
    simp [hx]
  | succ n ih =>
    intro x hx
    rw [pow_succ] at hx
    obtain ⟨a,ha,d,hd,rfl⟩ := Finset.mem_mul.mp hx
    rw [Nat.cast_succ, add_mul, one_mul]
    exact (disp_mul_le v a d).trans (add_le_add (ih a ha) (dball_disp hd))

theorem wide_dilation (hS : Marks S) (hw : Wide G) : Dilation S := by
  obtain ⟨k,hk,T,h⟩ := hw 8
  obtain ⟨C,hC,hh⟩ := disp_bound hS T
  let L := 2*k
  have hL : 2 ≤ L := by unfold L; omega
  have hp : (0:ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hc : 0 < C := by linarith
  refine ⟨L, 1, 1 / (C * (L:ℝ)^2), hL, one_pos, le_rfl, by positivity, ?_⟩
  intro v b hv hb hb1 _ he _
  have ht : b/L ≤ ‖v‖ := by
    rw [hv]
    exact (div_le_iff₀ hp).mpr (by
      rw [one_mul]
      exact hb1.trans (by exact_mod_cast (by omega : 1 ≤ L)))
  have hz : v ≠ 0 := norm_pos_iff.mp (by rw [hv]; norm_num)
  have hin : T ⊆ dball v (b / L) := by
    intro x hx
    apply (mem_dball ht hz).mpr
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    calc
      _ ≤ C * energy S v := hh v x hx
      _ ≤ C * (1 / (C*(L:ℝ)^2) * b^2) := mul_le_mul_of_nonneg_left he hc.le
      _ = _ := by field_simp
  have hsym : ∀ x ∈ dball v (b / L), x⁻¹ ∈ dball v (b / L) := by
    intro x hx
    rw [mem_dball ht hz, disp_inv]
    exact dball_disp hx
  have hone : 1 ∈ dball v (b / L) := by
    rw [mem_dball ht hz, disp_one]
    positivity
  have hsub : (dball v (b/L))^k ⊆ dball v b := by
    apply power_subset_dball hz (by rwa [hv])
    calc
      _ ≤ (L:ℝ) * (b / L) := by
        gcongr
        exact_mod_cast (by omega : k ≤ L)
      _ = b := mul_div_cancel₀ _ hp.ne'
  have hcard := (h _ hone hsym hin).trans (Finset.card_le_card hsub)
  have hr : 8 * (k:ℝ)^2 * (dball v (b / L)).card ≤ (dball v b).card := by
    exact_mod_cast hcard
  have heq : 2 * (L:ℝ)^2 = 8 * (k:ℝ)^2 := by unfold L; push_cast; ring
  rwa [heq]

/-- Uniform control of a finite number of consecutive scales. -/
theorem dilate_many {v : G →₀ ℝ} {L : ℝ} (hL : 1 ≤ L)
    {b z : ℝ} (hb : 0 < b) (n : ℕ) (hz : z ≤ b / L^n)
    (h : ∀ r : ℝ, z ≤ r → r ≤ b →
      2 * L^2 * (dball v (r/L)).card ≤ (dball v r).card) :
    (2 * L^2)^n * (dball v (b / L^n)).card ≤ (dball v b).card := by
  have hp : 0 < L := by linarith
  induction n with
  | zero => simp
  | succ n ih =>
    have hr : b / L^n ≤ b := div_le_self hb.le (one_le_pow₀ hL)
    have hz' : z ≤ b / L^n := by
      rw [pow_succ, ← div_div] at hz
      exact hz.trans (div_le_self (by positivity) hL)
    rw [pow_succ (2*L^2) n, pow_succ L n, ← div_div, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (h _ hz' hr) (by positivity)).trans (ih hz')


theorem dball_scales {L c δ : ℝ} (hL : 1 ≤ L) (hc : 0 < c) (hc1 : c ≤ 1) (hδ : 0 < δ)
    (hd : ∀ (v : G →₀ ℝ) (b : ℝ), ‖v‖ = 1 → 0 < b → b ≤ c →
      0 < energy S v → energy S v ≤ δ * b^2 →
      defect S v * b^2 ≤ c^2 * (energy S v)^2 →
      2 * L^2 * (dball v (b / L)).card ≤ (dball v b).card)
    (n : ℕ) {v : G →₀ ℝ} (hv : ∀ x, 0 ≤ v x) (hv1 : ‖v‖ = 1)
    {E : ℝ} (he : 0 < energy S v) (heE : energy S v ≤ E) (hE : E ≤ δ*c^2/(L^n)^2)
    (hdef : defect S v ≤ E * energy S v) :
    ∃ t : ℝ, 0 < t ∧ t^2 * E * (L^n)^2 = c^2 * energy S v ∧
      (2 * L^2)^n * (dball v t).card ≤ 2 * (total v)^2 := by
  have hp : 0 < E := he.trans_le heE
  have hl : 0 < L := lt_of_lt_of_le one_pos hL
  let b := c * Real.sqrt (energy S v / E)
  have hb : 0 < b := by unfold b; positivity
  have hb2 : b^2 * E = c^2 * energy S v := by
    unfold b
    rw [mul_pow, Real.sq_sqrt (by positivity), mul_assoc, div_mul_cancel₀ _ hp.ne']
  have hbc : b ≤ c := by
    apply (sq_le_sq₀ hb.le hc.le).mp
    exact le_of_mul_le_mul_right (hb2.le.trans (mul_le_mul_of_nonneg_left heE (sq_nonneg _))) hp
  let t := b / L^n
  have ht : 0 < t := by unfold t; positivity
  have ht2 : t^2 * E * (L^n)^2 = c^2 * energy S v := by
    rw [← hb2]
    unfold t
    rw [div_pow, mul_right_comm, div_mul_cancel₀ _ (by positivity)]
  have het : energy S v ≤ δ * t^2 := by
    have h1 := (le_div_iff₀ (by positivity : 0 < (L^n)^2)).mp hE
    apply le_of_mul_le_mul_left _ (show 0 < c^2 by positivity)
    linarith only [ht2, mul_le_mul_of_nonneg_left h1 (sq_nonneg t)]
  refine ⟨t, ht, ht2, ?_⟩
  have hbound := dball_card hv (show b ≤ ‖v‖ by rw [hv1]; exact hbc.trans hc1)
  rw [hv1, one_pow, mul_one] at hbound
  apply le_trans _ hbound
  apply dilate_many hL hb n (le_refl t)
  intro r hr hrb
  have hrp := ht.trans_le hr
  refine hd v r hv1 hrp (hrb.trans hbc) he (het.trans ?_) ?_
  · gcongr
  calc
    _ ≤ (E * energy S v) * b^2 :=
      mul_le_mul hdef (pow_le_pow_left₀ hrp.le hrb _) (sq_nonneg _) (by positivity)
    _ = c^2 * (energy S v)^2 := by linarith only [congrArg (· * energy S v) hb2]

end Occupation10

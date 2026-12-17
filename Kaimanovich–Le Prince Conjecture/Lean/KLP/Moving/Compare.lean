import KLP.Moving.Integral

/-! Shift estimate for the lift, before the Schwartz average. -/
open KLP.Haar KLP.Exterior KLP.Shell KLP.Kernel KLP.Prefix KLP.Sampling KLP.Spectral
open MeasureTheory Set
open scoped KLP.Haar.Borel
set_option autoImplicit false
noncomputable section
namespace KLP.Moving

variable {Γ : Subgroup (G 7)} [DiscreteTopology Γ] [CompactSpace (Z Γ)]
    {A : Cutoffs Γ} {V : Buffer A} {R L : ℝ} {w : Walk Γ R L} {τ : P →* ℂ}
    (hτ : Continuous τ) (hu : ∀ p, ‖τ p‖ = 1)
    {n N : ℕ} {S : Finset (G 7)} {m : Mask} {F : C(Z Γ, ℂ)}
    {i : Fin 7} (hi : i ≠ 0) {high : Bool} {B : Cell} {Q b r H ρ : ℝ}

structure Fit (V : Buffer A) (w : Walk Γ R L) (F : C(Z Γ,ℂ))
    (H b ρ : ℝ) (N : ℕ) : Prop where
  fixed : Fixed V b
  one : 1 ≤ R
  le : 7*R ≤ b
  reg : 0 ≤ ρ
  terminal : ∃ t β C, Terminal F t β C H ∧
    C*t + 10*b ≤ ρ ∧ C*t + 4*b ≤ N*b ∧ 0 ≤ C*t

structure Pass (w : Walk Γ R L) (S : Finset (G 7)) (m : Mask)
    (i : Fin 7) (B : Cell) (high : Bool) (Q b r ρ : ℝ) : Prop where
  ready : ∀ g ∈ S, Ready w i B g (m g) r b ρ Q
  far : ∀ g ∈ S, high = true → ∀ k, m g k ≠ 0 →
    height (tOut g k) 0 - height (tOut g k) i + 200*b + ρ ≤ Q

variable (ht : Fit V w F H b ρ N) (h : Pass w S m i B high Q b r ρ)

include hτ hu ht h


theorem compare_row (s : ℝ) {g : G 7} (hg : g ∈ S) (x : G 7) :
    ‖row A m F τ g (x*stepRoot hi Q s) (endPoint g (x*stepRoot hi Q s)) -
      row A m F τ g x (fun p => model hi high g x p Q s)‖ ≤
    Real.exp (-b) * loss N s *
      ((∫ p, Ready.price V R r B (fun z => ‖F z‖) g (x*stepRoot hi Q s) p ∂rightP 7) +
        H * ∫ p, Ready.price V R r B (fun _ => 1) g x p ∂rightP 7) := by
  have h₁ := int_leg A hτ m F g (x*stepRoot hi Q s) (cont_end g (x*stepRoot hi Q s))
  have h₂ := int_leg A hτ m F g x (continuous_model hi high Q s g x)
  have h₃ := int_price V (R := R) r B F.continuous.norm g (x*stepRoot hi Q s)
  have h₄ := int_price V (R := R) r B (continuous_const (y := (1:ℝ))) g x
  rw [row,row,← integral_sub h₁ h₂, ← integral_const_mul H,
    ← integral_add h₃ (h₄.const_mul H),← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono (h₁.sub h₂).norm ((h₃.add (h₄.const_mul H)).const_mul _) fun p => ?_)
  simp only [leg,←mul_sub,norm_mul,hu,one_mul]
  obtain ⟨t,β,C,hF,hC,hN,h₀⟩ := ht.terminal
  exact (h.ready _ hg).point hi ht.fixed ht.one ht.le ht.reg hF (h.far _ hg) hC hN h₀ s x p


theorem compare_chart (n : ℕ) (hS : ∀ g ∈ S, g ∈ Γ) (s : ℝ) (x : G 7) :
    ‖(piece A w hτ n S m F).val (x*stepRoot hi Q s) -
      approx A w n S m F hi high Q s τ x‖ ≤
    Real.exp (-b) * loss N s *
      (‖(major V w n S r B F.continuous.norm).val (x*stepRoot hi Q s)‖ +
        H * ‖(major V w n S r B (continuous_const (y := (1:ℝ)))).val x‖) := by
  rw [piece_row _ _ _ _ _ _ _ hS, approx, ← Finset.sum_sub_distrib,
    major_formula _ _ _ _ _ _ _ (fun _ => norm_nonneg _),
    major_formula _ _ _ _ _ _ _ (fun _ => zero_le_one),
    Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun g hg => ?_)
  rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (w.coeff_nonneg _ _)]
  refine (mul_le_mul_of_nonneg_left (compare_row hτ hu hi ht h s hg x)
    (w.coeff_nonneg _ _)).trans_eq ?_
  ring

theorem compare_map (n : ℕ) (hS : ∀ g ∈ S, g ∈ Γ) (s : ℝ) (z : Z Γ) :
    ‖(piece A w hτ n S m F).map (zAct z (stepRoot hi Q s)) -
      period Γ (approx A w n S m F hi high Q s τ) z‖ ≤
    Real.exp (-b) * loss N s *
      (‖(major V w n S r B F.continuous.norm).map (zAct z (stepRoot hi Q s))‖ +
        H * ‖(major V w n S r B (continuous_const (y := (1:ℝ)))).map z‖) :=
  compare_period _ _ _ (approx_supp _ _ _ _ _ _ _ _ _ _) _
    (compare_chart hτ hu hi ht h n hS s) z

end KLP.Moving

import KLP.Telescope.Terms
import KLP.Telescope.Partition
import KLP.Telescope.Batch
import KLP.Telescope.Piece

/-! The two analytic hypotheses for the stopped telescope and their
application to the moving masks. -/
open KLP.Haar KLP.Exterior KLP.Shell KLP.Prefix KLP.Moving KLP.Renewal
open scoped KLP.Haar.Borel
set_option autoImplicit false
noncomputable section
namespace KLP.Telescope

variable {Γ : Subgroup (G 7)} [DiscreteTopology Γ] [CompactSpace (Z Γ)]
    {R L : ℝ} (A : Cutoffs Γ) (w : Walk Γ R L) {τ : P →* ℂ} (hτ : Continuous τ)

def NearBound (N : ℕ) (M Y D : ℝ) : Prop :=
  ∀ (n p : ℕ), 1 ≤ n → n < N → 1 ≤ p →
    ∀ (J : Finset Cell) (b : Cell → Mask),
    (∀ B ∈ J, Prefix.Supported (w.products n) R (D*p) 0 1 B (b B)) →
    ∀ F : C(Z Γ,ℂ), ∑ B ∈ J, ‖run A w hτ n (b B) F‖^2 ≤
      (Y^p * M * decay n * ‖asL2 Γ F‖)^2

def EdgeBound (N : ℕ) (M β C ε δ D₀ : ℝ) (C₁ P₀ : ℕ) (D Λ : ℝ) : Prop :=
  ∀ (n p : ℕ), P₀ ≤ p → C₁*p ≤ n → n < N →
    ∀ (J : Finset Cell) (b : Cell → Mask) (q : ℝ) (i : Dir),
    (0 ≤ q ∨ q ≤ -D₀) → Boundary w n p J b D Λ δ q i →
    ∀ (F : C(Z Γ,ℂ)) (H : ℝ), Terminal F (R*p) β C H →
    ∑ B ∈ J, ‖project Γ R B (run A w hτ n (b B) F)‖^2 ≤
      (Real.exp (-ε*R*p) * M * decay n * H)^2

variable {A w hτ} {N n p C₁ P₀ : ℕ} {M Y D β C ε δ D₀ : ℝ}
    {J : Finset Cell} {F : C(Z Γ, ℂ)}

theorem near_bound (hb : NearBound A w hτ N M Y (3*D))
    (hY : 0 ≤ Y) (hM : 0 ≤ M) (hD : 0 < D)
    (hn : 1 ≤ n) (hnN : n < N) (hp : 1 ≤ p) (J : Finset Cell) (F : C(Z Γ, ℂ)) :
    ‖batch R J (fun B => run A w hτ n (near R D p B) F)‖ ≤
      Y^p * M * decay n * ‖asL2 Γ F‖ := by
  have := decay_nonneg n
  exact batch_le (by positivity)
    (hb n p hn hnN hp J _ (fun B _ => near_supported' hp hD _ B) F)

theorem discrepancy_bound (Q : Net D δ)
    (hb : EdgeBound A w hτ N M β C ε δ D₀ C₁ P₀ (3*D) (12+4*Q.lipCost))
    (hR : 1 ≤ R) (hD : 112 ≤ D) (hD₀ : 4*D₀ ≤ D) (hM : 0 ≤ M)
    (hp : 2 ≤ p) (hP : P₀ ≤ p) (hn : C₁*p ≤ n+1) (hnN : n+1 < N)
    (J : Finset Cell) {H : ℝ} (ht : Terminal F (R*p) β C H) :
    ‖batch R J (fun B => run A w hτ (n+1) (discrepancy w n p D B) F)‖ ≤
      Q.Q.card * (Real.exp (-ε*R*p) * M * decay (n+1) * H) := by
  have he (B : Cell) : run A w hτ (n+1) (discrepancy w n p D B) F =
      ∑ q ∈ Q.Q, run A w hτ (n+1) (Q.localize w n p q B) F :=
    run_mask_sum A w hτ Q.Q _ _ _ F fun _ hg => Q.localize_sum w hp hD B hg
  simp only [he]
  rw [batch_sum R J Q.Q (fun q B => run A w hτ (n+1) (Q.localize w n p q B) F),
    ← nsmul_eq_mul, ← Finset.sum_const]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q hq => ?_)
  obtain ⟨i,hi⟩ := Q.direction hD₀ hq
  have := ht.nonneg
  have := decay_nonneg (n+1)
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [batch_norm_sq]
  exact hb _ _ hP hn hnN J _ _ i hi (Q.boundary w hR hp hD J q i) _ H ht

end KLP.Telescope

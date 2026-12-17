import KLP.Telescope.Estimates
import KLP.Telescope.Transfer

/-! Exact stopped telescope in the quotient Hilbert space. -/
open KLP.Haar KLP.Exterior KLP.Kernel KLP.Shell KLP.Prefix KLP.Moving KLP.Renewal
open scoped KLP.Haar.Borel
set_option autoImplicit false
noncomputable section
namespace KLP.Telescope

variable {Γ : Subgroup (G 7)} [DiscreteTopology Γ] [CompactSpace (Z Γ)]
    {R L : ℝ} (A : Cutoffs Γ) (w : Walk Γ R L) {τ : P →* ℂ} (hτ : Continuous τ)

def window (D : ℝ) (J : Finset Cell) (j p : ℕ) (f : C(Z Γ,ℂ)) : ZL2 Γ :=
  batch R J (fun B => run A w hτ (j-p) (near R D p B) f)

variable {j p : ℕ} {D : ℝ}

theorem window_sub (D : ℝ) (J : Finset Cell) (j p : ℕ) (f g : C(Z Γ,ℂ)) :
    window A w hτ D J j p (f-g) = window A w hτ D J j p f - window A w hτ D J j p g := by
  unfold window
  rw [← batch_sub]
  exact batch_congr fun _ _ => run_sub _ _ _ _ _ _ _

theorem window_boundary (D : ℝ) (J : Finset Cell) (hp : 1 ≤ p) (hj : p ≤ j)
    (g : C(Z Γ,ℂ)) :
    window A w hτ D J j p (advance A w hτ g) - window A w hτ D J j (p-1) g =
      batch R J (fun B => run A w hτ (j-p+1) (discrepancy w (j-p) p D B) g) := by
  unfold window
  rw [← batch_sub]
  refine batch_congr fun B _ => ?_
  rw [run_post,show j-(p-1) = j-p+1 by omega,← run_mask_sub]
  rfl

theorem window_step (D : ℝ) (J : Finset Cell) (hp : 1 ≤ p) (hj : p ≤ j)
    (f g : C(Z Γ,ℂ)) :
    window A w hτ D J j p f - window A w hτ D J j (p-1) g =
      batch R J (fun B => run A w hτ (j-p+1) (discrepancy w (j-p) p D B) g) -
      window A w hτ D J j p (advance A w hτ g - f) := by
  rw [← window_boundary A w hτ D J hp hj,window_sub]
  abel

theorem window_full (hD : 0 < D) (hp : 1 ≤ p) (hn : 1 ≤ j-p)
    (hc : 28*((j-p:ℕ):ℝ) ≤ D*p/2)
    {J : Finset Cell} (hJ : ∀ B ∈ J, ‖label B‖ ≤ D*p/2)
    (f : C(Z Γ,ℂ)) :
    window A w hτ D J j p f =
      batch R J (fun _ => ((walkAmp A w hτ).op.toLinearMap ^ (j-p)) (asL2 Γ f)) :=
  batch_congr fun _ hB => run_full A w hτ hn _ f fun _ hg =>
    near_full w hp hD (hJ _ hB) hc hg

variable {A w hτ} {s : Splitting ℂ (ZL2 Γ)} {C η β u : ℝ} {l : ℕ}

theorem Terms.window_recover (t : Terms s R C β η u) (hC : 1 ≤ C)
    (hT : s.T = (walkAmp A w hτ).op.toLinearMap)
    (hη : 0 < η) (hD : 0 < D) (hp : 2 ≤ p) (hn : 1 ≤ j-p)
    (hc : 28*((j-p:ℕ):ℝ) ≤ D*p/2)
    {J : Finset Cell} (hJ : ∀ B ∈ J, ‖label B‖ ≤ D*p/2)
    {f : C(Z Γ,ℂ)} (hf : Represents s p l f) :
    ‖batch R J (fun _ => s.G j (s.F l))‖ ≤ ‖window A w hτ D J j p f‖ +
      (C+1)^j * Real.exp (-η*R*(((p-1:ℕ):ℝ)+l)) := by
  have hw := window_full A w hτ hD (by omega : 1 ≤ p) hn hc hJ f
  rw [← hT] at hw
  refine (norm_le_norm_add_norm_sub' _ (window A w hτ D J j p f)).trans (add_le_add le_rfl ?_)
  rw [hw,← batch_sub]
  exact (batch_const_le R J _).trans (t.recover hC w.R_pos hη hp (by omega) hf)

theorem split_cells {f : ZL2 Γ} {D b e : ℝ} (h : 0 ≤ b+e)
    (hn : ∀ J : Finset Cell, (∀ B ∈ J, ‖label B‖ ≤ D) → ‖batch R J (fun _ => f)‖ ≤ b)
    (hf : ∀ J : Finset Cell, (∀ B ∈ J, D < ‖label B‖) → ‖batch R J (fun _ => f)‖ ≤ e) :
    ‖f‖ ≤ b+e := by
  refine le_of_batch_const_le (R:=R) h fun J => ?_
  let S := J.filter fun B => ‖label B‖ ≤ D
  let U := J.filter fun B => ¬ ‖label B‖ ≤ D
  have he : batch R J (fun _ => f) = batch R S (fun _ => f) + batch R U (fun _ => f) :=
    (Finset.sum_filter_add_sum_filter_not J (fun B => ‖label B‖ ≤ D)
      (fun B => project Γ R B f)).symm
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add
    (hn S fun _ hB => (Finset.mem_filter.mp hB).2)
    (hf U fun _ hB => not_le.mp (Finset.mem_filter.mp hB).2))

end KLP.Telescope

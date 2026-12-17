import KLP.Telescope.Split
import KLP.Kernel.Walk

/-! Algebra of masked prefix operators on continuous representatives. -/
open KLP.Haar KLP.Exterior KLP.Shell KLP.Prefix KLP.Kernel MeasureTheory
open scoped KLP.Haar.Borel
set_option autoImplicit false
noncomputable section
namespace KLP.Telescope

variable {Γ : Subgroup (G 7)} [DiscreteTopology Γ] [CompactSpace (Z Γ)]
    {R L : ℝ} (A : Cutoffs Γ) (w : Walk Γ R L) {τ : P →* ℂ} (hτ : Continuous τ)

private theorem chart_cases (z : Z Γ) :
    (∃ k : K, ∃ u : P, ∀ X : Chart A, X.map z = X.val (k.val * u.val)) ∨
      (∀ X : Chart A, X.map z = 0) := by
  by_cases h : ∃ x, invProj Γ x = z ∧ pPart x ∈ A.U
  · obtain ⟨x,rfl,hx⟩ := h
    exact Or.inl ⟨kPart x,pPart x,fun X => by rw [factor,X.map_eval hx]⟩
  exact Or.inr fun X => period_eq_zero Γ fun x hx =>
    Classical.byContradiction fun hn => h ⟨x,hx,X.supp hn⟩

theorem chart_sub (X Y Z : Chart A)
    (h : ∀ (k : K) (u : P), X.val (k.val*u.val) =
      Y.val (k.val*u.val) - Z.val (k.val*u.val)) :
    X.vector = Y.vector - Z.vector := by
  rw [Chart.vector,Chart.vector,Chart.vector,← map_sub]
  apply congrArg (asL2 Γ)
  ext z
  rw [ContinuousMap.sub_apply]
  rcases chart_cases A z with ⟨k,u,he⟩ | he
  · rw [he,he,he,h]
  rw [he,he,he,sub_zero]

theorem chart_sum {ι : Type*} (S : Finset ι) (X : Chart A) (Y : ι → Chart A)
    (h : ∀ (k : K) (u : P), X.val (k.val*u.val) =
      ∑ i ∈ S, (Y i).val (k.val*u.val)) :
    X.vector = ∑ i ∈ S, (Y i).vector := by
  simp only [Chart.vector,← map_sum]
  apply congrArg (asL2 Γ)
  ext z
  rw [ContinuousMap.sum_apply]
  rcases chart_cases A z with ⟨k,u,he⟩ | he
  · simp only [he,h]
  simp only [he,Finset.sum_const_zero]

include hτ in
theorem I_sub (F H : C(Z Γ, ℂ)) (k : K) :
    A.I τ (F-H : C(Z Γ, ℂ)) k = A.I τ F k - A.I τ H k := by
  have hi (f : C(Z Γ, ℂ)) :
      Integrable (fun p : P => A.returnTerm τ f (k.val * p.val)) (rightP 7) :=
    (continuous_fibre (A.continuous_returnTerm hτ f.continuous) k).integrable_of_hasCompactSupport
      (compact_fibre (A.compact_returnTerm τ f) k)
  rw [Cutoffs.I,Cutoffs.I,Cutoffs.I,← mul_sub,← integral_sub (hi F) (hi H)]
  refine congrArg (_ * ·) (integral_congr_ae (.of_forall fun p => ?_))
  simp only [Cutoffs.returnTerm,ContinuousMap.sub_apply,mul_sub]

def advance (F : C(Z Γ, ℂ)) : C(Z Γ, ℂ) :=
  ⟨A.T τ w.S w.p F,A.continuous_T hτ _ _ F.continuous⟩

theorem advance_asL2 (F : C(Z Γ, ℂ)) :
    asL2 Γ (advance A w hτ F) = (walkAmp A w hτ).op (asL2 Γ F) :=
  (walk_op_eq_T A w hτ F).symm

def run (n : ℕ) (b : Mask) (F : C(Z Γ, ℂ)) :=
  (piece A w hτ n (w.products n) b F).vector

theorem run_sub (n : ℕ) (b : Mask) (F H : C(Z Γ, ℂ)) :
    run A w hτ n b (F-H) = run A w hτ n b F - run A w hτ n b H := by
  unfold run
  refine chart_sub A _ _ _ fun k u => ?_
  simp only [piece_formula,I_sub A hτ,mul_sub,Finset.sum_sub_distrib]

theorem run_mask_sub (n : ℕ) (b c : Mask) (F : C(Z Γ, ℂ)) :
    run A w hτ n (b-c) F = run A w hτ n b F - run A w hτ n c F := by
  unfold run
  refine chart_sub A _ _ _ fun k u => ?_
  simp only [piece_formula,Pi.sub_apply,ContinuousMap.sub_apply,Complex.ofReal_sub,
    sub_mul,mul_sub,Finset.sum_sub_distrib]

theorem run_mask_sum {ι : Type*} (S : Finset ι) (n : ℕ) (b : Mask) (c : ι → Mask)
    (F : C(Z Γ, ℂ)) (h : ∀ g ∈ w.products n, ∀ k, b g k = ∑ i ∈ S, c i g k) :
    run A w hτ n b F = ∑ i ∈ S, run A w hτ n (c i) F := by
  unfold run
  refine chart_sum A _ _ _ fun k u => ?_
  simp only [piece_formula,Finset.mul_sum]
  rw [Finset.sum_comm (s := S)]
  refine Finset.sum_congr rfl fun g hg => ?_
  rw [h g hg k, Complex.ofReal_sum, Finset.sum_mul,Finset.mul_sum,Finset.mul_sum]

theorem run_post (n : ℕ) (b : Mask) (F : C(Z Γ, ℂ)) :
    run A w hτ n b (advance A w hτ F) = run A w hτ (n+1) (post w n b) F := by
  unfold run
  rw [Chart.vector,Chart.vector]
  apply congrArg (asL2 Γ)
  apply ContinuousMap.coe_injective
  rw [piece_map,piece_map]
  apply congrArg (A.J τ)
  funext k
  have hi : A.I τ (advance A w hτ F) = tiltedTransfer τ w.S w.p (A.I τ F) := A.I_J τ _
  rw [masked,masked,hi]
  exact (post_transfer w n b k τ (A.I τ F)).symm

theorem run_full {n : ℕ} (hn : 1 ≤ n) (b : Mask) (F : C(Z Γ, ℂ))
    (h : ∀ g ∈ w.products n, ∀ k, b g k = 1) :
    run A w hτ n b F = ((walkAmp A w hτ).op.toLinearMap ^ n) (asL2 Γ F) := by
  have hi (m : ℕ) :
      ((walkAmp A w hτ).op.toLinearMap ^ m) (asL2 Γ F) =
        asL2 Γ ((advance A w hτ)^[m] F) := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ',mul_apply_eq_comp,ih,Function.iterate_succ_apply',advance_asL2]
      rfl
  rw [hi,run,Chart.vector]
  apply congrArg (asL2 Γ)
  apply ContinuousMap.coe_injective
  rw [piece_map]
  have hi' (m : ℕ) : ⇑((advance A w hτ)^[m] F) = (A.T τ w.S w.p)^[m] F := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      exact congrArg (A.T τ w.S w.p) ih
  rw [hi']
  obtain _|m := n
  · omega
  rw [Function.iterate_succ_apply]
  change _ = (A.T τ w.S w.p)^[m] (A.J τ (tiltedTransfer τ w.S w.p (A.I τ F)))
  rw [A.iterate_T_J,← Function.iterate_succ_apply]
  apply congrArg (A.J τ)
  funext k
  rw [w.tilted_power,Walk.avg,masked]
  refine Finset.sum_congr rfl fun g hg => ?_
  rw [h g hg k, Complex.ofReal_one, one_mul, Complex.real_smul]

end KLP.Telescope

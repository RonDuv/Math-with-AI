import KLP.Energy.LocalizedGroup
import KLP.Sampling.Estimate

/-! Application to the exact inverse triangular coordinate. -/
open KLP.Haar KLP.Exterior KLP.Renewal KLP.Sampling MeasureTheory Metric
open scoped KLP.Haar.Borel QuotientGroup
set_option autoImplicit false
noncomputable section
namespace KLP.Shell.Walk

variable {Γ : Subgroup (G 7)} [DiscreteTopology Γ] [CompactSpace (G 7 ⧸ Γ)]
    {R L C c B a T M b ε : ℝ} {w : Walk Γ R L} {N n : ℕ}

theorem IH.sample_bound (ih : w.IH a M N) (h : w.Controls C c B a)
    (hM : 1 ≤ M) (hpos : 0 < n) (hn : n < N) (s : ℕ) (hs : 704*T ≤ R*s)
    {S : Finset (G 7)} (hS : S ⊆ w.products n) (x : K) (f : NCoords 7 → ℝ)
    (hb : 0 ≤ b) (hT : 0 ≤ T) (hε : 0 ≤ ε)
    (hc : Continuous f) (hf : ∀ y, 0 ≤ f y)
    (hd : ∀ g ∈ S, dIn g x ≤ b)
    (hr : ∀ g ∈ S, Regular (kappa g) (b + T + Real.log 48))
    (he : ∀ g ∈ S, ∀ y : NCoords 7, ‖y - inverseCoord g x‖ ≤ Real.exp (-T-meshCost*(1+b)) →
        f (inverseCoord g x) ≤ f y + ε) :
    ∑ g ∈ S, w.square n g * f (inverseCoord g x) ≤
      (cost C c a * (L^6)⁻¹ * (M * decay n)^2) *
        (Real.exp (21*meshCost*(1+b)) * ballCost C B s *
          (∫ y in closedBall (0 : NCoords 7) (2*Real.exp b), f y) + ε) := by
  classical
  have ht := (Finset.sum_le_sum_of_subset_of_nonneg hS
    (fun g _ _ => w.square_nonneg n g)).trans (ih.total h hM hpos hn)
  refine (sample S x (w.square n) f hb hT hε hc hf (fun g _ => w.square_nonneg _ _)
    ht hd hr (fun y => ih.local_group h hM hpos hn s hs
      (Finset.Subset.trans (Finset.filter_subset _ _) hS) y
      (fun g hg => (Finset.mem_filter.mp hg).2)) he).trans_eq ?_
  ring

end KLP.Shell.Walk

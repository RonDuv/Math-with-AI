import KLP.Moving.Buffer
import KLP.Moving.Continuity
import KLP.Moving.Small

/-! Uniform estimates on fixed compact supports. -/
open KLP.Haar KLP.Exterior KLP.Shell KLP.Kernel KLP.Prefix KLP.Sampling Set Filter
open scoped KLP.Haar.Borel
set_option autoImplicit false
noncomputable section
namespace KLP.Moving

variable {Γ : Subgroup (G 7)} [DiscreteTopology Γ] [CompactSpace (Z Γ)]
    {A : Cutoffs Γ} (V : Buffer A)

def Buffer.U := tsupport V.χ.val

def Buffer.W := pPart '' tsupport V.ξ.val

theorem Buffer.compact_U : IsCompact V.U := V.χ.compact

theorem Buffer.compact_W : IsCompact V.W :=
  V.ξ.compact.image (continuous_pPart _)

theorem Buffer.src_one {x : G 7} (h : pPart x ∈ tsupport A.χ) :
    1 ≤ V.χ.val (pPart x) := V.src x h x (by simpa using V.pos.le)

theorem Buffer.tgt_one {x : G 7} (h : x ∈ tsupport A.ξ) :
    1 ≤ V.ξ.val x := V.tgt x h x (by simpa using V.pos.le)

theorem Buffer.mem_U {u : P} (h : 1 ≤ V.χ.val u) : u ∈ V.U :=
  subset_tsupport _ (ne_of_gt (zero_lt_one.trans_le h))

theorem Buffer.mem_W {x : G 7} (h : 1 ≤ V.ξ.val x) : pPart x ∈ V.W :=
  ⟨x,subset_tsupport _ (ne_of_gt (zero_lt_one.trans_le h)),rfl⟩

structure Fixed (b : ℝ) : Prop extends Large b where
  margin : Real.exp (-170*b) ≤ V.δ
  region : ∀ u ∈ V.U ∪ V.W, u ∈ pRegion b
  ratio : ∀ u ∈ V.U, ∀ i, |logRatio i (weight u)| ≤ b
  src : ∀ x : G 7, pPart x ∈ V.U → ∀ y, pPart y ∈ V.U →
    PairEst (Real.exp b) 1 ‖flat y - flat x‖ (Kernel.source A x) (Kernel.source A y)
  tgt : ∀ x ∈ tsupport V.ξ.val, ∀ y ∈ tsupport V.ξ.val,
    PairEst (Real.exp b) 1 ‖flat y - flat x‖ (A.ξ x : ℂ) (A.ξ y : ℂ)

theorem fixed (hA : RegularCutoffs Γ A) : ∀ᶠ b : ℝ in atTop, Fixed V b := by
  obtain ⟨D,_,hd⟩ := flatLip_complex_pairs (source_lip hA) (compact_pPart_preimage V.compact_U)
  obtain ⟨E,_,he⟩ := flatLip_pairs hA.ξ V.ξ.compact
  obtain ⟨B,_,hb⟩ := compact_bound (V.compact_U.union V.compact_W)
    (continuous_kappa.comp (continuous_subtype_val (p := fun g => g ∈ positive 7)))
  obtain ⟨C,_,hc⟩ := compact_bound V.compact_U (continuous_weight _)
  
  filter_upwards [eventually_ge_atTop 10, eventually_ge_atTop sizeCost,
    eventually_ge_atTop (ratioRate 1), eventually_ge_atTop D, eventually_ge_atTop E,
    eventually_ge_atTop B, eventually_ge_atTop (4*C), eventually_ge_atTop (-Real.log V.δ)]
    with b h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  have hl := Real.add_one_le_exp b
  refine ⟨⟨h₁,h₂,by linarith⟩, ?_, fun u hu => (hb u hu).trans h₆, ?_, ?_, ?_⟩
  · rw [← Real.le_log_iff_exp_le V.pos]
    linarith
  · intro u hu i
    have hw : ‖weight u‖ ≤ C := hc u hu
    refine (abs_sub _ _).trans ?_
    linarith [height_abs_le (weight u) i, height_abs_le (weight u) 0]
  · exact fun x hx y hy => (hd x hx y hy).mono zero_le_one (norm_nonneg _) (by linarith)
  · exact fun x hx y hy => (he x hx y hy).mono zero_le_one (norm_nonneg _) (by linarith)

end KLP.Moving

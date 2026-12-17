import KLP.Sampling.Thicken
import KLP.Haar.Fibres

/-! From a commuting family of diagonal inequalities to a KP Haar integral. -/
open KLP.Haar KLP.Exterior KLP.Shell MeasureTheory Metric Set
open scoped KLP.Haar.Borel
set_option autoImplicit false
noncomputable section
namespace KLP.Sampling

theorem thickened_frame {D : Set (NCoords 7)} (hD : IsCompact D)
    {f : positive 7 → ℝ} (hc : Continuous f) (hk : HasCompactSupport f)
    (hn : ∀ x, 0 ≤ f x) {A : NCoords 7 → ℝ} (ha : Continuous A)
    (h : ∀ v ∈ D, ∀ t ∈ thickness, A v ≤ f (unipotent v * a t)) :
    (∫ v in D, A v) ≤ ∫ p, f p ∂rightP 7 := by
  let w := fun x : Weight 7 × NCoords 7 => f (na 7 x)
  have hw : Continuous w := hc.comp (na 7).continuous
  have hi : Integrable w (chartVolume 7) :=
    hw.integrable_of_hasCompactSupport (hk.comp_homeomorph (na 7))
  have hd := thickness_compact.prod hD
  have hv : IntegrableOn (fun x : Weight 7 × NCoords 7 => A x.2)
      (thickness ×ˢ D) (chartVolume 7) :=
    (ha.comp continuous_snd).continuousOn.integrableOn_compact hd
  rw [rightP,(na 7).measurableEmbedding.integral_map]
  refine le_trans ?_ (setIntegral_le_integral (s := thickness ×ˢ D) hi
    (.of_forall (fun x => hn _)))
  have hu := setIntegral_mono_on hv hi.restrict hd.measurableSet fun x hx =>
    h x.2 hx.2 x.1 hx.1
  rw [chartVolume,setIntegral_prod _ hv] at hu
  exact (integral_thickness_const (∫ v in D, A v)).symm.trans_le hu

theorem frame_bound {D : Set (NCoords 7)} (hD : IsCompact D)
    {f : G 7 → ℝ} (hc : Continuous f) (hk : HasCompactSupport f)
    (hn : ∀ x, 0 ≤ f x) {A : rotations 7 → NCoords 7 → ℝ}
    (ha : Continuous (Function.uncurry A))
    (h : ∀ k : rotations 7, ∀ v ∈ D, ∀ t ∈ thickness,
        A k v ≤ f (k.val * (unipotent v * a t).val)) :
    (∫ k, ∫ v in D, A k v ∂volume ∂rotationHaar 7) ≤ ∫ g, f g ∂haarG 7 := by
  rw [integral_kp hc hk]
  have h₁ := continuous_parametric_integral_of_continuous (μ := volume) (f := A) ha hD
  have h₂ := continuous_fibre_integral hc hk
  refine integral_mono (h₁.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (h₂.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) fun k => ?_
  exact thickened_frame hD (continuous_fibre hc k) (compact_fibre hk k) (fun _ => hn _)
    (ha.comp (continuous_const.prodMk continuous_id)) (h k)

end KLP.Sampling

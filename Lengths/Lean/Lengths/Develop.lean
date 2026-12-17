import Lengths.DevelopBasic

/-!
# Smooth equivariant development

The field on the enlarged central cell extends by the involutions. The resulting
field is locally the pullback by a frame carrying the point back into that cell.
-/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
open scoped ContDiff
open Filter Topology

namespace Lengths.Hyp
open scoped Curv.Cached

structure Developed (R : Fin 3 → Frame) (τ : Fin 3 → V → ℝ) (D : ℝ)
    (k g : Curv.Field) : Prop where
  smooth : ContDiff ℝ ∞ g
  symm : Curv.Symmetric g
  invariant : ∀ i, Curv.pullback g (R i).act = g
  source : ∀ x, (∀ i, τ i x < D + 1) → g =ᶠ[𝓝 x] k
  localModel : ∀ x, ∃ F : Frame, (∀ i, τ i (F.act x) < D + 1) ∧
    g =ᶠ[𝓝 x] Curv.pullback k F.act

variable {R : Fin 3 → Frame} {τ : Fin 3 → V → ℝ} {D : ℝ} {r : V → ℝ}
  {x : V} {F G : Frame} {k g : Curv.Field}

def DevelopData.extendField (hd : DevelopData R τ D r) (k : Curv.Field) : Curv.Field :=
  fun x => Curv.pullback k (hd.reduce x).choose.act x

theorem DevelopData.extend_eq (hd : DevelopData R τ D r) (hc : CollarInvariant R τ D k)
    (hF : Reduction R τ D x F) :
    hd.extendField k x = Curv.pullback k F.act x :=
  (hd.reduce x).choose_spec.agree hF hd hc

theorem DevelopData.extend_germ (hd : DevelopData R τ D r) (hc : CollarInvariant R τ D k)
    (hF : Reduction R τ D x F) :
    hd.extendField k =ᶠ[𝓝 x] Curv.pullback k F.act := by
  filter_upwards [hF.nearby hd] with y hy
  exact hd.extend_eq hc hy

theorem DevelopData.source_germ (hd : DevelopData R τ D r) (hc : CollarInvariant R τ D k)
    (hx : ∀ i, τ i x < D + 1) : hd.extendField k =ᶠ[𝓝 x] k := by
  have he := hd.extend_germ hc (.stop x hx)
  rwa [Frame.refl_act, pullback_id] at he

theorem DevelopData.invariant_upper (hd : DevelopData R τ D r) (hc : CollarInvariant R τ D k)
    (i : Fin 3) (ht : D ≤ τ i x) :
    Curv.pullback (hd.extendField k) (R i).act x = hd.extendField k x := by
  rcases ht.eq_or_lt with he | he
  · have hx : ∀ j, τ j x < D + 1 := fun j =>
      (hd.low (i := i) (by linarith) he.ge j).trans_lt (by linarith)
    have hy : ∀ j, τ j ((R i).act x) < D + 1 := fun j =>
      (hd.reflected_low ht (by linarith) j).trans_lt (by linarith)
    rw [pullback_eq_at (hd.source_germ hc hy).eq_of_nhds, (hd.source_germ hc hx).eq_of_nhds]
    exact hc i x (by rw [← he, sub_self, abs_zero]; norm_num)
  · obtain ⟨F, hF⟩ := hd.reduce ((R i).act x)
    rw [hd.extend_eq hc (.cross x i F he hF), Frame.comp_act,
      Curv.pullback_comp k F.diff (R i).diff]
    exact pullback_eq_at (hd.extend_eq hc hF)

theorem DevelopData.invariant (hd : DevelopData R τ D r) (hc : CollarInvariant R τ D k)
    (i : Fin 3) : Curv.pullback (hd.extendField k) (R i).act = hd.extendField k := by
  funext x
  rcases le_total D (τ i x) with hx | hx
  · exact hd.invariant_upper hc i hx
  · have hy : D ≤ τ i ((R i).act x) := by rw [hd.reflect]; linarith
    have he : (R i).act ∘ (R i).act = id := funext (hd.invol i)
    calc
      Curv.pullback (hd.extendField k) (R i).act x =
          Curv.pullback (Curv.pullback (hd.extendField k) (R i).act) (R i).act x :=
        pullback_eq_at (hd.invariant_upper hc i hy).symm
      _ = hd.extendField k x := by
        rw [← Curv.pullback_comp _ (R i).diff (R i).diff, he, pullback_id]

theorem DevelopData.extend (hd : DevelopData R τ D r)
    (hsm : ContDiff ℝ ∞ k) (hsym : Curv.Symmetric k) (hc : CollarInvariant R τ D k) :
    ∃ g : Curv.Field, Developed R τ D k g := by
  refine ⟨hd.extendField k, ?_, ?_, hd.invariant hc, fun _ => hd.source_germ hc, ?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro x
    obtain ⟨F, hF⟩ := hd.reduce x
    exact (Curv.smooth_pullback hsm F.smooth).contDiffAt.congr_of_eventuallyEq
      (hd.extend_germ hc hF)
  · intro x u v
    obtain ⟨F, hF⟩ := hd.reduce x
    rw [hd.extend_eq hc hF]
    exact hsym.pullback F.act x u v
  · intro x
    obtain ⟨F, hF⟩ := hd.reduce x
    exact ⟨F, hF.target, hd.extend_germ hc hF⟩

theorem Developed.metric (h : Developed R τ D k g)
    (hp : ∀ x, (∀ i, τ i x < D + 1) → Curv.Positive (k x)) :
    Curv.SmoothMetric g := by
  refine ⟨h.smooth, h.symm, fun x => ?_⟩
  obtain ⟨F, ht, he⟩ := h.localModel x
  rw [he.eq_of_nhds]
  exact Curv.positive_pullback (hp (F.act x) ht) (F.invertible x)

end Lengths.Hyp

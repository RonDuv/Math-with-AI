import Lengths.TriangleZones

/-!
# Placing the three side corrections and the three seam corrections

The supports are disjoint. At each point the resulting tensor agrees as a germ with
the background or with a single transported modification. In particular a bound on
the size of each modification remains unchanged after this step.
-/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
open scoped ContDiff
open Filter Topology Set

namespace Lengths.Hyp.Triangle
open scoped Curv.Cached
open Curv (Field pullback jet)

def placed (k : Fin 3 → Field) (m : Field) (D : ℝ) : Field :=
  base + (∑ i, pullback (k i) (side i).symm.act) +
    ∑ i, pullback m (seamFrame D i).symm.act

/-- Local support and size data. The time T marks the end of the central passage,
and A is the seam tube half-length. -/
structure Placement (k : Fin 3 → Field) (m : Field) (T A D : ℝ) : Prop where
  section_bound : 2 < T
  long : 2 < A
  far : T + A + 2 < D
  core_off : ∀ i x, x ∉ coreLocal i T → k i =ᶠ[𝓝 x] 0
  seam_off : ∀ x, x ∉ seamLocal A → m =ᶠ[𝓝 x] 0

variable {k : Fin 3 → Field} {m : Field} {T A D : ℝ} {i : Fin 3} {x : V}

theorem placed_smooth (hk : ∀ j, ContDiff ℝ ∞ (k j)) (hm : ContDiff ℝ ∞ m) (D : ℝ) :
    ContDiff ℝ ∞ (placed k m D) := by
  unfold placed
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  have h₁ (j : Fin 3) := Curv.smooth_pullback (hk j) ((side j).symm.smooth (n := ∞))
  have h₂ (j : Fin 3) := Curv.smooth_pullback hm ((seamFrame D j).symm.smooth (n := ∞))
  exact (base_metric.smooth.add (((h₁ 0).add (h₁ 1)).add (h₁ 2))).add
    (((h₂ 0).add (h₂ 1)).add (h₂ 2))

theorem placed_symm (hk : ∀ j, Curv.Symmetric (k j)) (hm : Curv.Symmetric m) (D : ℝ) :
    Curv.Symmetric (placed k m D) := by
  intro p u v
  simp only [placed, Fin.sum_univ_three, Pi.add_apply, add_apply]
  have h₁ (i : Fin 3) := (hk i).pullback (side i).symm.act p u v
  have h₂ (i : Fin 3) := hm.pullback (seamFrame D i).symm.act p u v
  rw [base_metric.symm p u v, h₁, h₁, h₁, h₂, h₂, h₂]

theorem pullback_germ {g h : Field} {F : Frame}
    (he : g =ᶠ[𝓝 (F.act x)] h) :
    pullback g F.act =ᶠ[𝓝 x] pullback h F.act := by
  filter_upwards [(F.diff x).continuousAt.tendsto.eventually he] with z hz
  exact pullback_eq_at hz

theorem pullback_zero (f : V → V) : pullback 0 f = 0 := by
  ext p u v
  rw [Curv.pullback_apply]
  rfl

theorem pullback_add (g h : Field) (f : V → V) :
    pullback (g + h) f = pullback g f + pullback h f := by
  ext p u v
  rfl

theorem pullback_sub (g h : Field) (f : V → V) :
    pullback (g - h) f = pullback g f - pullback h f := by
  ext p u v
  rfl

theorem Placement.core_zero (hp : Placement k m T A D) (h : x ∉ core i T) :
    pullback (k i) (side i).symm.act =ᶠ[𝓝 x] 0 := by
  have hs := hp.core_off i ((side i).symm.act x) (fun he => h (coreLocal_symm.mp he))
  have he := pullback_germ hs
  rwa [pullback_zero] at he

theorem Placement.seam_zero (hp : Placement k m T A D) (h : x ∉ seam D A i) :
    pullback m (seamFrame D i).symm.act =ᶠ[𝓝 x] 0 := by
  have hs := hp.seam_off ((seamFrame D i).symm.act x) (fun he => h (seamLocal_symm.mp he))
  have he := pullback_germ hs
  rwa [pullback_zero] at he

private theorem sum_germ_zero {f : Fin 3 → Field} (h : ∀ j, f j =ᶠ[𝓝 x] 0) :
    (∑ j, f j) =ᶠ[𝓝 x] 0 := by
  filter_upwards [h 0, h 1, h 2] with y hy₀ hy₁ hy₂
  rw [Fin.sum_univ_three, Pi.add_apply, Pi.add_apply, hy₀, hy₁, hy₂]
  simp

private theorem sum_germ_one {f : Fin 3 → Field} (h : ∀ j, i ≠ j → f j =ᶠ[𝓝 x] 0) :
    (∑ j, f j) =ᶠ[𝓝 x] f i := by
  have hall : ∀ᶠ y in 𝓝 x, ∀ j, i ≠ j → f j y = 0 := by
    apply eventually_all.mpr
    intro j
    by_cases he : i ≠ j
    · filter_upwards [h j he] with y hy _
      exact hy
    · exact Eventually.of_forall fun _ h' => False.elim (he h')
  filter_upwards [hall] with y hy
  rw [Finset.sum_apply]
  exact Finset.sum_eq_single i (fun j _ hji => hy j hji.symm)
    (fun hi => False.elim (hi (Finset.mem_univ _)))

theorem Placement.core_germ (hp : Placement k m T A D) (hz : x ∈ zone i)
    (hx : x ∈ below (T + 1)) :
    placed k m D =ᶠ[𝓝 x] base + pullback (k i) (side i).symm.act := by
  have h₁ : (∑ j, pullback (k j) (side j).symm.act) =ᶠ[𝓝 x]
      pullback (k i) (side i).symm.act :=
    sum_germ_one fun j h => hp.core_zero (fun he => zone_avoids h hz he.1)
  have h₂ : (∑ j, pullback m (seamFrame D j).symm.act) =ᶠ[𝓝 x] 0 :=
    sum_germ_zero fun j => hp.seam_zero (below_avoids_seam hp.far hx j)
  filter_upwards [h₁, h₂] with y hy₁ hy₂
  rw [placed, Pi.add_apply, Pi.add_apply, hy₁, hy₂, Pi.zero_apply, add_zero]
  rfl

theorem Placement.seam_germ (hp : Placement k m T A D) (hi : T - 1 / 10 ≤ τ i x) :
    placed k m D =ᶠ[𝓝 x] base + pullback m (seamFrame D i).symm.act := by
  have ht := hp.section_bound
  have hd : A + 1 < D := by linarith [hp.far]
  have hi' : 1 < τ i x := by linarith
  have h₁ : (∑ j, pullback (k j) (side j).symm.act) =ᶠ[𝓝 x] 0 :=
    sum_germ_zero fun j => hp.core_zero (high_avoids_core hi j)
  have h₂ : (∑ j, pullback m (seamFrame D j).symm.act) =ᶠ[𝓝 x]
      pullback m (seamFrame D i).symm.act :=
    sum_germ_one fun j h => hp.seam_zero (high_avoids_other_seam hd hi' h)
  filter_upwards [h₁, h₂] with y hy₁ hy₂
  rw [placed, Pi.add_apply, Pi.add_apply, hy₁, hy₂, Pi.zero_apply, add_zero]
  rfl

theorem Placement.free_germ (hp : Placement k m T A D)
    (hc : ∀ i, x ∉ core i T) (hs : ∀ i, x ∉ seam D A i) :
    placed k m D =ᶠ[𝓝 x] base := by
  have h₁ : (∑ j, pullback (k j) (side j).symm.act) =ᶠ[𝓝 x] 0 :=
    sum_germ_zero fun j => hp.core_zero (hc j)
  have h₂ : (∑ j, pullback m (seamFrame D j).symm.act) =ᶠ[𝓝 x] 0 :=
    sum_germ_zero fun j => hp.seam_zero (hs j)
  filter_upwards [h₁, h₂] with y hy₁ hy₂
  rw [placed, Pi.add_apply, Pi.add_apply, hy₁, hy₂, Pi.zero_apply, add_zero, add_zero]

theorem frame_germ {g h : Field} {F : Frame}
    (he : g =ᶠ[𝓝 (F.act x)] base + pullback h F.symm.act) :
    pullback g F.act =ᶠ[𝓝 x] base + h := by
  have hh := pullback_germ he
  have hinv : F.symm.act ∘ F.act = id := funext F.symm_act_act
  rwa [pullback_add, Frame.pullback_base, ← Curv.pullback_comp _ F.symm.diff F.diff,
    hinv, pullback_id] at hh

theorem Placement.core_pullback (hp : Placement k m T A D)
    (hz : (side i).act x ∈ zone i) (hx : (side i).act x ∈ below (T + 1)) :
    pullback (placed k m D) (side i).act =ᶠ[𝓝 x] base + k i :=
  frame_germ (hp.core_germ hz hx)

theorem Placement.seam_pullback (hp : Placement k m T A D) (i : Fin 3)
    (hi : T - 1 / 10 ≤ D + tau x) :
    pullback (placed k m D) (seamFrame D i).act =ᶠ[𝓝 x] base + m :=
  frame_germ (hp.seam_germ (i := i) (by rwa [τ_seamFrame]))

theorem pullback_seam_invariant (hm : pullback m swap.act = m) (D : ℝ) (i : Fin 3) :
    pullback (base + pullback m (seamFrame D i).symm.act) (R D i).act =
      base + pullback m (seamFrame D i).symm.act := by
  have he : (seamFrame D i).symm.act ∘ (R D i).act =
      swap.act ∘ (seamFrame D i).symm.act := by
    funext y
    rw [Function.comp_apply, Function.comp_apply]
    conv_lhs =>
      rw [← (seamFrame D i).act_symm_act y, R_seamFrame, Frame.symm_act_act]
  rw [pullback_add, Frame.pullback_base,
    ← Curv.pullback_comp _ (seamFrame D i).symm.diff (R D i).diff,
    he, Curv.pullback_comp _ swap.diff (seamFrame D i).symm.diff, hm]

theorem Placement.collar (hp : Placement k m T A D) (hm : pullback m swap.act = m) :
    CollarInvariant (R D) τ D (placed k m D) := by
  intro i x hx
  obtain ⟨hl, hu⟩ := abs_lt.mp hx
  have h₁ : T - 1 / 10 ≤ τ i x := by linarith [hp.far, hp.long]
  have h₂ : T - 1 / 10 ≤ τ i ((R D i).act x) := by
    rw [τ_reflect]
    linarith [hp.far, hp.long]
  rw [pullback_eq_at (hp.seam_germ h₂).eq_of_nhds, (hp.seam_germ h₁).eq_of_nhds,
    pullback_seam_invariant hm]

theorem Placement.local_form (hp : Placement k m T A D) (x : V) :
    (placed k m D =ᶠ[𝓝 x] base) ∨
    (∃ i, placed k m D =ᶠ[𝓝 x] base + pullback (k i) (side i).symm.act) ∨
    (∃ i, placed k m D =ᶠ[𝓝 x] base + pullback m (seamFrame D i).symm.act) := by
  by_cases hc : ∃ i, x ∈ core i T
  · obtain ⟨i, hz, hx⟩ := hc
    exact .inr (.inl ⟨i, hp.core_germ hz (fun j => (hx j).trans (by linarith))⟩)
  by_cases hs : ∃ i, x ∈ seam D A i
  · obtain ⟨i, hi⟩ := hs
    change |τ i x - D| < A - 1 / 2 at hi
    have ht : T - 1 / 10 ≤ τ i x := by linarith [hp.far, (abs_lt.mp hi).1]
    exact .inr (.inr ⟨i, hp.seam_germ ht⟩)
  exact .inl (hp.free_germ (not_exists.mp hc) (not_exists.mp hs))

/-- Smallness of correction tensors on all background-orthonormal charts. -/
def Small (ε : ℝ) (h : Field) : Prop :=
  ∀ F : Frame, ‖jet (pullback h F.act) 0‖ < ε

variable {ε : ℝ}

theorem Small.transfer {g h : Field} {F G : Frame} (hs : Small ε h)
    (he : g =ᶠ[𝓝 (F.act 0)] base + pullback h G.act) :
    ‖jet (pullback (g - base) F.act) 0‖ < ε := by
  have hd : g - base =ᶠ[𝓝 (F.act 0)] pullback h G.act := by
    filter_upwards [he] with y hy
    rw [Pi.sub_apply, hy, Pi.add_apply, add_sub_cancel_left]
  rw [Curv.jet_congr (pullback_germ hd), ← Curv.pullback_comp _ G.diff F.diff,
    ← Frame.comp_act]
  exact hs _

theorem small_zero (he : 0 < ε) : Small ε 0 := by
  intro F
  simpa [pullback_zero, jet] using he

theorem Placement.small (hp : Placement k m T A D) (he : 0 < ε)
    (hk : ∀ i, Small ε (k i)) (hm : Small ε m) : Small ε (placed k m D - base) := by
  intro F
  rcases hp.local_form (F.act 0) with h | ⟨i, h⟩ | ⟨i, h⟩
  · apply (small_zero he).transfer (G := Frame.refl)
    rwa [pullback_zero, add_zero]
  · exact (hk i).transfer h
  · exact hm.transfer h

theorem small_developed {G : Fin 3 → Frame} {σ : Fin 3 → V → ℝ} {k g : Field}
    (hd : Developed G σ D k g) (hk : Small ε (k - base)) : Small ε (g - base) := by
  intro F
  obtain ⟨H, _, he⟩ := hd.localModel (F.act 0)
  apply hk.transfer (G := H)
  rwa [pullback_sub, Frame.pullback_base, add_sub_cancel]

end Lengths.Hyp.Triangle

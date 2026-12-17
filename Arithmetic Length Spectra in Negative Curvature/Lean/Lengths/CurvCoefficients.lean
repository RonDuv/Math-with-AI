import Lengths.CurvCompact

set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
open scoped ContDiff
open Filter Topology
namespace Lengths.Curv
open scoped Cached

/-! Tests for the pinching neighborhood in scalar coordinates. -/

abbrev Idx := Fin 3
abbrev Coeff := (Idx → Idx → ℝ) × (Idx → Idx → Idx → ℝ) × (Idx → Idx → Idx → Idx → ℝ)

def basis (i : Idx) : V := Pi.single i 1

def coeff (j : Jet) : Coeff :=
  (fun i k => j.1 (basis i) (basis k),
   fun i k l => j.2.1 (basis i) (basis k) (basis l),
   fun i k l m => j.2.2 (basis i) (basis k) (basis l) (basis m))

section Convergence

variable {α : Type} {l : Filter α}

theorem tendsto_clm_basis {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : α → V →L[ℝ] E} {g : V →L[ℝ] E}
    (h : ∀ i, Tendsto (fun a => f a (basis i)) l (𝓝 (g (basis i)))) :
    Tendsto f l (𝓝 g) := by
  let e : (V →L[ℝ] E) ≃L[ℝ] (Idx → E) := ContinuousLinearEquiv.piRing Idx
  have he : Tendsto (fun a => e (f a)) l (𝓝 (e g)) := tendsto_pi_nhds.mpr h
  have hr := (e.symm.continuous.tendsto (e g)).comp he
  simpa only [Function.comp_def, ContinuousLinearEquiv.symm_apply_apply] using hr

theorem tendsto_jet_basis {f : α → Jet} {j : Jet}
    (h₀ : ∀ i k, Tendsto (fun a => (f a).1 (basis i) (basis k))
      l (𝓝 (j.1 (basis i) (basis k))))
    (h₁ : ∀ i k m, Tendsto (fun a => (f a).2.1 (basis i) (basis k) (basis m))
      l (𝓝 (j.2.1 (basis i) (basis k) (basis m))))
    (h₂ : ∀ i k m n, Tendsto (fun a => (f a).2.2 (basis i) (basis k) (basis m) (basis n))
      l (𝓝 (j.2.2 (basis i) (basis k) (basis m) (basis n)))) :
    Tendsto f l (𝓝 j) := by
  have h₀' : Tendsto (fun a => (f a).1) l (𝓝 j.1) :=
    tendsto_clm_basis fun i => tendsto_clm_basis (h₀ i)
  have h₁' : Tendsto (fun a => (f a).2.1) l (𝓝 j.2.1) :=
    tendsto_clm_basis fun i => tendsto_clm_basis fun k => tendsto_clm_basis (h₁ i k)
  have h₂' : Tendsto (fun a => (f a).2.2) l (𝓝 j.2.2) :=
    tendsto_clm_basis fun i => tendsto_clm_basis fun k =>
      tendsto_clm_basis fun m => tendsto_clm_basis (h₂ i k m)
  exact h₀'.prodMk_nhds (h₁'.prodMk_nhds h₂')

theorem tendsto_jet_of_coeff {f : α → Jet} {j : Jet}
    (h : Tendsto (fun a => coeff (f a)) l (𝓝 (coeff j))) : Tendsto f l (𝓝 j) := by
  refine tendsto_jet_basis ?_ ?_ ?_
  · intro i k
    exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h.fst_nhds i) k
  · intro i k m
    have hi := tendsto_pi_nhds.mp h.snd_nhds.fst_nhds i
    exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hi k) m
  · intro i k m n
    have hi := tendsto_pi_nhds.mp h.snd_nhds.snd_nhds i
    have hk := tendsto_pi_nhds.mp hi k
    exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hk m) n

end Convergence



def CoeffClose (k j : Jet) (ε : ℝ) : Prop :=
  (∀ i l, |(coeff k).1 i l - (coeff j).1 i l| < ε) ∧
  (∀ i l m, |(coeff k).2.1 i l m - (coeff j).2.1 i l m| < ε) ∧
  (∀ i l m n, |(coeff k).2.2 i l m n - (coeff j).2.2 i l m n| < ε)

theorem coeffClose_iff {j k : Jet} {ε : ℝ} (hε : 0 < ε) :
    CoeffClose k j ε ↔ dist (coeff k) (coeff j) < ε := by
  simp only [CoeffClose, Prod.dist_eq, max_lt_iff, dist_pi_lt_iff hε, Real.dist_eq]

theorem exists_coeff_radius {j : Jet} (hj : StandardJet j) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ k : Jet, CoeffClose k j ε → k ∈ neighborhood := by
  have hl : comap coeff (𝓝 (coeff j)) ≤ 𝓝 j :=
    tendsto_id'.mp (tendsto_jet_of_coeff (f := id) (j := j) tendsto_comap)
  obtain ⟨s, hs, he⟩ := Filter.mem_comap.mp (hl (neighborhood_mem_nhds hj))
  obtain ⟨ε, hε, hs'⟩ := Metric.mem_nhds_iff.mp hs
  exact ⟨ε, hε, fun _ h => he (hs' (Metric.mem_ball.mpr ((coeffClose_iff hε).mp h)))⟩

theorem exists_jet_radius {j : Jet} (hj : StandardJet j) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ k : Jet, ‖k - j‖ < ε → k ∈ neighborhood := by
  obtain ⟨ε, hε, hs⟩ := Metric.mem_nhds_iff.mp (neighborhood_mem_nhds hj)
  refine ⟨ε, hε, fun k hk => hs ?_⟩
  rwa [Metric.mem_ball, dist_eq_norm_sub]

theorem jet_second_apply {g : Field} {p : V} (hg : ContDiffAt ℝ ∞ g p) (u v w z : V) :
    (jet g p).2.2 u v w z =
      fderiv ℝ (fun x => fderiv ℝ (fun y => g y w z) x v) p u := by
  have hd := diffAt_of_smooth (smoothAt_deriv hg)
  have he : (fun x => fderiv ℝ (fun y => g y w z) x v) =ᶠ[𝓝 p]
      (fun x => fderiv ℝ g x v w z) := by
    have h₁ : ContDiffAt ℝ 1 g p := hg.of_le (by simp)
    filter_upwards [h₁.eventually (by simp)] with x hx
    exact deriv_bilin (hx.differentiableAt one_ne_zero) v w z
  change fderiv ℝ (fderiv ℝ g) p u v w z = _
  rw [he.fderiv_eq, ← deriv_fixed hd u v, ← deriv_bilin (hd.clm_apply (differentiableAt_const v))]

end Lengths.Curv

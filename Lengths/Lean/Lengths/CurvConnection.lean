import Problem
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
open scoped ContDiff
open Filter Topology
namespace Lengths.Curv

/-!
The coordinate Levi-Civita connection.  The metric and each of its derivatives
are bundled as continuous linear maps solely to make the product rule explicit.
The last results recover the ordinary functions of Problem.lean.
-/

/- The scoped instances abbreviate the ordinary inferred instances, without
changing them. This avoids repeated searches at every level of the curried
maps of three and four variables. -/
abbrev V := Vec 3
namespace Cached
scoped instance (priority := 3000) instTopologicalSpaceV : TopologicalSpace V := inferInstance
scoped instance (priority := 3000) instAddCommGroupV : AddCommGroup V := inferInstance
scoped instance (priority := 3000) instModuleV : Module ℝ V := inferInstance
scoped instance (priority := 3000) instNormedAddCommGroupV : NormedAddCommGroup V := inferInstance
scoped instance (priority := 3000) instNormedSpaceV : NormedSpace ℝ V := inferInstance
end Cached
open scoped Cached

abbrev Cov := V →L[ℝ] ℝ
namespace Cached
scoped instance (priority := 3000) instTopologicalSpaceCov : TopologicalSpace Cov := inferInstance
scoped instance (priority := 3000) instAddCommGroupCov : AddCommGroup Cov := inferInstance
scoped instance (priority := 3000) instModuleCov : Module ℝ Cov := inferInstance
scoped instance (priority := 3000) instNormedAddCommGroupCov : NormedAddCommGroup Cov := inferInstance
scoped instance (priority := 3000) instNormedSpaceCov : NormedSpace ℝ Cov := inferInstance
end Cached
open scoped Cached

abbrev Form := V →L[ℝ] Cov
namespace Cached
scoped instance (priority := 3000) instTopologicalSpaceForm : TopologicalSpace Form := inferInstance
scoped instance (priority := 3000) instAddCommGroupForm : AddCommGroup Form := inferInstance
scoped instance (priority := 3000) instModuleForm : Module ℝ Form := inferInstance
scoped instance (priority := 3000) instNormedAddCommGroupForm : NormedAddCommGroup Form := inferInstance
scoped instance (priority := 3000) instNormedSpaceForm : NormedSpace ℝ Form := inferInstance
end Cached
open scoped Cached

abbrev DForm := V →L[ℝ] Form
namespace Cached
scoped instance (priority := 3000) instTopologicalSpaceDForm : TopologicalSpace DForm := inferInstance
scoped instance (priority := 3000) instAddCommGroupDForm : AddCommGroup DForm := inferInstance
scoped instance (priority := 3000) instModuleDForm : Module ℝ DForm := inferInstance
scoped instance (priority := 3000) instNormedAddCommGroupDForm : NormedAddCommGroup DForm := inferInstance
scoped instance (priority := 3000) instNormedSpaceDForm : NormedSpace ℝ DForm := inferInstance
end Cached
open scoped Cached

abbrev DDForm := V →L[ℝ] DForm
namespace Cached
scoped instance (priority := 3000) instTopologicalSpaceDDForm : TopologicalSpace DDForm := inferInstance
scoped instance (priority := 3000) instAddCommGroupDDForm : AddCommGroup DDForm := inferInstance
scoped instance (priority := 3000) instModuleDDForm : Module ℝ DDForm := inferInstance
scoped instance (priority := 3000) instNormedAddCommGroupDDForm : NormedAddCommGroup DDForm := inferInstance
scoped instance (priority := 3000) instNormedSpaceDDForm : NormedSpace ℝ DDForm := inferInstance
end Cached
open scoped Cached

abbrev Christ := V →L[ℝ] V →L[ℝ] V
namespace Cached
scoped instance (priority := 3000) instTopologicalSpaceChrist : TopologicalSpace Christ := inferInstance
scoped instance (priority := 3000) instAddCommGroupChrist : AddCommGroup Christ := inferInstance
scoped instance (priority := 3000) instModuleChrist : Module ℝ Christ := inferInstance
scoped instance (priority := 3000) instNormedAddCommGroupChrist : NormedAddCommGroup Christ := inferInstance
scoped instance (priority := 3000) instNormedSpaceChrist : NormedSpace ℝ Christ := inferInstance
end Cached
open scoped Cached

abbrev Field := V → Form

/-- No regularity is required of the predicate itself. -/
def Symmetric (g : Field) : Prop := ∀ p u v, g p u v = g p v u

def Positive (b : Form) : Prop := ∀ v, v ≠ 0 → 0 < b v v

structure SmoothMetric (g : Field) : Prop where
  smooth : ContDiff ℝ ∞ g
  symm : Symmetric g
  pos : ∀ p, Positive (g p)

theorem Positive.invertible {b : Form} (hb : Positive b) : b.IsInvertible := by
  have inj : Function.Injective b := by
    intro u v h
    by_contra hne
    have hz : b (u - v) = 0 := by rw [map_sub, h, sub_self]
    have hp := hb (u - v) (sub_ne_zero.mpr hne)
    rw [hz, zero_apply] at hp
    exact (lt_irrefl _ hp)
  let e : Cov ≃L[ℝ] V := ContinuousLinearEquiv.piRing (Fin 3)
  have eq := e.symm.toLinearEquiv.finrank_eq
  have sur : Function.Surjective b :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq
      (f := b.toLinearMap)).mp inj
  exact ⟨(LinearEquiv.ofBijective b.toLinearMap ⟨inj, sur⟩).toContinuousLinearEquiv, rfl⟩

/-- The Koszul formula with all three indices down. -/
def koszul (d : DForm) : DForm :=
  (1/2 : ℝ) • (d + d.flip -
    (ContinuousLinearMap.flipₗᵢ ℝ V V ℝ).toContinuousLinearEquiv.toContinuousLinearMap.comp
      d.flip)

theorem koszul_apply (d : DForm) (u v w : V) :
    koszul d u v w = (1/2 : ℝ) * (d u v w + d v u w - d w u v) := rfl

def raise (b : Form) (d : DForm) : Christ :=
  (b.inverse.postcomp V).comp (koszul d)

theorem raise_apply (b : Form) (d : DForm) (u v : V) :
    raise b d u v = b.inverse (koszul d u v) := rfl

def connection (g : Field) (p : V) : Christ := raise (g p) (fderiv ℝ g p)

theorem lower {g : Field} {p : V} (hi : (g p).IsInvertible) (u v w : V) :
    g p (connection g p u v) w = koszul (fderiv ℝ g p) u v w := by
  rw [connection, raise_apply, hi.self_apply_inverse]

section Diff

variable {E F H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem smoothAt_clm {f : E → F →L[ℝ] H} {x : E} [FiniteDimensional ℝ F]
    {k : WithTop ℕ∞} :
    ContDiffAt ℝ k f x ↔ ∀ y, ContDiffAt ℝ k (fun p => f p y) x := by
  simp only [← contDiffWithinAt_univ, contDiffWithinAt_clm_apply]

theorem smoothAt_deriv {f : E → F} {x : E} (hf : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (fderiv ℝ f) x := hf.fderiv_right (by simp)

theorem diffAt_of_smooth {f : E → F} {x : E} (hf : ContDiffAt ℝ ∞ f x) :
    DifferentiableAt ℝ f x := hf.differentiableAt (by simp)

/-- The direction and evaluation slots are in that order. -/
theorem deriv_fixed {f : E → F →L[ℝ] H} {x : E} (hf : DifferentiableAt ℝ f x)
    (u : E) (v : F) :
    fderiv ℝ (fun p => f p v) x u = fderiv ℝ f x u v := by
  rw [fderiv_clm_apply hf (differentiableAt_const v)]
  simp

theorem deriv_bilin {f : E → V →L[ℝ] V →L[ℝ] H} {x : E} (hf : DifferentiableAt ℝ f x)
    (u : E) (v w : V) :
    fderiv ℝ (fun p => f p v w) x u = fderiv ℝ f x u v w := by
  rw [deriv_fixed (hf.clm_apply (differentiableAt_const v)), deriv_fixed hf]

theorem smoothAt_koszul {f : E → DForm} {x : E} (hf : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (fun p => koszul (f p)) x := by
  refine smoothAt_clm.mpr fun u => smoothAt_clm.mpr fun v => smoothAt_clm.mpr fun w => ?_
  have h : ∀ a b c, ContDiffAt ℝ ∞ (fun p => f p a b c) x :=
    fun a b c => ((hf.clm_apply contDiffAt_const).clm_apply contDiffAt_const).clm_apply
      contDiffAt_const
  simp only [koszul_apply]
  exact contDiffAt_const.mul (((h u v w).add (h v u w)).sub (h w u v))

theorem smoothAt_raise {b : E → Form} {d : E → DForm} {x : E}
    (hb : ContDiffAt ℝ ∞ b x) (hd : ContDiffAt ℝ ∞ d x) (hi : (b x).IsInvertible) :
    ContDiffAt ℝ ∞ (fun p => raise (b p) (d p)) x := by
  have hinv : ContDiffAt ℝ ∞ (fun p => (b p).inverse) x :=
    hi.contDiffAt_map_inverse.comp x hb
  refine smoothAt_clm.mpr fun u => smoothAt_clm.mpr fun v => ?_
  exact hinv.clm_apply (((smoothAt_koszul hd).clm_apply contDiffAt_const).clm_apply
    contDiffAt_const)

end Diff

theorem smoothAt_connection {g : Field} {p : V} (hg : ContDiffAt ℝ ∞ g p)
    (hi : (g p).IsInvertible) :
    ContDiffAt ℝ ∞ (connection g) p :=
  smoothAt_raise hg (smoothAt_deriv hg) hi

theorem SmoothMetric.connection_smooth {g : Field} (h : SmoothMetric g) :
    ContDiff ℝ ∞ (connection g) :=
  contDiff_iff_contDiffAt.mpr fun p =>
    smoothAt_connection h.smooth.contDiffAt (h.pos p).invertible

theorem Symmetric.deriv {g : Field} (hs : Symmetric g) {p : V}
    (hg : DifferentiableAt ℝ g p) (u v w : V) :
    fderiv ℝ g p u v w = fderiv ℝ g p u w v := by
  rw [← deriv_bilin hg, ← deriv_bilin hg u w v]
  exact congrArg (fun f : V → ℝ => fderiv ℝ f p u) (funext fun q => hs q v w)

theorem connection_symm {g : Field} (hs : Symmetric g) {p : V}
    (hg : DifferentiableAt ℝ g p) (u v : V) :
    connection g p u v = connection g p v u := by
  change (g p).inverse (koszul (fderiv ℝ g p) u v) = (g p).inverse (koszul (fderiv ℝ g p) v u)
  congr 1
  ext w
  rw [koszul_apply, koszul_apply, hs.deriv hg w u v, add_comm]

theorem compatible {g : Field} (hs : Symmetric g) {p : V}
    (hg : DifferentiableAt ℝ g p) (hi : (g p).IsInvertible) (u v w : V) :
    fderiv ℝ g p u v w = g p (connection g p u v) w + g p v (connection g p u w) := by
  rw [hs p v, lower hi, lower hi, koszul_apply, koszul_apply,
    hs.deriv hg u w v]
  ring


/-- Bundling the uncurried bilinearity convention of the supplied question. -/
def bundle (g : V → V → V → ℝ) (hs : ∀ p, SymBil (g p)) : Field := fun p =>
  LinearMap.toContinuousLinearMap <|
    LinearMap.toContinuousLinearMap.toLinearMap.comp <|
      LinearMap.mk₂ ℝ (g p) (hs p).2.1 (hs p).2.2
        (fun u v w => by
          rw [(hs p).1 u, (hs p).2.1, (hs p).1 v, (hs p).1 w])
        (fun r u v => by
          rw [(hs p).1 u, (hs p).2.2, (hs p).1 v])

theorem bundle_apply (g : V → V → V → ℝ) (hs : ∀ p, SymBil (g p)) (p u v : V) :
    bundle g hs p u v = g p u v := rfl

theorem bundle_smoothMetric {g : V → V → V → ℝ} (hs : ∀ p, SymBil (g p))
    (hp : ∀ p v, v ≠ 0 → 0 < g p v v)
    (hd : ∀ u v, ContDiff ℝ ∞ (fun p => g p u v)) :
    SmoothMetric (bundle g hs) where
  smooth := contDiff_clm_apply_iff.mpr fun u => contDiff_clm_apply_iff.mpr (hd u)
  symm := fun p => (hs p).1
  pos := hp

def symbols (g : Field) (p u v : V) : V := connection g p u v

theorem SmoothMetric.symbols_smooth {g : Field} (h : SmoothMetric g) (u v : V) :
    ContDiff ℝ ∞ (fun p => symbols g p u v) :=
  (h.connection_smooth.clm_apply contDiff_const).clm_apply contDiff_const

theorem SmoothMetric.symBil_symbols {g : Field} (h : SmoothMetric g) (p : V) :
    SymBil (symbols g p) := by
  refine ⟨connection_symm h.symm (diffAt_of_smooth h.smooth.contDiffAt), ?_, ?_⟩
  · intro u v w
    simp [symbols, map_add]
  · intro r u v
    simp [symbols, map_smul]

theorem SmoothMetric.symBil_metric {g : Field} (h : SmoothMetric g) (p : V) :
    SymBil (fun u v => g p u v) := by
  exact ⟨h.symm p, fun u v w => by simp [map_add], fun r u v => by simp [map_smul]⟩

theorem SmoothMetric.compatible {g : Field} (h : SmoothMetric g) (p u v w : V) :
    fderiv ℝ (fun q => g q v w) p u =
      g p (symbols g p u v) w + g p v (symbols g p u w) := by
  have hg := diffAt_of_smooth (h.smooth.contDiffAt (x := p))
  rw [deriv_bilin hg]
  exact Curv.compatible h.symm hg (h.pos p).invertible u v w

end Lengths.Curv


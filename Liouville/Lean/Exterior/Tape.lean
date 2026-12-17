module

public import Exterior.Samples
public import Mathlib.RingTheory.AdjoinRoot

/-! # A finite polynomial register preserving rank up to a prescribed horizon -/

@[expose] public section

set_option autoImplicit false

namespace LiouvilleProblem.Exterior

open Matrix Polynomial Module
noncomputable section

variable {k : Type*} [Field k] {ι : Type*}

abbrev Tape (k ι : Type*) [Field k] (M : ℕ) :=
  ι → AdjoinRoot ((X : k[X]) ^ M)

theorem finite_tape [Fintype ι] (M : ℕ) : Module.Finite k (Tape k ι M) := by
  let _ := Module.Finite.of_basis (AdjoinRoot.powerBasisAux' (Polynomial.monic_X_pow (R := k) M))
  unfold Tape
  infer_instance

/-- Coordinatewise reduction modulo the indicated power of X. -/
def store (k ι : Type*) [Field k] (M : ℕ) :
    (ι → k[X]) →ₗ[k] Tape k ι M where
  toFun v i := AdjoinRoot.mkₐ ((X : k[X]) ^ M) (v i)
  map_add' v w := by funext i; simp
  map_smul' a v := by funext i; simp

theorem store_apply (M : ℕ) (v : ι → k[X]) (i : ι) :
    store k ι M v i = AdjoinRoot.mk ((X : k[X])^M) (v i) := rfl

theorem store_inj_window {M : ℕ} {v : ι → k[X]} (hv : v ∈ window k ι M)
    (he : store k ι M v = 0) : v = 0 := by
  funext i
  by_contra hi
  have hd := Polynomial.mem_degreeLT.mp (hv i)
  rw [← Polynomial.degree_X_pow (R := k)] at hd
  exact AdjoinRoot.mk_ne_zero_of_degree_lt (Polynomial.monic_X_pow M) hi hd (congrFun he i)

theorem store_rank {M : ℕ} {W : Submodule k (ι → k[X])} (hw : W ≤ window k ι M) :
    finrank k (W.map (store k ι M)) = finrank k W := by
  let f := store k ι M ∘ₗ W.subtype
  have hi : Function.Injective f := by
    intro v w h
    apply Subtype.ext
    apply sub_eq_zero.mp
    exact store_inj_window (hw (W.sub_mem v.property w.property)) (by
      rw [map_sub]
      exact sub_eq_zero.mpr h)
  have hh := LinearMap.finrank_range_of_inj hi
  unfold f at hh
  rw [LinearMap.range_comp, Submodule.range_subtype] at hh
  exact hh

theorem window_mono {B M : ℕ} (h : B ≤ M) : window k ι B ≤ window k ι M := by
  intro v hv
  exact mem_window_iff.mpr fun i =>
    (mem_window_iff.mp hv i).mono (by exact_mod_cast h)

variable [Fintype ι] [DecidableEq ι]

def tapeAct (M : ℕ) (g : Matrix ι ι k[X]) : Module.End k (Tape k ι M) :=
  (g.map (AdjoinRoot.mk ((X : k[X])^M))).toLin'.restrictScalars k

theorem tapeAct_apply (M : ℕ) (g : Matrix ι ι k[X]) (v : Tape k ι M) :
    tapeAct M g v = (g.map (AdjoinRoot.mk ((X : k[X])^M))) *ᵥ v := rfl

theorem tapeAct_mul (M : ℕ) (g h : Matrix ι ι k[X]) :
    tapeAct M (g*h) = tapeAct M g * tapeAct M h := by
  apply LinearMap.ext
  intro v
  rw [mul_apply_eq_comp, tapeAct_apply, tapeAct_apply, tapeAct_apply,
    Matrix.map_mul, Matrix.mulVec_mulVec]

@[simp] theorem tapeAct_one (M : ℕ) :
    tapeAct M (1 : Matrix ι ι k[X]) = 1 := by
  apply LinearMap.ext
  intro v
  rw [tapeAct_apply, Matrix.map_one _ (map_zero _) (map_one _), one_mulVec]
  rfl

theorem store_comp (M : ℕ) (g : Matrix ι ι k[X]) :
    store k ι M ∘ₗ polyAct g = tapeAct M g ∘ₗ store k ι M := by
  apply LinearMap.ext
  intro v
  funext i
  exact (AdjoinRoot.mk ((X : k[X])^M)).map_mulVec g v i

theorem store_map_polyAct (M : ℕ) (g : Matrix ι ι k[X]) (W : Submodule k (ι → k[X])) :
    (W.map (polyAct g)).map (store k ι M) = (W.map (store k ι M)).map (tapeAct M g) := by
  rw [← Submodule.map_comp, ← Submodule.map_comp, store_comp]

end

end LiouvilleProblem.Exterior

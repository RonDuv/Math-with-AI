module

public import Exterior.Exponents

/-! # Finite windows of polynomial vectors -/

@[expose] public section

set_option autoImplicit false

namespace LiouvilleProblem.Exterior

open Matrix Polynomial Module
noncomputable section

variable {k : Type*} [Field k] {ι : Type*}

/-- The polynomial window with exponents from zero through B-1. -/
def window (k ι : Type*) [Field k] (B : ℕ) : Submodule k (ι → k[X]) where
  carrier := {v | ∀ i, v i ∈ degreeLT k B}
  zero_mem' := fun _ => Submodule.zero_mem _
  add_mem' h g i := Submodule.add_mem _ (h i) (g i)
  smul_mem' a _ h i := Submodule.smul_mem _ a (h i)

theorem mem_window {v : ι → k[X]} {B : ℕ} :
    v ∈ window k ι B ↔ ∀ i, v i ∈ degreeLT k B := Iff.rfl

def windowEquiv (k ι : Type*) [Field k] (B : ℕ) :
    window k ι B ≃ₗ[k] (ι → degreeLT k B) where
  toFun v i := ⟨v.val i, v.property i⟩
  invFun v := ⟨fun i => (v i).val, fun i => (v i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance finite_window [Fintype ι] (B : ℕ) : Module.Finite k (window k ι B) := by
  let _ := finite_caps k (fun _ : ι => B)
  exact Module.Finite.equiv (windowEquiv k ι B).symm

theorem rank_window (k ι : Type*) [Field k] [Fintype ι] (B : ℕ) :
    finrank k (window k ι B) = Fintype.card ι * B := by
  rw [(windowEquiv k ι B).finrank_eq]
  simpa using rank_caps k (fun _ : ι => B)

/-- Include all polynomial vectors into the rational-function space. -/
def embed (k ι : Type*) [Field k] : (ι → k[X]) →ₗ[k] (ι → RatFunc k) where
  toFun v i := algebraMap k[X] (RatFunc k) (v i)
  map_add' v w := by ext i; simp
  map_smul' a v := by
    ext i
    simp [Algebra.smul_def, RatFunc.algebraMap_eq_C]

@[simp] theorem embed_apply (v : ι → k[X]) (i : ι) :
    embed k ι v i = algebraMap k[X] (RatFunc k) (v i) := rfl

theorem mem_window_iff {B : ℕ} {v : ι → k[X]} :
    v ∈ window k ι B ↔ embed k ι v ∈ level k ι B := by
  simp only [mem_level, embed_apply, below_poly_iff, mem_window]

/-- Polynomial vectors translated by a common negative power. -/
def lower (k ι : Type*) [Field k] (B : ℕ) :
    (ι → k[X]) →ₗ[k] (ι → RatFunc k) :=
  ((RatFunc.X : RatFunc k) ^ B)⁻¹ • embed k ι

theorem lower_apply (B : ℕ) (v : ι → k[X]) :
    lower k ι B v = ((RatFunc.X : RatFunc k)^B)⁻¹ • embed k ι v := rfl

theorem mem_window_lower {B : ℕ} {v : ι → k[X]} :
    v ∈ window k ι B ↔ lower k ι B v ∈ level k ι 0 := by
  rw [mem_window_iff, mem_level, mem_level]
  apply forall_congr'
  intro i
  have hd : ((RatFunc.X : RatFunc k)^B).intDegree = B := by
    rw [← RatFunc.algebraMap_X, ← map_pow, RatFunc.intDegree_polynomial,
      Polynomial.natDegree_X_pow]
  have hx : ((RatFunc.X : RatFunc k)^B)⁻¹ ≠ 0 :=
    inv_ne_zero (pow_ne_zero B RatFunc.X_ne_zero)
  rw [lower_apply, Pi.smul_apply, smul_eq_mul]
  by_cases he : embed k ι v i = 0
  · rw [he, mul_zero]; simp [Below]
  simp only [Below, he, mul_ne_zero hx he, false_or, RatFunc.intDegree_mul hx he,
    RatFunc.intDegree_inv, hd]
  omega

def highPart (k ι : Type*) [Field k] (B : ℕ) :
    (ι → k[X]) →ₗ[k] ((ι → RatFunc k) ⧸ level k ι 0) :=
  (level k ι 0).mkQ ∘ₗ lower k ι B

theorem highPart_eq_zero {B : ℕ} {v : ι → k[X]} :
    highPart k ι B v = 0 ↔ v ∈ window k ι B := by
  rw [mem_window_lower, highPart, LinearMap.comp_apply, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero]

variable [Fintype ι] [DecidableEq ι]

/-- The polynomial matrix acting linearly over k. -/
def polyAct (g : Matrix ι ι k[X]) : (ι → k[X]) →ₗ[k] (ι → k[X]) :=
  g.toLin'.restrictScalars k

theorem polyAct_apply (g : Matrix ι ι k[X]) (v : ι → k[X]) :
    polyAct g v = g *ᵥ v := rfl

theorem polyAct_mul (g h : Matrix ι ι k[X]) :
    polyAct (g*h) = polyAct g ∘ₗ polyAct h := by
  ext v i
  simp only [polyAct_apply, LinearMap.comp_apply, Matrix.mulVec_mulVec]

@[simp] theorem polyAct_one :
    polyAct (1 : Matrix ι ι k[X]) = LinearMap.id := by
  apply LinearMap.ext
  intro v
  exact Matrix.one_mulVec v

theorem embed_polyAct (g : Matrix ι ι k[X]) (v : ι → k[X]) :
    embed k ι (polyAct g v) = rat g *ᵥ embed k ι v := by
  funext i
  exact (algebraMap k[X] (RatFunc k)).map_mulVec g v i

theorem lower_polyAct (B : ℕ) (g : Matrix ι ι k[X]) (v : ι → k[X]) :
    lower k ι B (polyAct g v) = rat g *ᵥ lower k ι B v := by
  rw [lower_apply, lower_apply, embed_polyAct, mulVec_smul]

theorem polyAct_window {m : ℕ} {g : Matrix ι ι k[X]}
    (h : ∀ i j, (g i j).natDegree ≤ m) (B : ℕ) :
    (window k ι B).map (polyAct g) ≤ window k ι (B + m) := by
  rintro _ ⟨v,hv,rfl⟩
  rw [mem_window_iff, embed_polyAct, Nat.cast_add]
  exact (height_rat.mpr h).mulVec (mem_window_iff.mp hv)

theorem window_lattice {B : ℕ} {g : Matrix ι ι k[X]}
    (h : ∀ i j, (g i j).natDegree ≤ B) :
    (level k ι 0).map (act (rat g)) ≤ level k ι 0 ⊔ (window k ι B).map (embed k ι) := by
  rintro _ ⟨v,hv,rfl⟩
  have hx := (height_rat.mpr h).mulVec hv
  rw [zero_add] at hx
  have he (i : ι) : ∃ p : degreeLT k B,
      Below 0 ((rat g *ᵥ v) i - algebraMap k[X] (RatFunc k) p.val) := by
    simpa using reduce_coordinate (hx i)
  choose p hp using he
  let w : ι → k[X] := fun i => (p i).val
  have hw : w ∈ window k ι B := fun i => (p i).property
  exact Submodule.mem_sup.mpr ⟨rat g *ᵥ v - embed k ι w, hp, embed k ι w,
    Submodule.mem_map.mpr ⟨w,hw,rfl⟩, sub_add_cancel _ _⟩

/-- Rank-nullity with separate ambient bounds for the image and kernel. -/
theorem rank_bound {E F : Type*} [AddCommGroup E] [Module k E] [AddCommGroup F]
    [Module k F] (f : E →ₗ[k] F) (U W : Submodule k E) (Y : Submodule k F)
    [Module.Finite k U] [Module.Finite k W] [Module.Finite k Y]
    (himage : ∀ u ∈ U, f u ∈ Y) (hker : ∀ u ∈ U, f u = 0 → u ∈ W) :
    finrank k U ≤ finrank k W + finrank k Y := by
  let g := f ∘ₗ U.subtype
  have hg : g.range ≤ Y := by
    rintro _ ⟨u,rfl⟩
    exact himage _ u.property
  let a := U.subtype ∘ₗ g.ker.subtype
  have ha : a.range ≤ W := by
    rintro _ ⟨u,rfl⟩
    exact hker _ u.val.property u.property
  have hi : Function.Injective a := fun _ _ h => Subtype.ext (Subtype.ext h)
  have hk := Submodule.finrank_mono ha
  rw [LinearMap.finrank_range_of_inj hi] at hk
  rw [← g.finrank_range_add_finrank_ker, add_comm]
  exact Nat.add_le_add hk (Submodule.finrank_mono hg)

theorem window_movement {g h : Matrix ι ι k[X]} (he : g*h = 1) (B : ℕ) :
    finrank k (window k ι B ⊔ (window k ι B).map (polyAct g) : Submodule k (ι → k[X])) ≤
      finrank k (window k ι B) + disp (rat g) := by
  let _ := finite_residues (det_data he).1
  apply rank_bound (highPart k ι B) _ _ (residues (rat g))
  · intro u hu
    obtain ⟨v,hv,w,hw,rfl⟩ := Submodule.mem_sup.mp hu
    obtain ⟨z,hz,rfl⟩ := Submodule.mem_map.mp hw
    rw [map_add, highPart_eq_zero.mpr hv, zero_add]
    refine mem_residues.mpr ⟨lower k ι B z,mem_window_lower.mp hz,?_⟩
    rw [highPart, LinearMap.comp_apply, lower_polyAct]
  · intro _ _ hz
    exact highPart_eq_zero.mp hz

end

end LiouvilleProblem.Exterior

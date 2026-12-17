module

public import Exterior.Eliminate

/-! # Dimension of the lattice displacement -/

@[expose] public section

set_option autoImplicit false

namespace LiouvilleProblem.Exterior

open Matrix Polynomial Module
noncomputable section

variable {k : Type*} [Field k] {ι : Type*}

/-- For each coordinate the number of allowed polynomial coefficients. -/
abbrev Caps (k : Type*) [Field k] (c : ι → ℕ) := ∀ i, degreeLT k (c i)

theorem finite_deg (k : Type*) [Field k] (n : ℕ) :
    Module.Finite k (degreeLT k n) :=
  Module.Finite.equiv (degreeLTEquiv k n).symm

theorem rank_deg (k : Type*) [Field k] (n : ℕ) :
    finrank k (degreeLT k n) = n := by
  rw [(degreeLTEquiv k n).finrank_eq, Module.finrank_pi, Fintype.card_fin]

theorem finite_caps [Fintype ι] (k : Type*) [Field k] (c : ι → ℕ) :
    Module.Finite k (Caps k c) := by
  let _ : ∀ i, Module.Finite k (degreeLT k (c i)) := fun i => finite_deg k (c i)
  unfold Caps
  infer_instance

theorem rank_caps [Fintype ι] (k : Type*) [Field k] (c : ι → ℕ) :
    finrank k (Caps k c) = ∑ i, c i := by
  let _ : ∀ i, Module.Finite k (degreeLT k (c i)) := fun i => finite_deg k (c i)
  unfold Caps
  rw [Module.finrank_pi_fintype]
  simp_rw [rank_deg]

/-- Include a vector of bounded polynomials in rational functions. -/
def includeCaps (k : Type*) [Field k] (c : ι → ℕ) :
    Caps k c →ₗ[k] (ι → RatFunc k) where
  toFun p i := algebraMap k[X] (RatFunc k) (p i).val
  map_add' p q := by ext i; simp
  map_smul' a p := by
    ext i
    simp [Algebra.smul_def, RatFunc.algebraMap_eq_C]

theorem includeCaps_apply {c : ι → ℕ} (p : Caps k c) (i : ι) :
    includeCaps k c p i = algebraMap k[X] (RatFunc k) (p i).val := rfl

theorem includeCaps_zero {c : ι → ℕ} {p : Caps k c}
    (h : includeCaps k c p ∈ level k ι 0) : p = 0 := by
  funext i
  apply Subtype.ext
  exact below_poly_zero_iff.mp (h i)

theorem includeCaps_inj (k : Type*) [Field k] (c : ι → ℕ) :
    Function.Injective (includeCaps k c) := by
  intro p q h
  funext i
  exact Subtype.ext (poly_inj.mp (congrFun h i))

theorem below_nat_cap {n : ℤ} (p : degreeLT k n.toNat) :
    Below n (algebraMap k[X] (RatFunc k) p.val) := by
  have h := below_poly_iff.mpr p.property
  rcases le_total 0 n with hn|hn
  · rwa [Int.toNat_of_nonneg hn] at h
  · have he := below_poly_zero_iff.mp (h.mono (m := 0) (by omega))
    exact Or.inl (poly_zero.mpr he)

theorem reduce_coordinate {n : ℤ} {x : RatFunc k} (hx : Below n x) :
    ∃ p : degreeLT k n.toNat, Below 0 (x - algebraMap k[X] (RatFunc k) p.val) := by
  obtain ⟨f,h⟩ := exists_poly_below_zero x
  have h1 := hx.mono (show n ≤ (n.toNat : ℤ) by omega)
  have h2 := h.mono (show (0 : ℤ) ≤ n.toNat by omega)
  have h3 := h1.sub h2
  rw [sub_sub_cancel] at h3
  exact ⟨⟨f, below_poly_iff.mp h3⟩, h⟩

variable [Fintype ι] [DecidableEq ι]

/-- A rational-function matrix regarded as a linear map over its constant field. -/
def act (M : Matrix ι ι (RatFunc k)) : (ι → RatFunc k) →ₗ[k] (ι → RatFunc k) :=
  M.toLin'.restrictScalars k

theorem act_apply (M : Matrix ι ι (RatFunc k)) (v : ι → RatFunc k) :
    act M v = M *ᵥ v := rfl

theorem act_mul (M N : Matrix ι ι (RatFunc k)) :
    act (M*N) = act M ∘ₗ act N := by
  ext v i
  simp only [act_apply, LinearMap.comp_apply, Matrix.mulVec_mulVec]

/-- The part of the new lattice seen modulo the initial lattice. -/
def residues (M : Matrix ι ι (RatFunc k)) :
    Submodule k ((ι → RatFunc k) ⧸ level k ι 0) :=
  (level k ι 0).map ((level k ι 0).mkQ ∘ₗ act M)

def disp (M : Matrix ι ι (RatFunc k)) : ℕ := finrank k (residues M)

theorem mem_residues {M : Matrix ι ι (RatFunc k)}
    {z : (ι → RatFunc k) ⧸ level k ι 0} :
    z ∈ residues M ↔ ∃ v ∈ level k ι 0, (level k ι 0).mkQ (M *ᵥ v) = z := Iff.rfl

/-- Residues contributed by independent polynomial caps after a bounded change of basis. -/
def capMap (P : Matrix ι ι (RatFunc k)) (c : ι → ℕ) :
    Caps k c →ₗ[k] ((ι → RatFunc k) ⧸ level k ι 0) :=
  (level k ι 0).mkQ ∘ₗ (act P ∘ₗ includeCaps k c)

theorem capMap_inj {P : Matrix ι ι (RatFunc k)} (hp : Good P) (c : ι → ℕ) :
    Function.Injective (capMap P c) := by
  obtain ⟨Y,hY,-,hy⟩ := hp.inv
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro p h
  change (level k ι 0).mkQ (P *ᵥ includeCaps k c p) = 0 at h
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h
  have he := hY.1.mulVec h
  rw [mulVec_mulVec, hy, one_mulVec] at he
  change p = 0
  exact includeCaps_zero he

theorem residues_factor {P Q : Matrix ι ι (RatFunc k)} (hp : Good P) (hq : Good Q)
    {d : ι → RatFunc k} (hd : ∀ i, d i ≠ 0) :
    residues (P * diagonal d * Q) =
      LinearMap.range (capMap P (fun i => (d i).intDegree.toNat)) := by
  let c : ι → ℕ := fun i => (d i).intDegree.toNat
  ext z
  constructor
  · intro hz
    obtain ⟨v,hv,rfl⟩ := mem_residues.mp hz
    have hQv := hq.1.mulVec hv
    let w := diagonal d *ᵥ Q *ᵥ v
    have hw (i : ι) : Below (d i).intDegree (w i) := by
      dsimp [w]
      rw [mulVec_diagonal]
      simpa using (hQv i).mul_left (le_refl (d i).intDegree)
    choose p hp' using fun i => reduce_coordinate (hw i)
    refine LinearMap.mem_range.mpr ⟨p, ?_⟩
    symm
    change (level k ι 0).mkQ _ = (level k ι 0).mkQ (P *ᵥ includeCaps k c p)
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq,
      ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_sub]
    exact hp.1.mulVec (show w - includeCaps k c p ∈ level k ι 0 from hp')
  · intro hz
    obtain ⟨p,rfl⟩ := LinearMap.mem_range.mp hz
    let w := includeCaps k c p
    let v : ι → RatFunc k := fun i => w i / d i
    have hv : v ∈ level k ι 0 := by
      intro i
      have hw : Below (d i).intDegree (w i) := below_nat_cap (p i)
      simpa [v] using hw.div (hd i)
    have hdv : diagonal d *ᵥ v = w := by
      funext i
      rw [mulVec_diagonal]
      exact mul_div_cancel₀ (w i) (hd i)
    obtain ⟨Y,hY,hy,-⟩ := hq.inv
    refine mem_residues.mpr ⟨Y *ᵥ v,hY.1.mulVec hv,?_⟩
    rw [mulVec_mulVec, mul_assoc (P * diagonal d), hy, mul_one, ← mulVec_mulVec, hdv]
    rfl

theorem disp_factor {P Q : Matrix ι ι (RatFunc k)} (hp : Good P) (hq : Good Q)
    {d : ι → RatFunc k} (hd : ∀ i, d i ≠ 0) :
    disp (P * diagonal d * Q) = ∑ i, (d i).intDegree.toNat := by
  rw [disp, residues_factor hp hq hd, LinearMap.finrank_range_of_inj (capMap_inj hp _),
    rank_caps]

theorem finite_residues_factor {P Q : Matrix ι ι (RatFunc k)} (hp : Good P) (hq : Good Q)
    {d : ι → RatFunc k} (hd : ∀ i, d i ≠ 0) :
    Module.Finite k (residues (P * diagonal d * Q)) := by
  rw [residues_factor hp hq hd]
  let _ := finite_caps k (fun i => (d i).intDegree.toNat)
  infer_instance

end

end LiouvilleProblem.Exterior

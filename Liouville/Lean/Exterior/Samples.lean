module

public import Exterior.Window

/-! # Telescoping rank bounds for sampled polynomial windows -/

@[expose] public section

set_option autoImplicit false

namespace LiouvilleProblem.Exterior

open Matrix Polynomial Module
noncomputable section

variable {k : Type*} [Field k] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Sum of the images of W by all nonempty right prefixes. -/
def samples (W : Submodule k (ι → k[X])) :
    List (Matrix ι ι k[X]) → Submodule k (ι → k[X])
  | [] => ⊥
  | g :: gs => (W ⊔ samples W gs).map (polyAct g)

instance finite_samples (W : Submodule k (ι → k[X])) [Module.Finite k W]
    (gs : List (Matrix ι ι k[X])) : Module.Finite k (samples W gs) := by
  induction gs with
  | nil => rw [samples]; infer_instance
  | cons g gs ih =>
    rw [samples]
    infer_instance

theorem rank_polyAct_map {g h : Matrix ι ι k[X]} (he : h*g = 1)
    (W : Submodule k (ι → k[X])) :
    finrank k (W.map (polyAct g)) = finrank k W := by
  have hi : Function.Injective (polyAct g) := by
    intro v w hv
    have hh := congrArg (polyAct h) hv
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← polyAct_mul, he, polyAct_one] at hh
    exact hh
  exact (Submodule.equivMapOfInjective (polyAct g) hi W).finrank_eq.symm

theorem rank_adjoin_window {g h : Matrix ι ι k[X]} (he : g*h = 1) (B : ℕ)
    {U : Submodule k (ι → k[X])} [Module.Finite k U] (hu : window k ι B ≤ U) :
    finrank k ↥(window k ι B ⊔ U.map (polyAct g)) ≤ finrank k U + disp (rat g) := by
  let W := window k ι B
  let f := polyAct g
  have he' : h*g = 1 := mul_eq_one_comm.mp he
  have hw : finrank k (W.map f) = finrank k W := rank_polyAct_map he' W
  have hx : finrank k (U.map f) = finrank k U := rank_polyAct_map he' U
  have hw' := W.finrank_sup_add_finrank_inf_eq (W.map f)
  have hx' := W.finrank_sup_add_finrank_inf_eq (U.map f)
  have hinf : finrank k ↥(W ⊓ W.map f) ≤ finrank k ↥(W ⊓ U.map f) :=
    Submodule.finrank_mono (inf_le_inf le_rfl (Submodule.map_mono hu))
  have hmove : finrank k ↥(W ⊔ W.map f) ≤ finrank k W + disp (rat g) :=
    window_movement he B
  change finrank k ↥(W ⊔ U.map f) ≤ _
  omega

/-- Upper bound for the rank of all the sampled windows including the initial window. -/
theorem samples_upper (B : ℕ) (gs : List (Matrix ι ι k[X]))
    (hg : ∀ g ∈ gs, ∃ h, g*h = 1) :
    finrank k ↥(window k ι B ⊔ samples (window k ι B) gs) ≤
      Fintype.card ι * B + (gs.map (fun g => disp (rat g))).sum := by
  induction gs with
  | nil => rw [samples, sup_bot_eq, rank_window]; simp
  | cons g gs ih =>
    obtain ⟨h,he⟩ := hg g List.mem_cons_self
    have hi := ih (fun x hx => hg x (List.mem_cons_of_mem _ hx))
    rw [samples, List.map_cons, List.sum_cons]
    exact (rank_adjoin_window he B le_sup_left).trans (by omega)

theorem samples_upper_extra (B : ℕ) (gs : List (Matrix ι ι k[X]))
    (hg : ∀ g ∈ gs, ∃ h, g*h = 1) :
    finrank k (window k ι B) + finrank k (samples (window k ι B) gs) ≤
      2 * (Fintype.card ι * B) + (gs.map (fun g => disp (rat g))).sum := by
  have he := (Submodule.finrank_mono le_sup_right).trans (samples_upper B gs hg)
  rw [rank_window]
  omega

theorem map_compat (g : Matrix ι ι k[X]) (W : Submodule k (ι → k[X])) :
    (W.map (embed k ι)).map (act (rat g)) = (W.map (polyAct g)).map (embed k ι) := by
  rw [← Submodule.map_comp, ← Submodule.map_comp]
  congr 1
  apply LinearMap.ext
  intro v
  exact (embed_polyAct g v).symm

/-- The final short gap is allowed even though no observation is made after it. -/
theorem samples_lattice (B : ℕ) (gs : List (Matrix ι ι k[X])) (z : Matrix ι ι k[X])
    (hg : ∀ g ∈ gs, ∀ i j, (g i j).natDegree ≤ B)
    (hz : ∀ i j, (z i j).natDegree ≤ B) :
    (level k ι 0).map (act (rat (gs.prod * z))) ≤
      level k ι 0 ⊔ (window k ι B ⊔ samples (window k ι B) gs).map (embed k ι) := by
  induction gs with
  | nil =>
    rw [List.prod_nil, one_mul, samples, sup_bot_eq]
    exact window_lattice hz
  | cons g gs ih =>
    rw [List.prod_cons, mul_assoc, rat_mul, act_mul, Submodule.map_comp]
    apply le_trans (Submodule.map_mono (ih (fun x hx => hg x (List.mem_cons_of_mem _ hx))))
    rw [Submodule.map_sup, map_compat, samples]
    conv_rhs => rw [Submodule.map_sup, ← sup_assoc]
    exact sup_le_sup (window_lattice (hg g List.mem_cons_self)) le_rfl

theorem samples_lower (B : ℕ) (gs : List (Matrix ι ι k[X])) (z : Matrix ι ι k[X])
    (hg : ∀ g ∈ gs, ∀ i j, (g i j).natDegree ≤ B)
    (hz : ∀ i j, (z i j).natDegree ≤ B) :
    disp (rat (gs.prod * z)) ≤ finrank k ↥(window k ι B ⊔ samples (window k ι B) gs) := by
  let W := window k ι B ⊔ samples (window k ι B) gs
  let A := level k ι 0
  have he : residues (rat (gs.prod * z)) ≤ (W.map (embed k ι)).map A.mkQ := by
    intro x hx
    obtain ⟨v,hv,rfl⟩ := mem_residues.mp hx
    have hv' := samples_lattice B gs z hg hz
      (Submodule.mem_map.mpr ⟨v,hv,rfl⟩)
    obtain ⟨a,ha,w,hw,ha'⟩ := Submodule.mem_sup.mp hv'
    refine Submodule.mem_map.mpr ⟨w,hw,?_⟩
    change A.mkQ w = A.mkQ (act (rat (gs.prod * z)) v)
    have hz : A.mkQ a = 0 := (Submodule.Quotient.mk_eq_zero A).mpr ha
    rw [← ha', map_add, hz, zero_add]
  exact (Submodule.finrank_mono he).trans
    ((Submodule.finrank_map_le _ _).trans (Submodule.finrank_map_le _ _))

theorem samples_lower_extra (B : ℕ) (gs : List (Matrix ι ι k[X])) (z : Matrix ι ι k[X])
    (hg : ∀ g ∈ gs, ∀ i j, (g i j).natDegree ≤ B)
    (hz : ∀ i j, (z i j).natDegree ≤ B) :
    disp (rat (gs.prod * z)) ≤
      finrank k (window k ι B) + finrank k (samples (window k ι B) gs) := by
  have he := (window k ι B).finrank_sup_add_finrank_inf_eq (samples (window k ι B) gs)
  apply (samples_lower B gs z hg hz).trans
  omega

end

end LiouvilleProblem.Exterior

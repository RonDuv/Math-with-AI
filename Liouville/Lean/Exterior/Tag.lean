module

public import Exterior.Stream

/-! # A single tagged column and a finite register -/

@[expose] public section

set_option autoImplicit false

namespace LiouvilleProblem.Exterior

open Matrix Polynomial Module
noncomputable section

variable {A k ι V : Type} [Field k] (E : Type) [Field E] [AddCommGroup V] [Module E V]

def tag (V : Type) [Zero V] : E × V := (1,0)

theorem tag_ne (V : Type) [Zero V] : tag E V ≠ 0 :=
  fun h => one_ne_zero (congrArg Prod.fst h)

variable {E}

/-- Encoding a translation and a linear action together by one block matrix. -/
def tagged (v : V) (f : Module.End E V) : Module.End E (E × V) where
  toFun x := (x.1,x.1 • v + f x.2)
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, add_smul, map_add, Prod.mk_add_mk]
    rw [add_add_add_comm]
  map_smul' a x := by
    simp [smul_add, mul_smul]

theorem tagged_apply (v : V) (f : Module.End E V) (a : E) (w : V) :
    tagged v f (a,w) = (a,a • v + f w) := rfl

def plane (U : Submodule E V) : Submodule E (E × V) :=
  (⊤ : Submodule E E).prod U

@[simp] theorem mem_plane {U : Submodule E V} {x : E × V} :
    x ∈ plane U ↔ x.2 ∈ U := by simp [plane, Submodule.mem_prod]

theorem plane_bot :
    plane (⊥ : Submodule E V) = Submodule.span E {tag E V} := by
  ext x
  rw [mem_plane, Submodule.mem_bot, Submodule.mem_span_singleton]
  constructor
  · intro h
    refine ⟨x.1,?_⟩
    exact Prod.ext (mul_one _) ((smul_zero _).trans h.symm)
  · rintro ⟨a,rfl⟩
    exact smul_zero _

theorem plane_rank (U : Submodule E V) [Module.Finite E U] :
    finrank E (plane U) = 1 + finrank E U := by
  rw [plane, (Submodule.prodEquiv _ _).finrank_eq, finrank_prod]
  simp

theorem plane_step (v : V) (f : Module.End E V) (U : Submodule E V) :
    (plane U).map (tagged v f) ⊔ Submodule.span E {tag E V} =
      plane (Submodule.span E {v} ⊔ U.map f) := by
  refine le_antisymm (sup_le ?_ ?_) ?_
  · rintro _ ⟨⟨a,u⟩,hu,rfl⟩
    rw [tagged_apply, mem_plane]
    exact Submodule.add_mem_sup (Submodule.mem_span_singleton.mpr ⟨a,rfl⟩)
      (Submodule.mem_map.mpr ⟨u,mem_plane.mp hu,rfl⟩)
  · rw [Submodule.span_singleton_le_iff_mem, mem_plane]
    exact Submodule.zero_mem _
  · rintro ⟨a,w⟩ hw
    obtain ⟨x,hx,y,hy,he⟩ := Submodule.mem_sup.mp (mem_plane.mp hw)
    obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp hx
    obtain ⟨u,hu,rfl⟩ := Submodule.mem_map.mp hy
    refine Submodule.mem_sup.mpr ⟨tagged v f (b,u),Submodule.mem_map.mpr
      ⟨(b,u),mem_plane.mpr hu,rfl⟩,(a-b) • tag E V,Submodule.mem_span_singleton.mpr
      ⟨a-b,rfl⟩,?_⟩
    change b • v + f u = w at he
    simp [tagged_apply,tag,he]

variable [Algebra E k]

def storeF (E k ι : Type) [Field E] [Field k] [Algebra E k] (M : ℕ) :
    (ι → k[X]) →ₗ[E] Tape k ι M := (store k ι M).restrictScalars E

theorem storeF_rank {M : ℕ} {U : Submodule E (ι → k[X])} (h : U ≤ win E k ι M) :
    finrank E (U.map (storeF E k ι M)) = finrank E U := by
  let f := storeF E k ι M ∘ₗ U.subtype
  have hi : Function.Injective f := by
    intro v w hv
    apply Subtype.ext
    apply sub_eq_zero.mp
    exact store_inj_window (h (U.sub_mem v.property w.property)) (by
      rw [map_sub]
      exact sub_eq_zero.mpr hv)
  have hh := LinearMap.finrank_range_of_inj hi
  unfold f at hh
  rw [LinearMap.range_comp, Submodule.range_subtype] at hh
  exact hh

variable [Fintype ι] [DecidableEq ι] (E) {W : ℕ}

def stepLinear (M : ℕ) (g : A → Matrix ι ι k[X]) (a : Activity A k ι W) :
    Module.End E (E × Tape k ι M) :=
  match a with
  | .inl b => tagged 0 ((tapeAct M (g b)).restrictScalars E)
  | .inr w => tagged (storeF E k ι M w.val) LinearMap.id

theorem stepLinear_plane (M : ℕ) (g : A → Matrix ι ι k[X]) (a : Activity A k ι W)
    (l : List (Activity A k ι W)) :
    (plane ((shots E g l).map (storeF E k ι M))).map (stepLinear E M g a) ⊔
        Submodule.span E {tag E (Tape k ι M)} =
      plane ((shots E g (a::l)).map (storeF E k ι M)) := by
  cases a with
  | inl a =>
    rw [stepLinear, plane_step, shots, Submodule.span_zero_singleton, bot_sup_eq,
      ← Submodule.map_comp, ← Submodule.map_comp, storeF, polyF,
      ← LinearMap.restrictScalars_comp, ← LinearMap.restrictScalars_comp, store_comp]
  | inr w =>
    rw [stepLinear, plane_step, shots, Submodule.map_sup, Submodule.map_span, Set.image_singleton,
      Submodule.map_id]

variable [CharP E 2] {g : A → Matrix ι ι k[X]}

theorem stepLinear_involutive (M : ℕ) (hs : ∀ a, g a * g a = 1)
    (a : Activity A k ι W) : Function.Involutive (stepLinear E M g a) := by
  rintro ⟨b,u⟩
  cases a with
  | inl a =>
    simp only [stepLinear, tagged_apply, smul_zero, zero_add, LinearMap.restrictScalars_apply]
    change (_, (tapeAct M (g a) * tapeAct M (g a)) u) = _
    rw [← tapeAct_mul, hs, tapeAct_one]
    rfl
  | inr w =>
    simp only [stepLinear, tagged_apply, LinearMap.id_apply, ← add_assoc, ← add_smul,
      CharTwo.add_self_eq_zero, zero_smul, zero_add]

def step (M : ℕ) (hs : ∀ a, g a * g a = 1) (a : Activity A k ι W) :
    (E × Tape k ι M) ≃ₗ[E] (E × Tape k ι M) :=
  LinearEquiv.ofInvolutive _ (stepLinear_involutive E M hs a)

theorem step_sq (M : ℕ) (hs : ∀ a, g a * g a = 1) (a : Activity A k ι W) :
    step E M hs a * step E M hs a = 1 := by
  apply LinearEquiv.ext
  exact stepLinear_involutive E M hs a

theorem step_plane (M : ℕ) (hs : ∀ a, g a * g a = 1) (a : Activity A k ι W)
    (l : List (Activity A k ι W)) :
    (plane ((shots E g l).map (storeF E k ι M))).map (step E M hs a).toLinearMap ⊔
        Submodule.span E {tag E (Tape k ι M)} =
      plane ((shots E g (a::l)).map (storeF E k ι M)) :=
  stepLinear_plane E M g a l

end

end LiouvilleProblem.Exterior

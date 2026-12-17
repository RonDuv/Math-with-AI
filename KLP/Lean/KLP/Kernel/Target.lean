import KLP.Kernel.Atom
import KLP.Kernel.Representatives

/-! The target factor obtained by freezing a compact source representative.
It has uniform first differences in the frozen source, the increment and
the target point. -/

open KLP.Haar KLP.Shell KLP.Exterior Set
open scoped KLP.Haar.Borel Pointwise

set_option autoImplicit false
noncomputable section

namespace KLP.Kernel

variable {Γ : Subgroup (G 7)} [DiscreteTopology Γ] [CompactSpace (Z Γ)]
  {A D R L : ℝ} {K : Set (G 7)} {τ : positive 7 →* ℂ}

def target (C : Cutoffs Γ) (τ : positive 7 →* ℂ) (w : Walk Γ R L)
    (x : G 7) (p : positive 7) (y : Z Γ) : ℂ :=
  period Γ (atom C τ w x p) y

theorem target_eq (C : Cutoffs Γ) (τ : positive 7 →* ℂ) (w : Walk Γ R L)
    (x : G 7) (p : positive 7) (y : Z Γ) :
    target C τ w x p y = τ p * period Γ (C.repWeight w.p x p) y := by
  rw [target, period, period, ← tsum_mul_left]
  refine tsum_congr fun γ => ?_
  rw [atom, Cutoffs.repWeight, mul_left_comm]

theorem continuous_target (C : Cutoffs Γ) (w : Walk Γ R L) (hτ : Continuous τ) (x : G 7) :
    Continuous (fun a : positive 7 × Z Γ => target C τ w x a.1 a.2) := by
  simp only [target_eq]
  have hc : Continuous (fun a : positive 7 × Z Γ => ((x,a.1),a.2)) :=
    (continuous_const.prodMk continuous_fst).prodMk continuous_snd
  have hd := (C.continuous_target w.continuous_p).comp hc
  dsimp only [Function.comp_def] at hd
  exact (hτ.comp continuous_fst).mul hd

theorem target_compact (C : Cutoffs Γ) (τ : positive 7 →* ℂ) (w : Walk Γ R L)
    (x : G 7) : ∃ U : Set (positive 7), IsCompact U ∧
      ∀ p y, target C τ w x p y ≠ 0 → p ∈ U := by
  let T := ({x⁻¹} : Set (G 7)) * tsupport w.p * tsupport C.ξ
  have ht : IsCompact T := (isCompact_singleton.mul w.compact_p).mul C.compact_ξ
  refine ⟨_, (positive_closed 7).isClosedEmbedding_subtypeVal.isCompact_preimage ht,
    fun p y h => ?_⟩
  obtain ⟨b,_,hb⟩ := exists_rep_ne_zero Γ (f := atom C τ w x p) h
  have hbξ := atom_support C τ w x p hb
  have hw : x * p.val * b⁻¹ ∈ tsupport w.p :=
    subset_tsupport _ fun he => hb (by simp [atom, he])
  exact ⟨x⁻¹ * (x * p.val * b⁻¹),
    ⟨_,mem_singleton _,_,hw,rfl⟩,b,hbξ,by
      dsimp only
      rw [mul_assoc,inv_mul_cancel_right, inv_mul_cancel_left]⟩

def source (C : Cutoffs Γ) (x : G 7) : ℂ := C.sourceWeight (pPart x)

theorem local_eq (C : Cutoffs Γ) (τ : positive 7 →* ℂ) (w : Walk Γ R L)
    (x : G 7) (p : positive 7) (y : Z Γ) :
    C.localKernel τ w.p x p y = source C x * target C τ w x p y := by
  rw [Cutoffs.localKernel, target_eq, source, mul_assoc]

theorem source_support (C : Cutoffs Γ) :
    Function.support (source C) ⊆ pPart ⁻¹' tsupport C.χ := by
  intro x hx
  exact subset_tsupport _ fun he => hx (by simp [source, Cutoffs.sourceWeight, he])

structure TargetBound (K : Set (G 7)) (R L D : ℝ)
    (F : G 7 → positive 7 → Z Γ → ℂ) : Prop where
  one_le : 1 ≤ D
  shell : ∀ x ∈ K, ∀ p y, F x p y ≠ 0 → ‖kappa p.val - center R‖ ≤ L + D
  pair : ∀ x ∈ K, ∀ x' ∈ K, ∀ p y, ∀ {u v : positive 7} {h : G 7},
    inc u.val ≤ 1 → inc v.val ≤ 1 → inc h ≤ 1 →
      PairEst D (damped R L p) (‖flat x' - flat x‖ + inc u.val + inc v.val + inc h)
        (F x p y) (F x' (u*p*v) (zAct y h))

namespace TargetBound
omit [DiscreteTopology Γ] [CompactSpace (Z Γ)]

variable {F : G 7 → positive 7 → Z Γ → ℂ} (H : TargetBound K R L D F)
include H

theorem pos : 0 < D := zero_lt_one.trans_le H.one_le

theorem bound {x : G 7} (hx : x ∈ K) (p : positive 7) (y : Z Γ) :
    ‖F x p y‖ ≤ D * damped R L p :=
  (H.pair _ hx _ hx p y (u := 1) (v := 1) (h := 1)
    (by simp) (by simp) (by simp)).val

theorem diff_x {x x' : G 7} (hx : x ∈ K) (hx' : x' ∈ K) (p : positive 7) (y : Z Γ) :
    ‖F x' p y - F x p y‖ ≤ D * damped R L p * ‖flat x' - flat x‖ := by
  simpa only [Subgroup.coe_one, inc_one, add_zero, one_mul, mul_one, zAct_one] using
    (H.pair _ hx _ hx' p y (u := 1) (v := 1) (h := 1)
      (by simp) (by simp) (by simp)).diff

theorem freeze {x : G 7} (hx : x ∈ K) :
    KernelBound R L D (fun _ => F x) := by
  refine ⟨H.one_le, fun _ => H.shell _ hx, fun _ p y g h u v hg hu hv hh => ?_⟩
  refine (H.pair _ hx _ hx p y hu hv hh).enlarge ?_
  rw [sub_self, norm_zero]
  exact add_le_add (add_le_add (add_le_add (inc_nonneg _) le_rfl) le_rfl) le_rfl

end TargetBound

theorem exists_target_bounds {C : Cutoffs Γ} (hC : RegularCutoffs Γ C)
    (A : ℝ) (hK : IsCompact K) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ {R L : ℝ} {w : Walk Γ R L}, Bounds w A →
      ∀ {τ : positive 7 →* ℂ}, UnitPhase τ A → TargetBound K R L D (target C τ w) := by
  obtain ⟨r⟩ := Reps.exists_reps Γ C.compact_ξ
  obtain ⟨H,hH⟩ := exists_offset_bounds (hK.union (r.compact.union C.compact_ξ))
  obtain ⟨B,hB,hb⟩ := flatLip_pairs hC.ξ r.compact
  let D := max H (r.s.card * (atomRate A H B * r.B))
  have hd : H ≤ D := le_max_left _ _
  have he : 1 ≤ D := hH.one_le.trans hd
  refine ⟨D, he, fun {R L w} hw {τ} hτ => ⟨he,?_,?_⟩⟩
  · intro x hx p y h
    obtain ⟨b,_,hb⟩ := exists_rep_ne_zero Γ (f := atom C τ w x p) h
    exact (atom_shell hH (Or.inl hx) (Or.inr (Or.inr (atom_support C τ w x p hb))) hb).trans
      (add_le_add le_rfl hd)
  intro x hx x' hx' p y u v h hu hv hh
  obtain ⟨b,hb',h1,h2⟩ := r.pair (E := ℂ) y hh
  have hu' := inc_nonneg u.val
  have hv' := inc_nonneg v.val
  have hh' := inc_nonneg h
  rw [target, target, h1 _ (atom_support C τ w x p), h2 _ (atom_support C τ w x' _)]
  refine PairEst.mono (D := r.s.card * (atomRate A H B * r.B))
    (PairEst.sum ?_) (damped_nonneg _ _ _) (by positivity) (le_max_right _ _)
  intro γ hγ
  obtain ⟨hk,hk',hm⟩ := hb' _ hγ
  refine (atom_pair hH hw hτ (Or.inl hx) (Or.inl hx') (Or.inr (Or.inl hk))
    (Or.inr (Or.inl hk')) (hb _ hk _ hk') p hu hv).scale r.one_le ?_
  rw [mul_add]
  exact add_le_add (le_mul_of_one_le_left (by positivity) r.one_le) hm

end KLP.Kernel

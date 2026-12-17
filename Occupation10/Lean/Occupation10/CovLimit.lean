import Occupation10.CovFrame
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.SpecificLimits.Basic

/-! Scalar ultralimits of Gram forms on bounded sequences. -/
set_option autoImplicit false
open Filter
open scoped Classical Topology InnerProductSpace
namespace Occupation10.Cov
noncomputable section

abbrev U : Filter ℕ := ↑(Ultrafilter.of (atTop : Filter ℕ))

def err (n : ℕ) : ℝ := 1 / ((n:ℝ) + 1)

theorem err_pos (n : ℕ) : 0 < err n := by unfold err; positivity

theorem err_le (n : ℕ) : err n ≤ 1 := by
  rw [err, div_le_iff₀ (by positivity)]
  simp

theorem err_tends : Tendsto err U (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat.mono_left (Ultrafilter.of_le _)

theorem zero_of_err {f : ℕ → ℝ} {a C : ℝ} (hf : Tendsto f U (𝓝 a))
    (h : ∀ n, |f n| ≤ C * err n) : a = 0 := by
  have h' := le_of_tendsto_of_tendsto' hf.abs (err_tends.const_mul C) h
  rw [mul_zero] at h'
  exact abs_nonpos_iff.mp h'

theorem lim_bounded (f : ℕ → ℝ) (C : ℝ) (h : ∀ n, |f n| ≤ C) :
    Tendsto f U (𝓝 (limUnder U f)) := by
  apply tendsto_nhds_limUnder
  let u := Ultrafilter.of (atTop : Filter ℕ)
  have hm : Set.Icc (-C) C ∈ u.map f := by
    change ∀ᶠ n in (u : Filter ℕ), f n ∈ Set.Icc (-C) C
    exact Eventually.of_forall fun n => abs_le.mp (h n)
  obtain ⟨x, _, hx⟩ := isCompact_Icc.ultrafilter_le_nhds' (u.map f) hm
  exact ⟨x, hx⟩

theorem tendsto_avg {ι : Type} {f : ι → ℕ → ℝ} {a : ι → ℝ} (S : Finset ι)
    (h : ∀ i ∈ S, Tendsto (f i) U (𝓝 (a i))) :
    Tendsto (fun n => avg S (fun i => f i n)) U (𝓝 (avg S a)) :=
  (tendsto_finsetSum S h).div_const _

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def bounded (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    Submodule ℝ (ℕ → E) where
  carrier := {x | ∃ c : ℝ, ∀ n, ‖x n‖ ≤ c}
  add_mem' := by
    rintro x y ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a+b, fun n => (norm_add_le _ _).trans (add_le_add (ha n) (hb n))⟩
  zero_mem' := ⟨0, by simp⟩
  smul_mem' := by
    rintro c x ⟨a, ha⟩
    refine ⟨‖c‖*a, fun n => ?_⟩
    rw [Pi.smul_apply, norm_smul]
    exact mul_le_mul_of_nonneg_left (ha n) (norm_nonneg _)

abbrev Seq (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] := ↥(bounded E)

theorem exists_bound (x : Seq E) : ∃ c : ℝ, 0 ≤ c ∧ ∀ n, ‖x.val n‖ ≤ c := by
  obtain ⟨C, h⟩ := x.prop
  exact ⟨C, (norm_nonneg _).trans (h 0), h⟩

structure Forms (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  term : ℕ → Gram E
  bound : ∀ n x y, |(term n).pair x y| ≤ ‖x‖ * ‖y‖

namespace Forms
variable (F : Forms E)

theorem raw_limit (x y : Seq E) :
    Tendsto (fun n => (F.term n).pair (x.val n) (y.val n)) U
      (𝓝 (limUnder U (fun n => (F.term n).pair (x.val n) (y.val n)))) := by
  obtain ⟨a, ha, hx⟩ := exists_bound x
  obtain ⟨b, _, hy⟩ := exists_bound y
  exact lim_bounded _ (a*b) fun n => (F.bound n _ _).trans
    (mul_le_mul (hx n) (hy n) (norm_nonneg _) ha)

def limit : Gram (Seq E) where
  pair x y := limUnder U (fun n => (F.term n).pair (x.val n) (y.val n))
  symm x y := by
    congr 1
    exact funext fun n => (F.term n).symm _ _
  add x y z := by
    apply Tendsto.limUnder_eq
    apply ((F.raw_limit x z).add (F.raw_limit y z)).congr'
    exact Eventually.of_forall fun n => ((F.term n).add _ _ _).symm
  smul c x y := by
    apply Tendsto.limUnder_eq
    apply ((F.raw_limit x y).const_mul c).congr'
    exact Eventually.of_forall fun n => ((F.term n).smul _ _ _).symm
  pos x := ge_of_tendsto' (F.raw_limit x x) fun n => (F.term n).pos _

theorem lim_pair (x y : Seq E) :
    Tendsto (fun n => (F.term n).pair (x.val n) (y.val n)) U (𝓝 (F.limit.pair x y)) :=
  F.raw_limit x y

theorem lim_q (x : Seq E) :
    Tendsto (fun n => (F.term n).q (x.val n)) U (𝓝 (F.limit.q x)) :=
  F.raw_limit x x

def innerForms (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : Forms E where
  term _ := {
    pair x y := ⟪x,y⟫_ℝ
    symm x y := real_inner_comm y x
    add x y z := inner_add_left x y z
    smul c x y := real_inner_smul_left x y c
    pos _ := real_inner_self_nonneg
  }
  bound _ x y := abs_real_inner_le_norm x y

abbrev base (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  (innerForms E).limit

theorem lim_inner (x y : Seq E) :
    Tendsto (fun n => ⟪x.val n, y.val n⟫_ℝ) U (𝓝 ((base E).pair x y)) :=
  (innerForms E).lim_pair x y

theorem lim_norm (x : Seq E) :
    Tendsto (fun n => ‖x.val n‖^2) U (𝓝 ((base E).q x)) := by
  simpa only [Gram.q, real_inner_self_eq_norm_sq] using lim_inner x x

theorem q_bound (n : ℕ) (x : E) : (F.term n).q x ≤ ‖x‖^2 := by
  rw [sq]
  exact (le_abs_self _).trans (F.bound n x x)

theorem limit_le (x : Seq E) : F.limit.q x ≤ (base E).q x :=
  le_of_tendsto_of_tendsto' (F.lim_q x) (lim_norm x) fun n => F.q_bound n _

theorem near (n : ℕ) (w : E) (hw : ‖w‖ = 1) (u : E) (c : ℝ) :
    ∃ v : E, ‖v‖ = 1 ∧ ∀ x : E,
      (F.term n).q x - c * ⟪x,u⟫_ℝ^2 ≤
      ((F.term n).q v - c * ⟪v,u⟫_ℝ^2 + err n) * ‖x‖^2 := by
  let f (x : E) := (F.term n).q x - c * ⟪x,u⟫_ℝ^2
  let R : Set ℝ := f '' {v : E | ‖v‖ = 1}
  have hR : R.Nonempty := ⟨_, w, hw, rfl⟩
  have hb : BddAbove R := by
    refine ⟨1 + |c| * ‖u‖^2, ?_⟩
    rintro _ ⟨x, (hx : ‖x‖ = 1), rfl⟩
    have h1 := F.q_bound n x
    have h2 := abs_real_inner_le_norm x u
    rw [hx, one_mul] at h2
    have h3 : ⟪x,u⟫_ℝ^2 ≤ ‖u‖^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h2 2
    rw [hx, one_pow] at h1
    unfold f
    linarith only [h1, mul_le_mul_of_nonneg_left h3 (abs_nonneg c),
      mul_le_mul_of_nonneg_right (neg_le_abs c) (sq_nonneg ⟪x,u⟫_ℝ)]
  obtain ⟨_, ⟨v, hv, rfl⟩, hv'⟩ :=
    exists_lt_of_lt_csSup hR (sub_lt_self (sSup R) (err_pos n))
  refine ⟨v, hv, fun x => ?_⟩
  by_cases h : x = 0
  · simp [h, Gram.q]
  have hn := norm_ne_zero_iff.mpr h
  have hx : ‖‖x‖⁻¹ • x‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hn]
  have hle : f (‖x‖⁻¹ • x) ≤ f v + err n :=
    (le_csSup hb (show f (‖x‖⁻¹ • x) ∈ R from ⟨_, hx, rfl⟩)).trans (by linarith)
  calc
    _ = f (‖x‖⁻¹ • x) * ‖x‖^2 := by
      unfold f
      rw [Gram.q_smul, real_inner_smul_left]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hle (sq_nonneg _)

theorem best (w : E) (hw : ‖w‖ = 1) (u : Seq E) (c : ℝ) :
    ∃ v, (base E).q v = 1 ∧ ∀ x,
      F.limit.q x - c * ((base E).pair x u)^2 ≤
      (F.limit.q v - c * ((base E).pair v u)^2) * (base E).q x := by
  choose v hv hle using fun n => F.near n w hw (u.val n) c
  let V : Seq E := ⟨v, 1, fun n => (hv n).le⟩
  have hV : (base E).q V = 1 := by
    apply tendsto_nhds_unique (lim_norm V)
    change Tendsto (fun n => ‖v n‖^2) U (𝓝 1)
    simpa only [hv, one_pow] using
      (tendsto_const_nhds (x := (1:ℝ)) (f := U))
  refine ⟨V, hV, fun x => ?_⟩
  have h1 := (F.lim_q x).sub (((lim_inner x u).pow 2).const_mul c)
  have h2 := (((F.lim_q V).sub (((lim_inner V u).pow 2).const_mul c)).add err_tends).mul
    (lim_norm x)
  rw [add_zero] at h2
  exact le_of_tendsto_of_tendsto' h1 h2 fun n => hle n (x.val n)

end Forms
end
end Occupation10.Cov

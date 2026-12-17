import Occupation10.CovAction

/-! Extract the invariant plane from two variational maxima. -/

set_option autoImplicit false
open scoped Classical
namespace Occupation10.Cov
noncomputable section

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℝ V]
  {S : Finset G} {B D : Gram V} {P : Action S B}

/-- If a finite average attains an upper bound, every term attains it. -/
theorem eq_of_avg (hS : Marks S) {f : G → ℝ} {c : ℝ} (he : avg S f = c)
    (hle : ∀ s ∈ S, f s ≤ c) : ∀ s ∈ S, f s = c := by
  have hp : (0 : ℝ) < S.card := by exact_mod_cast hS.1.card_pos
  have h0 : ∑ s ∈ S, (f s - c) = 0 := by
    unfold avg at he
    rw [Finset.sum_sub_distrib, (div_eq_iff hp.ne').mp he, Finset.sum_const, nsmul_eq_mul]
    ring
  have h := (Finset.sum_eq_zero_iff_of_nonpos (fun s hs => sub_nonpos.mpr (hle s hs))).mp h0
  exact fun s hs => sub_eq_zero.mp (h s hs)

/-- The axioms retained from a sequence of failed block estimates. -/
structure Bad (P : Action S B) (D : Gram V) : Prop where
  le : ∀ x, D.q x ≤ B.q x
  trace : B.Trace3 D
  stat : ∀ x, avg S (fun s => D.q (P.A s x)) = D.q x
  energy : avg S (fun s => B.q (P.b s)) = 1
  large : (2:ℝ)/5 ≤ avg S (fun s => D.q (P.b s))
  best : ∀ (u : V) (c : ℝ), ∃ v, B.q v = 1 ∧ ∀ x,
    D.q x - c * (B.pair x u)^2 ≤ (D.q v - c * (B.pair v u)^2) * B.q x

namespace Bad
variable (h : Bad P D)
include h

theorem lower {c : ℝ} (hle : ∀ s ∈ S, D.q (P.b s) ≤ c * B.q (P.b s)) : 2 / 5 ≤ c := by
  apply h.large.trans
  calc
    _ ≤ avg S (fun s => c * B.q (P.b s)) :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum hle) (by positivity)
    _ = c * avg S (fun s => B.q (P.b s)) := by rw [avg, avg, ← Finset.mul_sum, mul_div_assoc]
    _ = c := by rw [h.energy, mul_one]

theorem line (hS : Marks S) (hn : ¬ Indicable G) (u : V)
    (hu : B.q u = 1) (hmax : ∀ x, D.q x ≤ D.q u * B.q x)
    (β : ℝ) (hβ : β < 2 / 5)
    (hres : ∀ x, D.q x - D.q u * (B.pair x u)^2 ≤ β * B.q x) : False := by
  have hLam : 2 / 5 ≤ D.q u := h.lower (fun s _ => hmax _)
  have he := B.eigen D (u := u) (a := D.q u) (h := hmax) (he := by rw [hu, mul_one])
  have heq := eq_of_avg hS (h.stat u) (fun s _ => by
    simpa only [P.q_act, hu, mul_one] using hmax (P.A s u))
  have hrow : ∀ s ∈ S, P.Row u 0 s u ∧ P.Row u 0 s 0 := by
    intro s hs
    refine ⟨P.line_row u s hu ?_, by intro; simp⟩
    let x := P.A s⁻¹ u
    have hx : B.q x = 1 := (P.q_act s⁻¹ u).trans hu
    have hd : D.q x = D.q u := heq s⁻¹ (hS.2.1 s hs)
    let y := x - (B.pair x u) • u
    have hy : B.pair y u = 0 := by simp [y, B.smul, show B.pair u u = 1 from hu]
    have hy' := hres y
    rw [hy, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero] at hy'
    unfold y at hy'
    rw [B.proj _ _ hu, B.q_residual _ _ _ _ hu he, hd, hx] at hy'
    have hle := B.bessel x u hu
    rw [hx] at hle
    change B.q x = (B.pair x u)^2
    rw [hx]
    by_contra hh
    have hp := mul_pos (sub_pos.mpr (hβ.trans_le hLam)) (sub_pos.mpr (lt_of_le_of_ne hle (Ne.symm hh)))
    linarith only [hy', hp]
  have hv := P.vanish u 0 hS hn hu (Or.inl rfl) (B.zero_right u) hrow
  apply hβ.not_ge
  apply h.lower
  intro s _
  simpa only [(hv s).1, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero] using hres (P.b s)

theorem plane (hS : Marks S) (hn : ¬ Indicable G) (u v : V)
    (hu : B.q u = 1) (hv : B.q v = 1) (ho : B.pair u v = 0)
    (hLam : 2 / 5 ≤ D.q u) (hβ : 2 / 5 ≤ D.q v)
    (he : ∀ x, D.pair u x = D.q u * B.pair u x)
    (he' : ∀ x, D.pair v x = D.q v * B.pair v x) : False := by
  let f (s : G) := D.q (P.A s u) + D.q (P.A s v)
  have hf : avg S f = D.q u + D.q v := by
    unfold f avg
    rw [Finset.sum_add_distrib, add_div]
    exact congrArg₂ (· + ·) (h.stat u) (h.stat v)
  let loss (x : V) := B.q x - (B.pair x u)^2 - (B.pair x v)^2
  have hnonneg (x : V) : 0 ≤ loss x := by
    unfold loss
    linarith [B.bessel2 x u v hu hv ho]
  have hgap (s : G) : f s + (loss (P.A s u) + loss (P.A s v))/5 ≤ D.q u + D.q v := by
    have h1 := B.q_bound D (P.A s u) u v h.trace h.le hu hv ho he he'
    have h2 := B.q_bound D (P.A s v) u v h.trace h.le hu hv ho he he'
    have r1 := B.bessel2 u (P.A s u) (P.A s v) (by simp [hu]) (by simp [hv])
      (by rw [P.isom, ho])
    have r2 := B.bessel2 v (P.A s u) (P.A s v) (by simp [hu]) (by simp [hv])
      (by rw [P.isom, ho])
    rw [B.symm u, B.symm u, hu] at r1
    rw [B.symm v, B.symm v, hv] at r2
    have c1 : 0 ≤ D.q u - (1 - D.q u - D.q v) - 1/5 := by linarith
    have c2 : 0 ≤ D.q v - (1 - D.q u - D.q v) - 1/5 := by linarith
    unfold f loss
    simp only [P.q_act, hu, hv] at h1 h2 ⊢
    linarith only [h1, h2, mul_nonneg c1 (sub_nonneg.mpr r1),
      mul_nonneg c2 (sub_nonneg.mpr r2)]
  have heq := eq_of_avg hS hf (fun s _ => by
    linarith only [hgap s, hnonneg (P.A s u), hnonneg (P.A s v)])
  have hrow : ∀ s ∈ S, P.Row u v s u ∧ P.Row u v s v := by
    intro s hs
    have g := hgap s⁻¹
    rw [heq s⁻¹ (hS.2.1 s hs)] at g
    have n1 := hnonneg (P.A s⁻¹ u)
    have n2 := hnonneg (P.A s⁻¹ v)
    unfold loss at g n1 n2
    exact ⟨P.plane_row u v s u hu hv ho (by linarith only [g, n1, n2]),
      P.plane_row u v s v hu hv ho (by linarith only [g, n1, n2])⟩
  have hzero := P.vanish u v hS hn hu (Or.inr hv) ho hrow
  have hl : 2 / 5 ≤ 1 - D.q u - D.q v :=
    h.lower (fun s _ => B.trace_residual D (P.b s) u v h.trace h.le hu hv ho
      (hzero s).1 (hzero s).2)
  linarith

theorem impossible (hS : Marks S) (hn : ¬ Indicable G) : False := by
  obtain ⟨u, hu, hmax⟩ := h.best 0 0
  simp only [zero_mul, sub_zero] at hmax
  have hLam : 2 / 5 ≤ D.q u := h.lower (fun s _ => hmax _)
  have he := B.eigen D (u := u) (a := D.q u) (h := hmax) (he := by rw [hu, mul_one])
  obtain ⟨v, hv, hres⟩ := h.best u (D.q u)
  let β := D.q v - D.q u * (B.pair v u)^2
  rcases lt_or_ge β (2/5) with hβ|hβ
  · exact h.line hS hn u hu hmax β hβ hres
  have ho : B.pair v u = 0 := by
    have h1 := hres (v - B.pair v u • u)
    have hz : B.pair (v - B.pair v u • u) u = 0 := by
      simp [B.smul, show B.pair u u = 1 from hu]
    rw [hz, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero, B.q_residual D v u _ hu he,
      B.proj _ _ hu, hv] at h1
    change β ≤ β * (1 - (B.pair v u)^2) at h1
    by_contra hh
    have hp := mul_pos (by linarith : 0 < β) (sq_pos_of_ne_zero hh)
    linarith only [h1, hp]
  have heq : β = D.q v := by simp [β, ho]
  rw [heq] at hβ
  change ∀ x, D.q x - D.q u * (B.pair x u)^2 ≤ β * B.q x at hres
  rw [heq] at hres
  have he' := B.eigen2 D (u := u) (v := v) (a := D.q v) (b := D.q u)
    (h := hres) (he := by simp [ho, hv]) (ho := ho)
  exact h.plane hS hn u v hu hv ((B.symm _ _).trans ho) hLam hβ he he'

end Bad
end
end Occupation10.Cov

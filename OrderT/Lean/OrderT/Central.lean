import Problem
import Mathlib.Topology.Ultrafilter
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-!
# Uniform displacement bounds modulo a central cyclic subgroup

The proof uses a positive lower bound on the norm of the symmetric Laplacian
at energy one. Failure of this bound gives limiting real functions on the group.
One is a character detecting the central displacement. When that displacement
vanishes the other is bounded, which contradicts its positive average drift.
-/

set_option autoImplicit false

open Filter Topology
noncomputable section
namespace OrderT
namespace Central

attribute [local instance] InnerProductSpace.complexToReal

variable {G : Type} [Group G]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private abbrev Rep (G H : Type) [Group G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] :=
  G →* (H ≃ₗᵢ[ℂ] H)

private def disp (π : Rep G H) (v : H) (g : G) : ℝ := ‖π g v - v‖

private def energy (S : Finset G) (π : Rep G H) (v : H) : ℝ :=
  ∑ s ∈ S, disp π v s ^ 2

private def lap (S : Finset G) (π : Rep G H) (v : H) : H :=
  ∑ s ∈ S, ((v - π s v) + (v - π s⁻¹ v))

private lemma act_mul (π : Rep G H) (g h : G) (v : H) :
    π (g * h) v = π g (π h v) := by
  rw [map_mul]
  rfl

private lemma act_inv (π : Rep G H) (g : G) (v : H) :
    π g (π g⁻¹ v) = v := by
  rw [← act_mul, mul_inv_cancel, map_one]
  rfl

private lemma act_smul (π : Rep G H) (g : G) (v : H) (t : ℝ) :
    π g (t • v) = t • π g v := by
  exact (π g).map_smul (t : ℂ) v

private lemma act_inner (π : Rep G H) (g : G) (v w : H) :
    inner ℝ (π g v) (π g w) = inner ℝ v w := by
  have h := norm_sub_sq_real (π g v) (π g w)
  rw [← map_sub, (π g).norm_map, (π g).norm_map, (π g).norm_map] at h
  linarith [norm_sub_sq_real v w]

private lemma disp_nonneg (π : Rep G H) (v : H) (g : G) :
    0 ≤ disp π v g := norm_nonneg _

private lemma disp_inv (π : Rep G H) (v : H) (g : G) :
    disp π v g⁻¹ = disp π v g := by
  unfold disp
  rw [← (π g).norm_map (π g⁻¹ v - v), map_sub, act_inv, norm_sub_rev]

private lemma disp_mul (π : Rep G H) (v : H) (g h : G) :
    disp π v (g * h) ≤ disp π v g + disp π v h := by
  unfold disp
  rw [act_mul, add_comm, ← (π g).norm_map (π h v - v), map_sub]
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

private lemma disp_pow (π : Rep G H) (v : H) (g : G) (n : ℕ) :
    disp π v (g ^ n) ≤ (n : ℝ) * disp π v g := by
  induction n with
  | zero => simp [disp]
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact (disp_mul π v _ _).trans (add_le_add_left ih _)

private lemma disp_zpow (π : Rep G H) (v : H) (g : G) (k : ℤ) :
    disp π v (g ^ k) ≤ (k.natAbs : ℝ) * disp π v g := by
  cases k with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, Int.natAbs_natCast]
    exact disp_pow π v g n
  | negSucc n =>
    rw [zpow_negSucc, disp_inv, Int.natAbs_negSucc]
    exact disp_pow π v g (n + 1)

private lemma energy_nonneg (S : Finset G) (π : Rep G H) (v : H) :
    0 ≤ energy S π v := Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma disp_le (S : Finset G) (π : Rep G H) (v : H) {s : G} (hs : s ∈ S) :
    disp π v s ≤ Real.sqrt (energy S π v) := by
  rw [Real.le_sqrt (disp_nonneg _ _ _) (energy_nonneg _ _ _)]
  exact Finset.single_le_sum (f := fun t => disp π v t ^ 2) (fun _ _ => sq_nonneg _) hs

private lemma energy_upper (S : Finset G) (π : Rep G H) (v : H) :
    energy S π v ≤ (4 * (S.card : ℝ)) * ‖v‖ ^ 2 := by
  calc
    _ ≤ ∑ _s ∈ S, (2 * ‖v‖) ^ 2 := by
      apply Finset.sum_le_sum
      intro s _
      have h := norm_sub_le (π s v) v
      rw [(π s).norm_map, ← two_mul] at h
      exact pow_le_pow_left₀ (disp_nonneg π v s) h 2
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring

private lemma energy_smul (S : Finset G) (π : Rep G H) (v : H) (t : ℝ) :
    energy S π (t • v) = t ^ 2 * energy S π v := by
  unfold energy disp
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [act_smul, ← smul_sub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

private lemma lap_smul (S : Finset G) (π : Rep G H) (v : H) (t : ℝ) :
    lap S π (t • v) = t • lap S π v := by
  simp only [lap, Finset.smul_sum, smul_add, smul_sub, act_smul]

private lemma lap_inner (S : Finset G) (π : Rep G H) (v w : H) :
    inner ℝ (lap S π v) w =
      ∑ s ∈ S, inner ℝ (π s v - v) (π s w - w) := by
  rw [lap, sum_inner]
  apply Finset.sum_congr rfl
  intro s _
  have h := act_inner π s (π s⁻¹ v) w
  rw [act_inv] at h
  simp only [inner_add_left, inner_sub_left, inner_sub_right]
  linarith only [h, act_inner π s v w]

private lemma energy_eq (S : Finset G) (π : Rep G H) (v : H) :
    energy S π v = inner ℝ (lap S π v) v := by
  simp only [lap_inner, real_inner_self_eq_norm_sq, energy, disp]

private lemma energy_sub (S : Finset G) (π : Rep G H) (v w : H) :
    energy S π (v - w) = energy S π v - 2 * inner ℝ (lap S π v) w + energy S π w := by
  rw [lap_inner]
  unfold energy disp
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  rw [map_sub, sub_sub_sub_comm, norm_sub_sq_real]

private lemma lap_central (S : Finset G) (π : Rep G H) (v : H) (z : G)
    (hc : ∀ g, g * z = z * g) :
    lap S π (π z v - v) = π z (lap S π v) - lap S π v := by
  unfold lap
  rw [map_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro s _
  simp only [map_sub, map_add, ← act_mul, hc s, hc s⁻¹]
  abel

private lemma disp_step (π : Rep G H) (v : H) (g s : G) :
    disp π v (g * s) ^ 2 = disp π v g ^ 2 + disp π v s ^ 2 -
        2 * inner ℝ (v - π s v) (v - π g⁻¹ v) := by
  have he : disp π v (g * s) = ‖(v - π s v) - (v - π g⁻¹ v)‖ := by
    rw [← (π g).norm_map ((v - π s v) - (v - π g⁻¹ v)), map_sub, map_sub, map_sub,
      act_inv, sub_sub_sub_cancel_left, norm_sub_rev]
    rw [disp, act_mul]
  have hg : ‖v - π g⁻¹ v‖ = disp π v g :=
    (norm_sub_rev _ _).trans (disp_inv π v g)
  rw [he, norm_sub_sq_real, hg, norm_sub_rev v (π s v)]
  unfold disp
  ring

private lemma energy_step (S : Finset G) (π : Rep G H) (v : H) (g : G) :
    (∑ s ∈ S, (disp π v (g * s) ^ 2 + disp π v (g * s⁻¹) ^ 2)) =
      2 * S.card * disp π v g ^ 2 + 2 * energy S π v -
        2 * inner ℝ (lap S π v) (v - π g⁻¹ v) := by
  calc
    _ = ∑ s ∈ S, (2 * disp π v g ^ 2 + 2 * disp π v s ^ 2 -
        2 * inner ℝ ((v - π s v) + (v - π s⁻¹ v)) (v - π g⁻¹ v)) := by
      apply Finset.sum_congr rfl
      intro s _
      rw [disp_step, disp_step, disp_inv, inner_add_left]
      ring
    _ = _ := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
        nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum, ← sum_inner]
      unfold energy lap
      ring

/-- The displacement bound, with a separate penalty for the central direction. -/
private def Transfer (S : Finset G) (z : G) (B : ℝ) (K : G → ℝ) : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : Rep G H) (v : H) (g : G),
    disp π v g ≤ B * Real.sqrt (energy S π v) + K g * disp π v z

private lemma transfer_aux (S : Finset G) (π : Rep G H) (v : H) (z g : G) (k : ℤ) (B : ℝ)
    (hb : disp π v (z ^ k * g) ≤ B * Real.sqrt (energy S π v)) :
    disp π v g ≤ |B| * Real.sqrt (energy S π v) + (k.natAbs : ℝ) * disp π v z := by
  calc
    _ = disp π v ((z ^ k)⁻¹ * (z ^ k * g)) := by rw [inv_mul_cancel_left]
    _ ≤ disp π v (z ^ k)⁻¹ + disp π v (z ^ k * g) := disp_mul _ _ _ _
    _ ≤ _ := by
      rw [disp_inv, add_comm]
      exact add_le_add (hb.trans (mul_le_mul_of_nonneg_right (le_abs_self B)
        (Real.sqrt_nonneg _))) (disp_zpow _ _ _ _)

/-- All quantities passed to the limit are real numbers. The representations
realizing two successive tests need not have the same Hilbert space. -/
private structure Test (S : Finset G) (z : G) (B : ℝ) (K : G → ℝ) (δ : ℝ)
    (r f : G → ℝ) : Prop where
  r_bound (g : G) : |r g| ≤ B + K g
  f_bound (g : G) : |f g| ≤ B + K g
  penalty (g : G) : |r g| ≤ B + K g * r z
  at_center : f z = r z ^ 2
  almost_add (g h : G) :
    |f (g * h) - f g - f h| ≤ (B + K h) * ((B + K g) * Real.sqrt (2 * δ))
  drift (g : G) :
    2 * S.card * r g ^ 2 + 2 - 2 * (δ * (B + K g)) ≤
      ∑ s ∈ S, (r (g * s) ^ 2 + r (g * s⁻¹) ^ 2)

private lemma make_test {S : Finset G} {z : G} {B : ℝ} {K : G → ℝ} {δ : ℝ}
    (hz : z ∈ S) (hc : ∀ g, g * z = z * g)
    (hb : 0 ≤ B) (hk : ∀ g, 0 ≤ K g) (ht : Transfer S z B K)
    [CompleteSpace H] (π : Rep G H) (v : H) (hv : energy S π v = 1)
    (hδ : ‖lap S π v‖ ≤ δ) :
    ∃ r f, Test S z B K δ r f := by
  let a := π z v - v
  have haz : ‖a‖ ≤ 1 := by
    have ha := disp_le S π v hz
    rw [hv, Real.sqrt_one] at ha
    exact ha
  have hp (g : G) : disp π v g ≤ B + K g * disp π v z := by
    simpa only [hv, Real.sqrt_one, mul_one] using ht H π v g
  have hdr (g : G) : disp π v g ≤ B + K g :=
    (hp g).trans (add_le_add le_rfl (mul_le_of_le_one_right (hk g) haz))
  have hea : energy S π a ≤ 2 * δ := by
    have hla : ‖lap S π a‖ ≤ 2 * δ := by
      dsimp only [a]
      rw [lap_central S π v z hc]
      have h := norm_sub_le (π z (lap S π v)) (lap S π v)
      rw [(π z).norm_map] at h
      linarith
    rw [energy_eq]
    exact (real_inner_le_norm _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) haz).trans hla)
  have hda (g : G) : disp π a g ≤ (B + K g) * Real.sqrt (2 * δ) := by
    have ha := disp_le S π a hz
    calc
      _ ≤ _ := ht H π a g
      _ ≤ (B + K g) * Real.sqrt (energy S π a) := by
        rw [add_mul]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left ha (hk g))
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hea) (add_nonneg hb (hk g))
  refine ⟨disp π v, fun g => inner ℝ (π g v - v) a, ?_⟩
  constructor
  · intro g
    rw [abs_of_nonneg (disp_nonneg π v g)]
    exact hdr g
  · intro g
    exact (abs_real_inner_le_norm _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) haz).trans (hdr g))
  · intro g
    rw [abs_of_nonneg (disp_nonneg π v g)]
    exact hp g
  · exact real_inner_self_eq_norm_sq a
  · intro g h
    have he : inner ℝ (π (g * h) v - v) a - inner ℝ (π g v - v) a -
        inner ℝ (π h v - v) a = inner ℝ (π g (π h v - v)) (a - π g a) := by
      rw [inner_sub_right _ a (π g a), act_inner, map_sub, act_mul]
      simp only [inner_sub_left]
      ring
    rw [he]
    apply (abs_real_inner_le_norm _ _).trans
    rw [(π g).norm_map, norm_sub_rev a]
    exact mul_le_mul (hdr h) (hda g) (norm_nonneg _) (add_nonneg hb (hk h))
  · intro g
    rw [energy_step, hv]
    have hu := real_inner_le_norm (lap S π v) (v - π g⁻¹ v)
    have hg : ‖v - π g⁻¹ v‖ = disp π v g :=
      (norm_sub_rev _ _).trans (disp_inv π v g)
    rw [hg] at hu
    have hle := hu.trans (mul_le_mul hδ (hdr g) (disp_nonneg π v g)
      ((norm_nonneg _).trans hδ))
    linarith only [hle]

private lemma bounded_limit {ι : Type} (U : Ultrafilter ι) (a : ι → ℝ) (C : ℝ)
    (h : ∀ i, |a i| ≤ C) : ∃ x, Tendsto a (U : Filter ι) (𝓝 x) := by
  have hm : Set.Icc (-C) C ∈ U.map a := by
    rw [Ultrafilter.mem_map, ← Ultrafilter.mem_coe]
    exact Eventually.of_forall fun i => abs_le.mp (h i)
  obtain ⟨x, _, hx⟩ := isCompact_Icc.ultrafilter_le_nhds' (U.map a) hm
  rw [Ultrafilter.coe_map] at hx
  exact ⟨x, hx⟩

private lemma test_limit {ι : Type} (U : Ultrafilter ι) {S : Finset G} {z : G}
    {B : ℝ} {K : G → ℝ} {δ : ι → ℝ} {r f : ι → G → ℝ}
    (hδ : Tendsto δ (U : Filter ι) (𝓝 0))
    (hs : ∀ i, Test S z B K (δ i) (r i) (f i)) :
    ∃ a b, Test S z B K 0 a b := by
  choose a ha using fun g => bounded_limit U (fun i => r i g) (B + K g)
    (fun i => (hs i).r_bound g)
  choose b hb using fun g => bounded_limit U (fun i => f i g) (B + K g)
    (fun i => (hs i).f_bound g)
  refine ⟨a, b, ?_⟩
  constructor
  · intro g
    exact le_of_tendsto_of_tendsto' (ha g).abs tendsto_const_nhds (fun i => (hs i).r_bound g)
  · intro g
    exact le_of_tendsto_of_tendsto' (hb g).abs tendsto_const_nhds (fun i => (hs i).f_bound g)
  · intro g
    exact le_of_tendsto_of_tendsto' (ha g).abs
      (tendsto_const_nhds.add ((ha z).const_mul (K g))) (fun i => (hs i).penalty g)
  · apply tendsto_nhds_unique (hb z)
    exact ((ha z).pow 2).congr' (Eventually.of_forall fun i => (hs i).at_center.symm)
  · intro g h
    exact le_of_tendsto_of_tendsto' (((hb (g * h)).sub (hb g)).sub (hb h)).abs
      ((((hδ.const_mul 2).sqrt).const_mul (B + K g)).const_mul (B + K h))
      (fun i => (hs i).almost_add g h)
  · intro g
    have hl := ((((ha g).pow 2).const_mul (2 * (S.card : ℝ))).add_const 2).sub
      ((hδ.mul_const (B + K g)).const_mul 2)
    have hr := tendsto_finsetSum S fun s _ =>
      ((ha (g * s)).pow 2).add ((ha (g * s⁻¹)).pow 2)
    exact le_of_tendsto_of_tendsto' hl hr (fun i => (hs i).drift g)

private lemma no_limit_test {S : Finset G} {z : G} {B : ℝ} {K r f : G → ℝ}
    (hz : z ∈ S) (hchar : ∀ χ : G → ℝ, (∀ g h, χ (g * h) = χ g + χ h) → χ z = 0)
    (ht : Test S z B K 0 r f) : False := by
  have hf : f z = 0 := by
    apply hchar f
    intro g h
    have hle := ht.almost_add g h
    simp only [mul_zero, Real.sqrt_zero, abs_nonpos_iff] at hle
    linarith only [hle]
  have hr : r z = 0 := sq_eq_zero_iff.mp (ht.at_center.symm.trans hf)
  have hrb (g : G) : r g ^ 2 ≤ B ^ 2 := by
    have h := ht.penalty g
    rw [hr, mul_zero, add_zero] at h
    exact sq_le_sq.mpr (h.trans (le_abs_self B))
  let m : ℝ := S.card
  have hm : 0 < m := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨z, hz⟩)
  have hull (n : ℕ) (g : G) : m * r g ^ 2 + n ≤ m * B ^ 2 := by
    induction n generalizing g with
    | zero =>
      rw [Nat.cast_zero, add_zero]
      exact mul_le_mul_of_nonneg_left (hrb g) hm.le
    | succ n ih =>
      have hsum : (∑ s ∈ S, m * (r (g * s) ^ 2 + r (g * s⁻¹) ^ 2)) ≤
          ∑ _s ∈ S, 2 * (m * B ^ 2 - n) := by
        apply Finset.sum_le_sum
        intro s _
        linarith only [ih (g * s), ih (g * s⁻¹)]
      rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hsum
      have hstep := ht.drift g
      simp only [zero_mul, mul_zero, sub_zero] at hstep
      have hd : 2 * m * r g ^ 2 + 2 ≤ 2 * (m * B ^ 2 - n) :=
        hstep.trans (le_of_mul_le_mul_left hsum hm)
      rw [Nat.cast_succ]
      linarith only [hd]
  obtain ⟨n, hn⟩ := exists_nat_gt (m * B ^ 2)
  have h := hull n z
  rw [hr] at h
  linarith only [h, hn]

private lemma uniform_lap {S : Finset G} {z : G} {B : ℝ} {K : G → ℝ}
    (hz : z ∈ S) (hc : ∀ g, g * z = z * g)
    (hchar : ∀ χ : G → ℝ, (∀ g h, χ (g * h) = χ g + χ h) → χ z = 0)
    (hb : 0 ≤ B) (hk : ∀ g, 0 ≤ K g) (ht : Transfer S z B K) :
    ∃ η : ℝ, 0 < η ∧
      ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (π : Rep G H) (v : H), energy S π v = 1 → η ≤ ‖lap S π v‖ := by
  by_contra! hbad
  let δ : ℝ → ℝ := fun t => if 0 < t then t else 1
  have hpos (t) : 0 < δ t := by dsimp only [δ]; split <;> linarith
  have hw (t) : ∃ r f, Test S z B K (δ t) r f := by
    obtain ⟨H', nH, iH, cH, π, v, hv, hδ⟩ := hbad (δ t) (hpos t)
    exact make_test hz hc hb hk ht π v hv hδ.le
  choose r f hr using hw
  let U := Ultrafilter.of (𝓝[>] (0 : ℝ))
  have hδ : Tendsto δ (U : Filter ℝ) (𝓝 0) := by
    apply Tendsto.mono_left _ (Ultrafilter.of_le _)
    apply (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht'
    exact (ite_eq_left (show 0 < t from ht')).symm
  obtain ⟨_, _, hlim⟩ := test_limit U hδ hr
  exact no_limit_test hz hchar hlim

private lemma lap_lower {S : Finset G} {π : Rep G H} {η : ℝ}
    (h : ∀ v, energy S π v = 1 → η ≤ ‖lap S π v‖) (v : H) :
    η * Real.sqrt (energy S π v) ≤ ‖lap S π v‖ := by
  by_cases he : energy S π v = 0
  · rw [he, Real.sqrt_zero, mul_zero]
    exact norm_nonneg _
  have hp : 0 < Real.sqrt (energy S π v) :=
    Real.sqrt_pos.mpr (lt_of_le_of_ne (energy_nonneg _ _ _) (Ne.symm he))
  have he' : energy S π ((Real.sqrt (energy S π v))⁻¹ • v) = 1 := by
    rw [energy_smul, inv_pow, Real.sq_sqrt (energy_nonneg _ _ _), inv_mul_cancel₀ he]
  have ha := h _ he'
  rw [lap_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp),
    inv_mul_eq_div] at ha
  exact (le_div_iff₀ hp).mp ha

private lemma energy_drop {S : Finset G} {π : Rep G H} {t : ℝ}
    (hc : (4 * (S.card : ℝ)) * t = 1) (v : H) :
    energy S π (v - t • lap S π v) ≤ energy S π v - t * ‖lap S π v‖ ^ 2 := by
  rw [energy_sub, real_inner_smul_right, real_inner_self_eq_norm_sq, energy_smul]
  have hquad : t ^ 2 * energy S π (lap S π v) ≤ t * ‖lap S π v‖ ^ 2 := by
    calc
      _ ≤ t ^ 2 * (4 * S.card * ‖lap S π v‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (energy_upper _ _ _) (sq_nonneg _)
      _ = t * ((4 * S.card) * t) * ‖lap S π v‖ ^ 2 := by ring
      _ = _ := by rw [hc, mul_one]
  linarith only [hquad]

private lemma dist_drop {S : Finset G} {π : Rep G H} {t η : ℝ}
    (ht : 0 < t) (hc : (4 * (S.card : ℝ)) * t = 1)
    (h : ∀ v, energy S π v = 1 → η ≤ ‖lap S π v‖) (v : H) :
    η * dist v (v - t • lap S π v) ≤
      2 * (Real.sqrt (energy S π v) - Real.sqrt (energy S π (v - t • lap S π v))) := by
  rw [dist_eq_norm, sub_sub_cancel, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
  have hstep := energy_drop (π := π) hc v
  let x := Real.sqrt (energy S π v)
  let y := Real.sqrt (energy S π (v - t • lap S π v))
  have hx : x ^ 2 = energy S π v := Real.sq_sqrt (energy_nonneg _ _ _)
  have hy : y ^ 2 = energy S π (v - t • lap S π v) := Real.sq_sqrt (energy_nonneg _ _ _)
  rw [← hy, ← hx] at hstep
  change η * (t * ‖lap S π v‖) ≤ 2 * (x - y)
  by_cases hzero : x = 0
  · have hvan : ‖lap S π v‖ = 0 := by
      have hle : t * ‖lap S π v‖ ^ 2 ≤ 0 := by
        rw [hzero] at hstep
        linarith only [hstep, sq_nonneg y]
      exact sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_right hle ht) (sq_nonneg _))
    rw [hzero, hvan, mul_zero, mul_zero]
    have hyle : y ^ 2 ≤ 0 := by simpa [hzero, hvan] using hstep
    rw [sq_eq_zero_iff.mp (le_antisymm hyle (sq_nonneg _))]
    simp
  · have hxpos : 0 < x := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hzero)
    have haux : η * x ≤ ‖lap S π v‖ := lap_lower h v
    have hle := mul_le_mul_of_nonneg_left haux (mul_nonneg ht.le (norm_nonneg (lap S π v)))
    apply le_of_mul_le_mul_left _ hxpos
    linarith only [hstep, hle, sq_nonneg (x - y)]


private lemma fixed_by_drop {X : Type} [MetricSpace X] [CompleteSpace X]
    (T : X → X) (hT : Continuous T) (p : X → ℝ) (hp : ∀ x, 0 ≤ p x)
    (hdrop : ∀ x, dist x (T x) ≤ p x - p (T x)) (x : X) :
    ∃ w, T w = w ∧ dist x w ≤ p x := by
  let y : ℕ → X := fun n => T^[n] x
  have hs (n : ℕ) : y (n + 1) = T (y n) := Function.iterate_succ_apply' _ _ _
  have hstep (n : ℕ) : dist (y n) (y (n + 1)) ≤ p (y n) - p (y (n + 1)) := by
    rw [hs]
    exact hdrop _
  have htel (n m : ℕ) (hn : n ≤ m) : dist (y n) (y m) ≤ p (y n) - p (y m) := by
    induction m, hn using Nat.le_induction with
    | base => simp
    | succ m _ ih =>
      apply (dist_triangle _ (y m) _).trans
      linarith only [ih, hstep m]
  let l := ⨅ n, p (y n)
  have hanti : Antitone (fun n => p (y n)) := by
    intro n m hn
    exact sub_nonneg.mp (dist_nonneg.trans (htel n m hn))
  have hb : BddBelow (Set.range fun n => p (y n)) := ⟨0, by rintro _ ⟨n, rfl⟩; exact hp _⟩
  have hl : Tendsto (fun n => p (y n)) atTop (𝓝 l) := tendsto_atTop_ciInf hanti hb
  have hc : CauchySeq y := by
    apply cauchySeq_of_le_tendsto_0' (fun n => p (y n) - l)
    · exact fun n m hn => (htel n m hn).trans (sub_le_sub_left (ciInf_le hb m) _)
    · simpa only [sub_self] using hl.sub_const l
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨w, ?_, ?_⟩
  · apply tendsto_nhds_unique ((hT.tendsto _).comp hw)
    exact (hw.comp (tendsto_add_atTop_nat 1)).congr' (Eventually.of_forall hs)
  · apply le_of_tendsto' (tendsto_const_nhds.dist hw)
    exact fun n => (htel 0 n (Nat.zero_le _)).trans (sub_le_self _ (hp _))

private lemma fixed_near {S : Finset G} {z : G} {η : ℝ} [CompleteSpace H]
    (hz : z ∈ S) (hη : 0 < η) (π : Rep G H)
    (h : ∀ v, energy S π v = 1 → η ≤ ‖lap S π v‖) (v : H) :
    ∃ w, energy S π w = 0 ∧ dist v w ≤ 2 * Real.sqrt (energy S π v) / η := by
  let t := (4 * (S.card : ℝ))⁻¹
  have hm : 0 < (S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨z, hz⟩)
  have ht : 0 < t := inv_pos.mpr (by positivity)
  have hc : (4 * (S.card : ℝ)) * t = 1 := mul_inv_cancel₀ (by positivity)
  let T := fun x => x - t • lap S π x
  have hT : Continuous T := by
    apply continuous_id.sub
    apply Continuous.const_smul
    exact continuous_finsetSum S fun s _ =>
      (continuous_id.sub (π s).continuous).add (continuous_id.sub (π s⁻¹).continuous)
  let p := fun x => 2 * Real.sqrt (energy S π x) / η
  have hp (x) : 0 ≤ p x := by unfold p; positivity
  have hdrop (x) : dist x (T x) ≤ p x - p (T x) := by
    unfold p T
    rw [← sub_div, le_div_iff₀ hη]
    linarith only [dist_drop ht hc h x]
  obtain ⟨w, hw, hd⟩ := fixed_by_drop T hT p hp hdrop v
  have hzero : t • lap S π w = 0 := sub_eq_self.mp hw
  refine ⟨w, ?_, hd⟩
  rw [energy_eq, (smul_eq_zero.mp hzero).resolve_left ht.ne', inner_zero_left]

private lemma small_energy {S : Finset G} {ε : ℝ} {π : Rep G H} {v : H}
    (hε : 0 < ε) (hv : ∀ s ∈ S, ‖π s v - v‖ < ε) :
    Real.sqrt (energy S π v) ≤ ((S.card : ℝ) + 1) * ε := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ ∑ _s ∈ S, ε ^ 2 := Finset.sum_le_sum fun s hs =>
      pow_le_pow_left₀ (disp_nonneg _ _ _) (hv s hs).le _
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_pow]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      linarith [sq_nonneg (S.card : ℝ), Nat.cast_nonneg (α := ℝ) S.card]

end Central
open Central

/-- A bound uniform over lifts modulo the central cyclic subgroup implies
property (T) provided real characters kill its generator. -/
theorem propertyT_of_central {G : Type} [Group G] (S : Finset G) (z : G) (B : ℝ)
    (hz : z ∈ S) (hcentral : ∀ g : G, g * z = z * g)
    (hchar : ∀ χ : G → ℝ, (∀ g h, χ (g * h) = χ g + χ h) → χ z = 0)
    (hbound : ∀ g : G, ∃ k : ℤ, ∀ (H : Type) [NormedAddCommGroup H]
      [InnerProductSpace ℂ H] [CompleteSpace H] (π : G →* (H ≃ₗᵢ[ℂ] H)) (v : H) (ε : ℝ),
      0 ≤ ε → (∀ s ∈ S, ‖π s v - v‖ ≤ ε) → ‖π (z ^ k * g) v - v‖ ≤ B * ε) :
    PropertyT G := by
  choose k hk using hbound
  let K : G → ℝ := fun g => (k g).natAbs
  have ht : Transfer S z |B| K := by
    intro H _ _ _ π v g
    exact transfer_aux S π v z g (k g) B (hk g H π v _ (Real.sqrt_nonneg _)
      (fun _ hs => disp_le S π v hs))
  obtain ⟨η, hη, h⟩ := uniform_lap hz hcentral hchar (abs_nonneg B)
    (fun g => Nat.cast_nonneg _) ht
  let ε := η / (4 * ((S.card : ℝ) + 1))
  have hε : 0 < ε := by unfold ε; positivity
  refine ⟨S, ε, hε, ?_⟩
  intro H _ _ _ π
  rintro ⟨v, hv, hsv⟩
  obtain ⟨w, hw, hd⟩ := fixed_near hz hη π (h H π) v
  have hn : ((S.card : ℝ) + 1) * ε = η / 4 := by
    unfold ε
    field_simp
  have hd' : dist v w < 1 := by
    have hu := small_energy (π := π) hε hsv
    rw [hn] at hu
    apply lt_of_le_of_lt hd
    rw [div_lt_iff₀ hη]
    linarith only [hη, hu]
  refine ⟨w, ?_, ?_⟩
  · intro he
    rw [he, dist_zero_right, hv] at hd'
    exact lt_irrefl _ hd'
  · intro g
    have hz' := disp_le S π w hz
    rw [hw, Real.sqrt_zero] at hz'
    have hu := ht H π w g
    rw [hw, Real.sqrt_zero, le_antisymm hz' (disp_nonneg _ _ _), mul_zero, mul_zero,
      add_zero] at hu
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hu (disp_nonneg π w g)))

end OrderT

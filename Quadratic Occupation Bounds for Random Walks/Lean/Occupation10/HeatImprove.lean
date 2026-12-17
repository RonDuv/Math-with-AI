import Occupation10.HeatGap

/-! Approximate minimizers of volume under an upper bound on the Rayleigh quotient. -/
set_option autoImplicit false
open scoped Classical
noncomputable section

namespace Occupation10.Heat
variable {G : Type} [Group G] {S : Finset G} {D K ε t : ℝ}

def AlmostMin (S : Finset G) (t : ℝ) (f : G →₀ ℝ) : Prop :=
  Test S t f ∧ ∀ g, Test S t g → volume f ≤ 2 * volume g

theorem near_min (hap : Approx S) (ht : 0 < t) : ∃ f, AlmostMin S t f := by
  let s := {m : ℝ | ∃ f, Test S t f ∧ volume f = m}
  obtain ⟨v, hv⟩ := hap t ht
  have hs : s.Nonempty := ⟨volume v, v, hv, rfl⟩
  have hb : 1 ∈ lowerBounds s := by
    rintro _ ⟨w, hw, rfl⟩
    exact one_le_volume hw.1 hw.2.1
  have hI : 1 ≤ sInf s := le_csInf hs hb
  obtain ⟨_, ⟨f, hf, rfl⟩, hfm⟩ :=
    exists_lt_of_csInf_lt hs (by linarith : sInf s < 2*sInf s)
  refine ⟨f, hf, fun g hg => hfm.le.trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    (csInf_le (show BddBelow s from ⟨1,hb⟩) ⟨g,hg,rfl⟩) (by norm_num)

structure Improvement (S : Finset G) (D K ε : ℝ) : Prop where
  hD : 1 < D
  hK : D < K
  move : ∀ f : G →₀ ℝ, (∀ x, 0 ≤ f x) → f ≠ 0 → energy S f ≤ ε * ‖f‖^2 →
    ∃ g : G →₀ ℝ, (∀ x, 0 ≤ g x) ∧ g ≠ 0 ∧
      energy S g * ‖f‖^2 ≤ D * energy S f * ‖g‖^2 ∧ K * volume g ≤ volume f

theorem improve_iter (hi : Improvement S D K ε) (hte : t ≤ ε) (n : ℕ)
    {v : G →₀ ℝ} (hv : ∀ x, 0 ≤ v x) (hn : v ≠ 0)
    (he : D^n * energy S v ≤ t * ‖v‖^2) :
    ∃ g, Test S t g ∧ K^n * volume g ≤ volume v := by
  have hd := zero_lt_one.trans hi.hD
  have hk := hd.trans hi.hK
  induction n generalizing v with
  | zero =>
    simp only [pow_zero, one_mul] at he ⊢
    exact ⟨v, ⟨hv,hn,he⟩, le_rfl⟩
  | succ n ih =>
    have hmove : energy S v ≤ ε * ‖v‖^2 :=
      (le_mul_of_one_le_left (energy_nonneg _ _) (one_le_pow₀ hi.hD.le)).trans
        (he.trans (mul_le_mul_of_nonneg_right hte (sq_nonneg _)))
    obtain ⟨w, hw, hnw, hew, hvol⟩ := hi.move v hv hn hmove
    have hstep : D^n * energy S w ≤ t * ‖w‖^2 := by
      apply le_of_mul_le_mul_right _ (sq_pos_of_pos (norm_pos_iff.mpr hn))
      rw [pow_succ] at he
      linarith only [mul_le_mul_of_nonneg_left hew (pow_nonneg hd.le n),
        mul_le_mul_of_nonneg_right he (sq_nonneg ‖w‖)]
    obtain ⟨g, hg, hgv⟩ := ih hw hnw hstep
    refine ⟨g, hg, ?_⟩
    rw [pow_succ', mul_assoc]
    exact (mul_le_mul_of_nonneg_left hgv hk.le).trans hvol

omit [Group G] in
theorem volume_compare {v f : G →₀ ℝ} (hv : ∀ x, 0 ≤ v x) (hM : 0 < ‖f‖^2)
    (hu : 0 < ‖v‖^2) (htot : total v ≤ total f) :
    ‖v‖^2 * volume v ≤ ‖f‖^2 * volume f := by
  rw [volume, volume, mul_div_cancel₀ _ hu.ne', mul_div_cancel₀ _ hM.ne']
  exact pow_le_pow_left₀ (total_nonneg hv) htot _

/-- If the squared norm is in the j-th band, the energy is at least
    t / D^(j+1) times the squared norm. -/
theorem find_level (hi : Improvement S D K ε) (hte : t ≤ ε)
    {f : G →₀ ℝ} (hf : AlmostMin S t f) {v : G →₀ ℝ} (hv : ∀ x, 0 ≤ v x)
    (hu : 0 < ‖v‖^2) (huM : ‖v‖^2 ≤ ‖f‖^2) (htot : total v ≤ total f) :
    ∃ j : ℕ, ‖v‖^2 ≤ 2 * ‖f‖^2 / K^j ∧ t * ‖v‖^2 ≤ D^(j+1) * energy S v := by
  have hk := hi.hD.trans hi.hK
  have hk0 := zero_lt_one.trans hk
  have hI : 1 ≤ 2 * ‖f‖^2 / ‖v‖^2 := (one_le_div hu).mpr (by linarith)
  obtain ⟨j, hj, hj'⟩ := exists_nat_pow_near hI hk
  refine ⟨j, (le_div_iff₀ (by positivity)).mpr ?_, ?_⟩
  · rw [mul_comm]
    exact (le_div_iff₀ hu).mp hj
  by_contra! h
  have hn : v ≠ 0 := by rintro rfl; simp at hu
  obtain ⟨g, hg, hgv⟩ := improve_iter hi hte (j+1) hv hn h.le
  have hpf : 0 < volume f := zero_lt_one.trans_le (one_le_volume hf.1.1 hf.1.2.1)
  have hfg := hf.2 g hg
  have hvol := volume_compare hv (hu.trans_le huM) hu htot
  have hc : 2 * ‖f‖^2 * volume f < 2 * ‖f‖^2 * volume f := by
    calc
      _ < K^(j+1) * ‖v‖^2 * volume f := mul_lt_mul_of_pos_right ((div_lt_iff₀ hu).mp hj') hpf
      _ ≤ K^(j+1) * ‖v‖^2 * (2 * volume g) :=
        mul_le_mul_of_nonneg_left hfg (by positivity)
      _ = 2 * ‖v‖^2 * (K^(j+1) * volume g) := by ring
      _ ≤ 2 * ‖v‖^2 * volume v := mul_le_mul_of_nonneg_left hgv (by positivity)
      _ ≤ _ := by rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_left hvol (by norm_num)
  exact (lt_irrefl _ hc)

end Occupation10.Heat

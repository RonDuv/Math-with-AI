import RankTest.Low
import RankTest.Grid
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.FieldTheory.Finite.GaloisField

/-! An ordinary detector with uniform estimates through the required polynomial horizon. -/
open scoped BigOperators
set_option autoImplicit false
noncomputable section
namespace LiouvilleProblem.Bank
open Classical Filter Exterior RankTest

def horizon (N : ℕ) := (N^6)^2

def GoodScale (N : ℕ) : Prop :=
  128 ≤ N ∧ 54 * (N:ℝ)^58 ≤ 2^N

theorem goodScale_large : ∀ᶠ N in atTop, GoodScale N := by
  have hh := tendsto_pow_const_div_const_pow_of_one_lt 58 (show (1:ℝ) < 2 by norm_num)
  filter_upwards [eventually_ge_atTop 128,
    hh.eventually (gt_mem_nhds (show (0:ℝ)<1/54 by norm_num))] with N hN h
  refine ⟨hN, ?_⟩
  have he : (N:ℝ)^58 / 2^N < 1/54 := h
  rw [div_lt_iff₀ (by positivity)] at he
  linarith

theorem range_bound {N n : ℕ} (hs : GoodScale N) (hn : n ≤ 2*horizon N) :
    (n+1 : ℝ)^2 * (err N n + ((2:ℝ)^N)⁻¹) ≤ (N:ℝ)⁻¹ ^ 10 := by
  have hN : 1 ≤ (N:ℝ) := by exact_mod_cast (by have := hs.1; omega : 1 ≤ N)
  have hp : (0:ℝ)<N := by linarith
  have hu : (n:ℝ) ≤ 2*(N:ℝ)^12 := by
    unfold horizon at hn
    rw [← pow_mul] at hn
    exact_mod_cast hn
  have h1 : (n:ℝ)+1 ≤ 3*(N:ℝ)^12 := by
    linarith [one_le_pow₀ (n := 12) hN]
  have h2 : (n:ℝ)^2 + 2 ≤ 6*(N:ℝ)^24 := by
    have hc : (n:ℝ)^2 ≤ (2*(N:ℝ)^12)^2 := by gcongr
    linarith [one_le_pow₀ (n := 24) hN]
  have hd := hs.2
  unfold err
  rw [inv_pow, ← div_eq_mul_inv]
  field_simp
  have ht : ((n:ℝ)+1)^2 * ((n:ℝ)^2 + 2) * (N:ℝ)^10 ≤
      (3*(N:ℝ)^12)^2 * (6*(N:ℝ)^24) * (N:ℝ)^10 := by gcongr
  linarith


attribute [local instance] indexOrder orderDec
variable {N : ℕ} {k : Type} [Field k] [Fintype k]

private theorem small {N : ℕ} (hs : GoodScale N) : (N:ℝ)⁻¹ ^ 10 ≤ 1/4 := by
  have h : 4 ≤ (N:ℝ) := by exact_mod_cast (show 4 ≤ N by have := hs.1; omega)
  have hp : 0 < (N:ℝ) := by linarith
  rw [inv_pow, ← one_div]
  apply one_div_le_one_div_of_le (by norm_num)
  exact h.trans (le_self_pow₀ (by linarith) (by decide))

theorem large_degree (hs : GoodScale N) (hk : Fintype.card k = 2^N)
    (n : ℕ) (hn : horizon N ≤ 2*n) (hu : n ≤ 2*horizon N) :
    (horizon N:ℝ) ≤ 512 * N * (law N k true).E n (fun l => (maxDeg (prod l) : ℝ)) := by
  have hb := growth_prob N k n
  rw [hk, Nat.cast_pow, Nat.cast_ofNat] at hb
  let r := n / spacing N
  have hr : r * spacing N ≤ n := Nat.div_mul_le_self _ _
  have he := forced N k r n hr (hb.trans ((range_bound hs hu).trans (small hs)))
  have hN : 128 ≤ N := hs.1
  have hT : 128 * N ≤ horizon N := by
    calc
      _ ≤ N * N := Nat.mul_le_mul_right _ hN
      _ ≤ horizon N := by
        unfold horizon
        rw [← pow_mul, ← pow_two]
        exact Nat.pow_le_pow_right (by omega) (by decide)
  have hM : spacing N ≤ 17*N := by unfold spacing; omega
  have hr' : 1 ≤ r := Nat.le_div_iff_mul_le (by unfold spacing; omega) |>.mpr (by omega)
  have hn' : n < (r+1)*spacing N :=
    (Nat.div_lt_iff_lt_mul (by unfold spacing; omega : 0 < spacing N)).mp (Nat.lt_succ_self _)
  have hrr : horizon N ≤ 128*N*r := by
    have h1 := Nat.mul_le_mul (show r+1 ≤ 2*r by omega) hM
    linarith
  apply le_trans _ (mul_le_mul_of_nonneg_left he (by positivity : (0:ℝ) ≤ 512*N))
  have hrr' : (horizon N:ℝ) ≤ 128 * (N:ℝ) * r := by exact_mod_cast hrr
  linarith

theorem small_degree (hs : GoodScale N) 
    (n : ℕ) (hn : n ≤ 2*horizon N) :
    avg (weight (N := N) (k := k) false) n (badDegree gate) ≤ (N:ℝ)⁻¹ ^ 10 := by
  have hb := unsafe_prob N k n
  have hc : (n+1:ℝ)^2 * err N n ≤ (N:ℝ)⁻¹ ^ 10 :=
    le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity))
      (range_bound hs hn)
  apply le_trans _ (hb.trans hc)
  · refine avg_le (weight false) (fun a => (weight_pos false a).le) (g := fun x => bit (¬ safe (List.ofFn x))) ?_
    intro x
    have hu (h : safe (List.ofFn x)) := safe_low _ h
    simp only [prod, List.map_reverse, List.map_ofFn] at hu
    unfold badDegree product bit
    split
    next h =>
      have : ¬ safe (List.ofFn x) := fun hsafe =>
        h.elim (not_lt.mpr (hu hsafe).1) (not_lt.mpr (hu hsafe).2)
      simp [this]
    · split <;> norm_num



def package (N : ℕ) (hs : GoodScale N) (k : Type) [Field k] [Fintype k]
    [Algebra F k] [CharP k 2] (hk : Fintype.card k = 2^N) :
    Exterior.Detector N ((N^6)^2) := by
  exact {
    A := Letter N k
    ι := H N
    k := k
    g := gate
    sq := gate_sq (by have := hs.1; omega)
    minors := fun a => (gate_row a).minors
    P := weight false
    Q := weight true
    posP := weight_pos _
    posQ := weight_pos _
    normP := weight_norm N k false
    normQ := weight_norm N k true
    ratP := weight_rat _
    ratQ := weight_rat _
    leP := weight_compare _ _
    leQ := weight_compare _ _
    badP := small_degree hs
    largeQ := by
      intro n hn hu
      have h := large_degree hs hk n hn hu
      simp only [Law.E, prod, List.map_ofFn] at h
      exact h
  }

theorem eventually_detector :
    ∀ᶠ N : ℕ in atTop, Nonempty (Exterior.Detector N ((N^6)^2)) := by
  filter_upwards [goodScale_large] with N h
  let : Fintype (GaloisField 2 N) := Fintype.ofFinite _
  refine ⟨package N h (GaloisField 2 N) ?_⟩
  rw [← Nat.card_eq_fintype_card, GaloisField.card]
  exact (show N ≠ 0 by have := h.1; omega)

end LiouvilleProblem.Bank

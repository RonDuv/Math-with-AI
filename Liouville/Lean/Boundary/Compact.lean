import Boundary.Variance
import Mathlib.Topology.Order.Compact

/-!
# Positive entropy produces a bounded nonconstant harmonic function

We use compactness of the product of closed unit intervals. This argument
even works when the ambient group is uncountable.
-/

open scoped BigOperators Topology
open Finset Filter
set_option autoImplicit false
noncomputable section

namespace LiouvilleProblem.Boundary
open Bank

private theorem growth_gaps {H : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ n : ℕ, δ * n ≤ H n) (i : ℕ) :
    ∃ n : ℕ, i ≤ n ∧ δ/2 ≤ H (n+1) - H n := by
  by_contra! ht
  have hl (m : ℕ) : H (i+m) ≤ H i + (δ/2) * m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.add_succ, Nat.cast_succ]
      linarith [ht (i+m) (Nat.le_add_right i m)]
  obtain ⟨m,hm⟩ := exists_nat_gt (H i / (δ/2))
  rw [div_lt_iff₀ (by positivity)] at hm
  have hu := (h _).trans (hl m)
  rw [Nat.cast_add] at hu
  linarith [mul_nonneg hδ.le (Nat.cast_nonneg (α := ℝ) i)]

variable {A G : Type} [Fintype A] [Group G] (P : Law A) (s : A → G)

theorem continuous_step (x : G) : Continuous (fun f : G → ℝ => step P s f x) := by
  unfold step
  exact continuous_finsetSum _ fun a _ => (continuous_apply _).const_mul _

/-- Each accumulation point is harmonic. The time horizons need only
dominate the sequence index. -/
theorem harmonic_limit {a : A} (hP : 0 < P.val a) (ha : s a = 1)
    {n : ℕ → ℕ} (hn : ∀ i, i ≤ n i) {f : ℕ → G → ℝ}
    (hf : ∀ i x, |f i x| ≤ 1) {g : G → ℝ}
    (hg : MapClusterPt g atTop (fun i => walk P s (n i) (f i))) :
    Harmonic P s g := by
  intro x
  by_contra hne
  let D (u : G → ℝ) := P.val a * (u x - step P s u x)^2
  have hD : Continuous D :=
    (((continuous_apply x).sub (continuous_step P s x)).pow 2).const_mul _
  have hp : 0 < D g := mul_pos hP (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
  obtain ⟨k,hk⟩ := exists_nat_gt (1 / (D g / 2))
  rw [div_lt_iff₀ (by positivity)] at hk
  have hu : ∀ᶠ u in 𝓝 g, D g / 2 < D u :=
    hD.continuousAt.tendsto.eventually_const_lt (half_lt_self hp)
  obtain ⟨i,hki,hi⟩ := frequently_atTop.mp (hg.frequently hu) k
  have hki' : (k : ℝ) ≤ n i := by exact_mod_cast hki.trans (hn i)
  have hw := walk_smoothing P s ha (hf i) (n i) x
  have hw' : (n i + 1 : ℝ) * D (walk P s (n i) (f i)) ≤ 1 := by
    unfold D
    rw [← mul_assoc, ← walk_succ]
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans hw
  have he := mul_le_mul_of_nonneg_right
    (show (k : ℝ) ≤ (n i + 1 : ℝ) by linarith) (half_pos hp).le
  have hv := mul_lt_mul_of_pos_left hi (show (0 : ℝ) < n i + 1 by positivity)
  exact (hk.trans_le he).not_ge (hv.le.trans hw')

/-- A family of tests, one for each possible first letter. -/
def separation (u : A → G → ℝ) : ℝ :=
  ∑ a, (u a (s a) - step P s (u a) 1)

theorem continuous_separation : Continuous (separation P s) := by
  unfold separation
  apply continuous_finsetSum
  intro a _
  have h : Continuous (fun u : A → G → ℝ => u a) := continuous_apply _
  have h' : Continuous (fun f : G → ℝ => f (s a)) := continuous_apply _
  exact (h'.comp h).sub ((continuous_step P s 1).comp h)

theorem separation_of_gain (hP : ∀ a, 0 < P.val a) (n : ℕ) :
    ∃ f : A → G → ℝ, (∀ a x, |f a x| ≤ 1) ∧
      entropy P (endpoint s) (n+1) - entropy P (endpoint s) n ≤
        separation P s (fun a => walk P s n (f a)) := by
  choose f hf he using gain_upper P (endpoint s) n hP
  refine ⟨f,hf,?_⟩
  rw [entropy_step, separation]
  apply sum_le_sum
  intro a _
  rw [← walk_succ, walk_one]
  simpa only [walk, endpoint_cons] using he a

/-- If bounded harmonic functions are invariant by the letters, the endpoint
entropy has arbitrarily small linear slope. -/
theorem sublinear_of_invariant (hP : ∀ a, 0 < P.val a) {a : A} (ha : s a = 1)
    (hI : Invariant P s) : Sublinear P (endpoint s) := by
  intro δ hδ
  by_contra! ht
  choose n hn hgap using growth_gaps hδ ht
  choose f hf hsep using fun i => separation_of_gain P s hP (n i)
  let u (i : ℕ) (b : A) : G → ℝ := walk P s (n i) (f i b)
  let K : Set (A → G → ℝ) := {v | ∀ b x, v b x ∈ Set.Icc (-1 : ℝ) 1}
  have hK : IsCompact K :=
    isCompact_pi_infinite fun _ => isCompact_pi_infinite fun _ => isCompact_Icc
  have hu (i : ℕ) : u i ∈ K := fun b x => abs_le.mp (walk_bound P s (hf i b) _ x)
  obtain ⟨v,hv,hc⟩ := hK.exists_mapClusterPt_of_frequently
    (l := atTop) (f := u) (Eventually.of_forall hu).frequently
  have hh (b : A) : Harmonic P s (v b) := by
    have hb : Continuous (fun w : A → G → ℝ => w b) := continuous_apply _
    exact harmonic_limit P s (hP a) ha hn (f := fun i => f i b)
      (fun i => hf i b) (hc.continuousAt_comp hb.continuousAt)
  have hz : separation P s v = 0 := by
    apply sum_eq_zero
    intro b _
    have hm := hI (v b) ⟨1, fun x => abs_le.mpr (hv b x)⟩ (hh b) 1 b
    rw [one_mul] at hm
    exact sub_eq_zero.mpr (hm.trans (hh b 1))
  have hl : ∀ᶠ w in 𝓝 v, separation P s w < δ/2 :=
    (continuous_separation P s).continuousAt.tendsto.eventually_lt_const
      (hz.trans_lt (half_pos hδ))
  obtain ⟨i,hi⟩ := (hc.frequently hl).exists
  exact hi.not_ge ((hgap i).trans (hsep i))

theorem invariant_iff_sublinear (hP : ∀ a, 0 < P.val a) {a : A} (ha : s a = 1) :
    Invariant P s ↔ Sublinear P (endpoint s) :=
  ⟨sublinear_of_invariant P s hP ha, invariant_of_sublinear P s hP⟩

end LiouvilleProblem.Boundary

import Ray.Flow

/-! The minimum achievable expected output equals the infimum over geometric stops.
The comparison is uniform in the starting state. -/
open scoped BigOperators
set_option autoImplicit false
noncomputable section
namespace LiouvilleProblem.Ray.Flow
open Tensor

variable {S A : Type} (K : Flow S A) {s : ℝ}

def run (y : S) : List A → ℝ
  | [] => K.pay y
  | a :: u => run (K.step y a) u

theorem run_le (u : List A) (y : S) : 0 ≤ K.run y u ∧ K.run y u ≤ K.pay y := by
  induction u generalizing y with
  | nil => exact ⟨K.nn y, le_rfl⟩
  | cons a u ih => exact ⟨(ih _).1, (ih _).2.trans (K.dec y a)⟩

def stopped (s : ℝ) (y : S) := ∑' u, K.r.stop s u * K.run y u

theorem hs_stopped (hs : 0 < s) (y : S) :
    HasSum (fun u => K.r.stop s u * K.run y u) (K.stopped s y) :=
  ((K.r.hs_stop hs).summable.of_nonneg_of_le
    (fun u => mul_nonneg (K.r.stop_nn hs u) (K.run_le u y).1)
    (fun u => mul_le_of_le_one_right (K.r.stop_nn hs u)
      ((K.run_le u y).2.trans (K.bound y)))).hasSum

theorem stopped_ok (hs : 0 < s) : K.Ok (K.stopped s) := by
  intro y
  constructor
  · exact (K.hs_stopped hs y).nonneg fun u =>
      mul_nonneg (K.r.stop_nn hs u) (K.run_le u y).1
  · simpa using hasSum_le
      (fun u => mul_le_mul_of_nonneg_left (K.run_le u y).2 (K.r.stop_nn hs u))
      (K.hs_stopped hs y) ((K.r.hs_stop hs).mul_right (K.pay y))

theorem balance (hs : 0 < s) (y : S) :
    (s+K.r.total) * K.stopped s y =
      K.r.total * K.act (K.stopped s) y + s * K.pay y := by
  have hp : HasSum (fun z : A × List A => K.r.stop s (z.1::z.2) * K.run y (z.1::z.2))
      ((K.r.total * K.act (K.stopped s) y) / (s+K.r.total)) := by
    refine hs_pair (fun z => mul_nonneg (K.r.stop_nn hs _) (K.run_le _ _).1)
      ?_ ((K.has_act (K.stopped_ok hs) y).div_const _)
    intro a
    apply (((K.hs_stopped hs (K.step y a)).mul_left (K.r.wt a)).div_const _).congr_fun
    intro u
    simp only [run, Rates.stop_cons']
    ring
  have he := (K.hs_stopped hs y).unique (hs_cons (f := fun u => K.r.stop s u * K.run y u) hp)
  rw [he, Rates.stop_nil, run, div_mul_eq_mul_div, ← add_div]
  exact mul_div_cancel₀ _ (K.r.total_pos hs).ne'


theorem act_error {f g : S → ℝ} (hf : K.Ok f) (hg : K.Ok g) {e : ℝ}
    (he : ∀ y, f y ≤ g y + e) (y : S) :
    K.r.total * K.act f y ≤ K.r.total * K.act g y + K.r.total * e := by
  apply hasSum_le _ (K.has_act hf y) ((K.has_act hg y).add (K.r.hs.mul_right _))
  intro a
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (he _) (K.r.nn a)

theorem limit_le_stopped (hs : 0 < s) (y : S) : K.limit y ≤ K.stopped s y := by
  let : Nonempty S := ⟨y⟩
  let d (x : S) := K.limit x - K.stopped s x
  let b := ⨆ x, d x
  have hbdd : BddAbove (Set.range d) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨x,rfl⟩
    exact (sub_le_self _ (K.stopped_ok hs x).1).trans ((K.limit_ok x).2.trans (K.bound x))
  have hx (x : S) : d x ≤ b := le_ciSup hbdd x
  have hb : b ≤ K.r.total * b / (s+K.r.total) := by
    apply ciSup_le
    intro x
    have he := K.act_error K.limit_ok (K.stopped_ok hs) (e := b)
      (fun z => by linarith [show K.limit z - K.stopped s z ≤ b from hx z]) x
    have hh := (K.has_act K.limit_ok x).unique (K.harmonic x)
    have ht := mul_le_mul_of_nonneg_left (K.limit_ok x).2 hs.le
    apply (le_div_iff₀ (K.r.total_pos hs)).mpr
    unfold d
    linarith only [he, hh, ht, K.balance hs x]
  have hb0 := (le_div_iff₀ (K.r.total_pos hs)).mp hb
  have h0 : b ≤ 0 := by
    apply nonpos_of_mul_nonpos_left _ hs
    linarith
  exact sub_nonpos.mp ((hx y).trans h0)


theorem stopped_le (hs : 0 < s) (n : ℕ) (y : S) :
    K.stopped s y ≤ K.value n y + n * s / K.r.total := by
  induction n generalizing y with
  | zero => simpa [value] using (K.stopped_ok hs y).2
  | succ n ih =>
    have he := K.act_error (K.stopped_ok hs) (K.ok n) ih y
    rw [mul_div_cancel₀ _ K.pos.ne'] at he
    apply le_of_mul_le_mul_left _ K.pos
    rw [value, mul_add, mul_div_cancel₀ _ K.pos.ne', Nat.cast_succ]
    linarith only [K.balance hs y, he, mul_le_mul_of_nonneg_left (K.bound y) hs.le,
      mul_nonneg hs.le (K.stopped_ok hs y).1]

theorem bound_limit {y : S} {c : ℝ} (h : ∀ s : ℝ, 0 < s → c ≤ K.stopped s y) :
    c ≤ K.limit y := by
  apply le_ciInf
  intro n
  by_contra! he
  let s := (c - K.value n y) * K.r.total / (n+1 : ℝ)
  have hs : 0 < s := div_pos (mul_pos (sub_pos.mpr he) K.pos) (by positivity)
  have hs' : ((n:ℝ)+1) * s = (c - K.value n y) * K.r.total :=
    mul_div_cancel₀ _ (by positivity : (n:ℝ)+1 ≠ 0)
  have hle := (h s hs).trans (K.stopped_le hs n y)
  have hb := (le_div_iff₀ K.pos).mp (sub_le_iff_le_add'.mpr hle)
  linarith only [hs, hs', hb]

theorem limit_eq (y : S) :
    K.limit y = ⨅ s : {s : ℝ // 0 < s}, K.stopped s y := by
  let : Nonempty {s : ℝ // 0 < s} := ⟨1, zero_lt_one⟩
  apply le_antisymm
  · exact le_ciInf fun s => K.limit_le_stopped s.2 y
  · apply K.bound_limit
    intro s hs
    have hb : BddBelow (Set.range fun t : {s : ℝ // 0 < s} => K.stopped t y) :=
      ⟨0, by rintro _ ⟨t,rfl⟩; exact (K.stopped_ok t.2 _).1⟩
    exact ciInf_le hb ⟨s,hs⟩

end LiouvilleProblem.Ray.Flow

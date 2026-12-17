import Ray.Source

/-! Recurrences for a specified set of letters. They treat all lower letters on either side
of the selected occurrence without conditioning on their values. -/
set_option autoImplicit false
noncomputable section
namespace LiouvilleProblem.Ray.TraceCalc
open Tensor Bank Classical

variable {C : ℕ → Alphabet} (d : Tensor.Geometry C) (W : Charge)

def out (z : ℕ) (u : Path) : List (Letter C) :=
  (d.ray.read z u).map fun a => oriented a.1 a.2

def stamp (z : ℕ) (b : Bool) : List (Letter C) :=
  match d.ray.locate z with
  | none => []
  | some j => [oriented j b]

theorem out_vertical (z : ℕ) (b : Bool) (u : Path) :
    out d z ((true,b)::u) = stamp d z b ++ out d z u := by
  unfold out stamp
  simp only [Geometry.read, Geometry.tag, Geometry.label, land, ↓reduceIte, List.map_append]
  cases d.ray.locate z <;> rfl

theorem out_up (z : ℕ) (u : Path) : out d z ((false,true)::u) = out d (z+1) u := by
  simp [out, Machine.read_up]

theorem out_down (z : ℕ) (u : Path) : out d (z+1) ((false,false)::u) = out d z u := by
  simp [out, Machine.read_down]

def prob (q : List (Letter C) → Prop) (z : ℕ) : ℝ :=
  d.ray.avg W z fun u => bit (q (out d z u))

theorem prob_bounds (q : List (Letter C) → Prop) (z : ℕ) :
    0 ≤ prob d W q z ∧ prob d W q z ≤ 1 :=
  d.ray.avg_bounds W z le_rfl fun _ => ⟨bit_nonneg _, bit_le _⟩

@[simp] theorem prob_zero (q : List (Letter C) → Prop) :
    prob d W q 0 = bit (q []) := d.ray.avg_zero W _


theorem prob_mono {q r : List (Letter C) → Prop} (h : ∀ l, q l → r l) (z : ℕ) :
    prob d W q z ≤ prob d W r z := by
  exact hasSum_le (fun u => mul_le_mul_of_nonneg_left (bit_mono (h _))
    (d.ray.mass_nonneg W z u))
    (d.ray.hs_avg W z _ (fun _ => ⟨bit_nonneg _, bit_le _⟩))
    (d.ray.hs_avg W z _ (fun _ => ⟨bit_nonneg _, bit_le _⟩))

theorem prob_eq {q r : List (Letter C) → Prop} (h : ∀ l, q l ↔ r l) (z : ℕ) :
    prob d W q z = prob d W r z := by rw [show q = r by funext l; exact propext (h l)]

theorem prob_compl (q : List (Letter C) → Prop) (z : ℕ) :
    prob d W (fun l => ¬q l) z = 1 - prob d W q z := by
  let f (u : Path) := bit (q (out d z u))
  have h := (d.ray.hs_mass W z).sub (d.ray.hs_avg W z f
    (fun _ => ⟨bit_nonneg _, bit_le _⟩))
  unfold prob Geometry.avg
  refine Eq.trans ?_ h.tsum_eq
  apply tsum_congr
  intro u
  by_cases hu : q (out d z u) <;> simp [f, bit, hu]

theorem prob_true (q : List (Letter C) → Prop) (h : ∀ l, q l) (z : ℕ) :
    prob d W q z = 1 := by
  simp [prob,Geometry.avg,bit,h,(d.ray.hs_mass W z).tsum_eq]

theorem prob_false (q : List (Letter C) → Prop) (h : ∀ l, ¬ q l) (z : ℕ) :
    prob d W q z = 0 := by simp [prob, Geometry.avg, bit, h]

theorem prob_lap (q : List (Letter C) → Prop) (n : ℕ) :
    laplacian (prob d W q) n = d.ray.toll W (n+1) *
      (prob d W (fun l => q (stamp d (n+1) true ++ l)) (n+1) +
       prob d W (fun l => q (stamp d (n+1) false ++ l)) (n+1) -
       2 * prob d W q (n+1)) := by
  have h := d.ray.avg_rule W n (fun u => bit (q (out d (n+1) u)))
    (fun _ => ⟨bit_nonneg _, bit_le _⟩)
  simp only [out_down, out_up, out_vertical] at h
  unfold laplacian prob
  linarith only [h]


def seen (q : Letter C → Prop) (l : List (Letter C)) := ∃ x ∈ l, q x

theorem seen_zero (q : Letter C → Prop) : prob d W (seen q) 0 = 0 := by
  rw [prob_zero]
  simp [seen,bit]

theorem seen_cons (q : Letter C → Prop) (x : Letter C) (z : ℕ) :
    prob d W (fun l => seen q (x::l)) z =
      prob d W (seen q) z + bit (q x) * (1 - prob d W (seen q) z) := by
  by_cases hx : q x
  · rw [prob_true _ _ _ (fun _ => ⟨x, List.mem_cons_self, hx⟩)]
    simp [bit, hx]
  · rw [show bit (q x) = 0 by simp [bit,hx], zero_mul, add_zero]
    apply prob_eq
    intro l
    simp [seen,hx]

theorem seen_lap (q : Letter C → Prop) (n : ℕ) :
    laplacian (prob d W (seen q)) n =
      source d W q n * (1 - prob d W (seen q) (n+1)) := by
  rw [prob_lap, source, Geometry.toll, stamp, stamp]
  cases h : d.ray.locate (n+1:ℕ) with
  | none => simp
  | some j =>
    simp only [List.singleton_append, seen_cons, both, edge, Tensor.Geometry.ray]
    ring

theorem seen_le (q : Letter C → Prop) (n : ℕ) :
    laplacian (prob d W (seen q)) n ≤ source d W q n := by
  rw [seen_lap]
  exact mul_le_of_le_one_right (source_nn _ _ _ _) (sub_le_self _ (prob_bounds _ _ _ _).1)


def unique (a : Letter C) (l : List (Letter C)) := high a.1 l = [a]

theorem unique_zero (a : Letter C) : prob d W (unique a) 0 = 0 := by
  rw [prob_zero]
  simp [unique,high,bit]

theorem high_empty (i : ℕ) (l : List (Letter C)) :
    high i l = [] ↔ ¬ seen (fun x => i ≤ x.1) l := by
  simp only [high, List.filter_eq_nil_iff, seen, not_exists, not_and, decide_eq_true_eq]

theorem unique_cons (a x : Letter C) (z : ℕ) :
    prob d W (fun l => unique a (x::l)) z =
      prob d W (unique a) z +
      bit (x=a) * (1 - prob d W (seen (fun y => a.1 ≤ y.1)) z) -
      bit (a.1 ≤ x.1) * prob d W (unique a) z := by
  by_cases hx : a.1 ≤ x.1
  · by_cases he : x = a
    · subst x
      have hh (l : List (Letter C)) :
          unique a (a::l) ↔ ¬ seen (fun y => a.1 ≤ y.1) l := by
        rw [← high_empty]
        simp [unique, high]
      rw [prob_eq d W hh z, prob_compl]
      simp [bit]
    · have hh (l : List (Letter C)) : ¬ unique a (x::l) := by
        simp [unique, high, hx, he]
      rw [prob_false d W _ hh z]
      simp [bit, hx, he]
  · have he : x ≠ a := by rintro rfl; exact hx le_rfl
    simp [bit, hx, he, show (fun l => unique a (x::l)) = unique a by
      funext l; simp [unique,high,hx]]


theorem unique_lap (a : Letter C) (n : ℕ) :
    laplacian (prob d W (unique a)) n =
      source d W (fun x => x=a) n *
        (1 - prob d W (seen (fun y => a.1 ≤ y.1)) (n+1)) -
      source d W (fun x => a.1 ≤ x.1) n * prob d W (unique a) (n+1) := by
  rw [prob_lap, source, source, Geometry.toll, stamp, stamp]
  cases h : d.ray.locate (n+1:ℕ) with
  | none => simp
  | some j =>
    simp only [List.singleton_append, unique_cons, both, edge, Tensor.Geometry.ray]
    ring

theorem prob_to_rates (q : List (Letter C) → Prop) :
    (d.ray.records W).mass (fun u => q (out d 1 u)) = prob d W q 1 / W.ε := by
  unfold Rates.mass prob Geometry.avg
  rw [div_eq_mul_inv, ← tsum_mul_right]
  apply tsum_congr
  intro u
  by_cases h : q (out d 1 u) <;> simp [h, bit, Geometry.records, div_eq_mul_inv]

end LiouvilleProblem.Ray.TraceCalc

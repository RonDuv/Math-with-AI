import Ray.Effective

/-! The first hitting law of zero in the positive half-line chain. A path is a finite list
of choices. Invalid and nonterminating prefixes have mass zero. -/
open scoped BigOperators
set_option autoImplicit false
noncomputable section
namespace LiouvilleProblem.Ray
open Tensor Classical

/-- First flag true records a traversal, false denotes a horizontal step.
The second flag chooses its orientation. -/
abbrev Choice := Bool × Bool
abbrev Path := List Choice

def land (n : ℕ) (a : Choice) : ℕ :=
  if a.1 then n else if a.2 then n+1 else n-1

namespace Geometry
variable {J : Type} (G : Geometry J) (W : Charge)

def cost (z : ℕ) (a : Choice) := if a.1 then G.toll W z else 1
def denom (z : ℕ) := 2 + 2*G.toll W z
def chance (z : ℕ) (a : Choice) := G.cost W z a / G.denom W z

theorem denom_pos (z : ℕ) : 0 < G.denom W z :=
  add_pos_of_pos_of_nonneg (by norm_num) (mul_nonneg (by norm_num) (G.toll_nonneg W z))

theorem chance_nn (z : ℕ) (a : Choice) : 0 ≤ G.chance W z a := by
  apply div_nonneg _ (G.denom_pos W z).le
  unfold cost
  split
  · exact G.toll_nonneg W _
  · exact zero_le_one

theorem chance_sum (z : ℕ) : ∑ a, G.chance W z a = 1 := by
  have h : ∑ a : Choice, G.cost W z a = G.denom W z := by
    simp [cost, denom, Fintype.sum_prod_type]
    ring
  simp only [chance, div_eq_mul_inv, ← Finset.sum_mul, h, mul_inv_cancel₀ (G.denom_pos W z).ne']

def tag (z : ℕ) (a : Choice) : List (J × Bool) :=
  if a.1 then (G.label z a.2).toList else []

def read (z : ℕ) : Path → List (J × Bool)
  | [] => []
  | a :: u => G.tag z a ++ read (land z a) u

def mass (z : ℕ) : Path → ℝ
  | [] => if z = 0 then 1 else 0
  | a :: u => if z = 0 then 0 else G.chance W z a * mass (land z a) u

theorem mass_nonneg (z : ℕ) (u : Path) : 0 ≤ G.mass W z u := by
  induction u generalizing z with
  | nil => rw [mass]; split <;> norm_num
  | cons a u ih =>
    rw [mass]
    split
    · exact le_rfl
    · exact mul_nonneg (G.chance_nn W z a) (ih _)

theorem mass_zero (u : Path) : G.mass W 0 u = if u = [] then 1 else 0 := by
  cases u <;> simp [mass]

theorem mass_cons (n : ℕ) (a : Choice) (u : Path) :
    G.mass W (n+1) (a::u) = G.chance W (n+1) a * G.mass W (land (n+1) a) u := by
  simp [mass]


/-- A truncated path sum has total mass at most one. -/
def cut (z m : ℕ) (u : Path) := if u.length ≤ m then G.mass W z u else 0

theorem cut_nn (z m : ℕ) (u : Path) : 0 ≤ G.cut W z m u := by
  unfold cut
  split
  · exact G.mass_nonneg W _ _
  · exact le_rfl

theorem cut_first (z m : ℕ) (h : z = 0 ∨ m = 0) (u : Path) :
    G.cut W z m u = if u = [] then G.mass W z [] else 0 := by
  rcases h with rfl|rfl <;> cases u <;> simp [cut, mass]

theorem cut_sums (z m : ℕ) :
    ∃ t : ℝ, t ≤ 1 ∧ HasSum (G.cut W z m) t := by
  have easy (i j : ℕ) (h : i=0 ∨ j=0) :
      ∃ t : ℝ, t ≤ 1 ∧ HasSum (G.cut W i j) t := by
    refine ⟨G.mass W i [], by rw [mass]; split <;> norm_num, ?_⟩
    apply (hasSum_ite_eq [] (G.mass W i [])).congr_fun
    intro u
    rw [G.cut_first W i j h]
  induction m generalizing z with
  | zero => exact easy z 0 (.inr rfl)
  | succ m ih =>
    cases z with
    | zero => exact easy 0 _ (.inl rfl)
    | succ n =>
      choose t ht hs using ih
      let q (a : Choice) := G.chance W (n+1) a * t (land (n+1) a)
      have hq : (∑ a, q a) ≤ 1 := by
        rw [← G.chance_sum W (n+1)]
        exact Finset.sum_le_sum fun _ _ => mul_le_of_le_one_right (G.chance_nn _ _ _) (ht _)
      have hh : HasSum (fun r : Choice × Path => G.cut W (n+1) (m+1) (r.1::r.2))
          (∑ a, q a) := by
        refine hs_pair (fun r => G.cut_nn _ _ _ _) ?_ (hasSum_fintype q)
        intro a
        apply ((hs (land (n+1) a)).mul_left (G.chance W (n+1) a)).congr_fun
        intro u
        simp [cut, mass_cons, mul_ite]
      refine ⟨_, ?_, hs_cons (f := G.cut W (n+1) (m+1)) hh⟩
      simpa [cut,mass] using hq

theorem mass_fin (z : ℕ) (s : Finset Path) :
    ∑ u ∈ s, G.mass W z u ≤ 1 := by
  let m := s.sup List.length
  obtain ⟨t,ht,hs⟩ := G.cut_sums W z m
  rw [Finset.sum_congr rfl (g := G.cut W z m) (fun u hu => by
    rw [cut, ite_eq_left (show u.length ≤ m from Finset.le_sup hu)])]
  exact (hs.summable.sum_le_tsum s (fun u _ => G.cut_nn _ _ _ _)).trans
    (hs.tsum_eq.le.trans ht)

theorem mass_summable (z : ℕ) : Summable (G.mass W z) :=
  summable_of_sum_le (G.mass_nonneg W z) (G.mass_fin W z)


def avg (z : ℕ) (f : Path → ℝ) : ℝ := ∑' u, G.mass W z u * f u

theorem hs_avg (z : ℕ) (f : Path → ℝ) (h : ∀ u, 0 ≤ f u ∧ f u ≤ 1) :
    HasSum (fun u => G.mass W z u * f u) (G.avg W z f) :=
  ((G.mass_summable W z).of_nonneg_of_le
    (fun u => mul_nonneg (G.mass_nonneg _ _ _) (h u).1)
    (fun u => mul_le_of_le_one_right (G.mass_nonneg _ _ _) (h u).2)).hasSum

theorem avg_zero (f : Path → ℝ) : G.avg W 0 f = f [] := by
  simp [avg, mass_zero, ite_mul]

theorem avg_cons (n : ℕ) (f : Path → ℝ) (h : ∀ u, 0 ≤ f u ∧ f u ≤ 1) :
    G.avg W (n+1) f =
      ∑ a : Choice, G.chance W (n+1) a * G.avg W (land (n+1) a) (fun u => f (a::u)) := by
  let q (a : Choice) := G.chance W (n+1) a * G.avg W (land (n+1) a) (fun u => f (a::u))
  have hh : HasSum (fun z : Choice × Path => G.mass W (n+1) (z.1::z.2) * f (z.1::z.2))
      (∑ a, q a) := by
    refine hs_pair (fun z => mul_nonneg (G.mass_nonneg _ _ _) (h _).1) ?_ (hasSum_fintype q)
    intro a
    apply ((G.hs_avg W (land (n+1) a) (fun u => f (a::u))
      (fun u => h _)).mul_left (G.chance W (n+1) a)).congr_fun
    intro u
    rw [mass_cons, mul_assoc]
  have ht := hs_cons (f := fun u => G.mass W (n+1) u * f u) hh
  simpa [avg,mass,q] using ht.tsum_eq


theorem avg_rule (n : ℕ) (f : Path → ℝ) (h : ∀ u, 0 ≤ f u ∧ f u ≤ 1) :
    (2 + 2 * G.toll W (n+1)) * G.avg W (n+1) f =
      G.avg W n (fun u => f ((false,false)::u)) +
      G.avg W (n+2) (fun u => f ((false,true)::u)) + G.toll W (n+1) *
      (G.avg W (n+1) (fun u => f ((true,true)::u)) +
       G.avg W (n+1) (fun u => f ((true,false)::u))) := by
  have he (a : Choice) :
      (2 + 2 * G.toll W (n+1)) * G.chance W (n+1) a = G.cost W (n+1) a :=
    mul_div_cancel₀ _ (G.denom_pos W _).ne'
  conv_lhs => rw [avg_cons G W n f h, Finset.mul_sum]
  simp only [← mul_assoc, he, Fintype.sum_prod_type, Fintype.sum_bool, cost, land,
    Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel]
  ring

theorem hs_mass (z : ℕ) : HasSum (G.mass W z) 1 := by
  let u (n : ℕ) := G.avg W n fun _ => 1
  have eu (n : ℕ) : u n = ∑' l, G.mass W n l := by simp [u, avg]
  have hu (n : ℕ) : 0 ≤ u n ∧ u n ≤ 1 := by
    rw [eu]
    exact ⟨tsum_nonneg (G.mass_nonneg _ _),
      Real.tsum_le_of_sum_le (G.mass_nonneg _ _) (G.mass_fin W n)⟩
  have hr (n : ℕ) : 2*u (n+1) = u (n+2) + u n := by
    have he := G.avg_rule W n (fun _ => 1) (fun _ => ⟨zero_le_one, le_rfl⟩)
    dsimp only [u]
    linarith
  apply (G.mass_summable W z).hasSum_iff.mpr
  rw [← eu, halfline_constant u hu hr z]
  exact G.avg_zero W (fun _ => 1)

theorem avg_bounds (z : ℕ) {f : Path → ℝ} {c : ℝ} (hc : c ≤ 1)
    (h : ∀ u, 0 ≤ f u ∧ f u ≤ c) :
    0 ≤ G.avg W z f ∧ G.avg W z f ≤ c := by
  have hf := G.hs_avg W z f fun u => ⟨(h u).1, (h u).2.trans hc⟩
  refine ⟨hf.nonneg (fun u => mul_nonneg (G.mass_nonneg W z u) (h _).1), ?_⟩
  simpa using hasSum_le (fun u => mul_le_mul_of_nonneg_left (h u).2 (G.mass_nonneg W z u))
    hf ((G.hs_mass W z).mul_right c)

end Geometry
end LiouvilleProblem.Ray

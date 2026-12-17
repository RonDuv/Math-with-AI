import IET35.SparseBound
import Mathlib.Analysis.Convex.Cone.Extension

/-! A stationary positive functional obtained by the Riesz extension theorem.
The cone contains both the desired payoff inequalities and all stationary
coboundaries. Averaging conjugates shows that it contains no negative constant. -/

set_option autoImplicit false
noncomputable section
namespace IET35.Sparse

def gen (ρ : Action) (i : Bool) : Equiv.Perm Point := ρ (FreeGroup.of i)

def bounded : Submodule ℝ (Point → ℝ) where
  carrier := {f | ∃ C : ℝ, ∀ x, |f x| ≤ C}
  zero_mem' := ⟨0, fun x => by simp⟩
  add_mem' := by
    rintro f g ⟨C, hc⟩ ⟨D, hd⟩
    exact ⟨C+D, fun x => (abs_add_le (f x) (g x)).trans (add_le_add (hc x) (hd x))⟩
  smul_mem' := by
    rintro a f ⟨C, hc⟩
    refine ⟨|a| * C, fun x => ?_⟩
    change |a*f x| ≤ _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hc x) (abs_nonneg _)

abbrev Vec := ↥bounded

theorem vec_ext {f g : Vec} (h : ∀ x, f.val x = g.val x) : f = g :=
  Subtype.ext (funext h)

def const (c : ℝ) : Vec := ⟨fun _ => c, |c|, fun _ => le_rfl⟩

def flag (E : Set Point) : Vec :=
  ⟨bit E, 1, fun x => by rw [abs_of_nonneg (bit_nonneg ..)]; exact bit_le_one ..⟩

def pull (p : Equiv.Perm Point) (f : Vec) : Vec :=
  ⟨fun x => f.val (p x), by
    obtain ⟨C, hc⟩ := f.property
    exact ⟨C, fun x => hc _⟩⟩

/-- The equal mixture of the two forward generators suffices. -/
def P (ρ : Action) (f : Vec) : Vec :=
  (1/2:ℝ) • (pull (gen ρ false) f + pull (gen ρ true) f)

theorem P_val (ρ : Action) (f : Vec) (x : Point) :
    (P ρ f).val x = (f.val (gen ρ false x) + f.val (gen ρ true x))/2 := by
  change (1/2:ℝ) * (f.val (gen ρ false x) + f.val (gen ρ true x)) = _
  ring

theorem P_bound (ρ : Action) (f : Vec) (C : ℝ) (h : ∀ x, |f.val x| ≤ C) (x : Point) :
    |(P ρ f).val x| ≤ C := by
  rw [P_val]
  have h₁ := abs_le.mp (h (gen ρ false x))
  have h₂ := abs_le.mp (h (gen ρ true x))
  exact abs_le.mpr ⟨by linarith, by linarith⟩

namespace Law

def empty : Law := ⟨Empty, inferInstance, Empty.elim, Empty.elim,
  (fun i => nomatch i), (fun i => nomatch i)⟩

def bal (b : Law) (ρ : Action) (x : Point) : ℝ := b.pay ρ x - b.mass / 10

@[simp] theorem bal_empty (ρ : Action) (x : Point) : empty.bal ρ x = 0 := by
  have he (f : Word → ℝ) : empty.avg f = 0 := by
    change (∑ i : Empty, empty.wt i * f (empty.atom i)) = 0
    simp
  simp [bal, pay, mass, he]

theorem bal_plus (b c : Law) (ρ : Action) (x : Point) :
    (b.plus c).bal ρ x = b.bal ρ x + c.bal ρ x := by
  simp only [bal, pay, mass, avg_plus]
  ring

theorem bal_scale (b : Law) (a : ℝ) (ha : 0 ≤ a) (ρ : Action) (x : Point) :
    (b.scale a ha).bal ρ x = a * b.bal ρ x := by
  simp only [bal, pay, mass, avg_scale]
  ring

def spread (b : Law) : Law :=
  ((b.translate (FreeGroup.of false)).plus (b.translate (FreeGroup.of true))).scale
    (1/2) (by norm_num)

theorem bal_spread (b : Law) (ρ : Action) (x : Point) :
    b.spread.bal ρ x = (b.bal ρ (gen ρ false x) + b.bal ρ (gen ρ true x))/2 := by
  rw [spread, bal_scale, bal_plus]
  simp only [bal, pay_translate, mass_translate, gen]
  ring

end Law

private def feasible (ρ : Action) (g : Vec) : Prop :=
  ∃ (b : Law) (f : Vec), ∀ x, b.bal ρ x + (P ρ f).val x - f.val x ≤ g.val x

private theorem feasible_pos (ρ : Action) (g : Vec) (hg : ∀ x, 0 ≤ g.val x) :
    feasible ρ g := by
  refine ⟨Law.empty, 0, fun x => ?_⟩
  rw [Law.bal_empty, P_val]
  change (0:ℝ) + (0 + 0)/2 - 0 ≤ g.val x
  simpa using hg x

private def cone (ρ : Action) : PointedCone ℝ Vec where
  carrier := {g | feasible ρ g}
  zero_mem' := feasible_pos ρ 0 (fun _ => le_rfl)
  add_mem' := by
    rintro g h ⟨b, f, hf⟩ ⟨c, r, hr⟩
    refine ⟨b.plus c, f + r, fun x => ?_⟩
    specialize hf x
    specialize hr x
    rw [Law.bal_plus, P_val]
    rw [P_val] at hf hr
    simp only [Submodule.coe_add, Pi.add_apply]
    linarith
  smul_mem' := by
    rintro ⟨a, ha⟩ g ⟨b, f, hf⟩
    refine ⟨b.scale a ha, a • f, fun x => ?_⟩
    specialize hf x
    rw [Law.bal_scale, P_val]
    rw [P_val] at hf
    change a*b.bal ρ x + (a*f.val (gen ρ false x) + a*f.val (gen ρ true x))/2 -
      a*f.val x ≤ a*g.val x
    linarith [mul_le_mul_of_nonneg_left hf ha]

/-- Telescope by conjugating a law one random step at a time. -/
private theorem telescope (ρ : Action) (b : Law) (f : Vec) (t C : ℝ)
    (ht : ∀ x, b.bal ρ x + (P ρ f).val x - f.val x ≤ t)
    (hf : ∀ x, |f.val x| ≤ C) (n : ℕ) :
    ∃ (c : Law) (g : Vec), (∀ x, |g.val x| ≤ C) ∧
      ∀ x, c.bal ρ x + g.val x - f.val x ≤ n*t := by
  induction n with
  | zero =>
    exact ⟨Law.empty, f, hf, fun x => by simp⟩
  | succ n ih =>
    obtain ⟨c, g, hg, hcg⟩ := ih
    refine ⟨b.plus c.spread, P ρ g, P_bound ρ g C hg, fun x => ?_⟩
    have hx := ht x
    rw [P_val] at hx
    rw [Law.bal_plus, Law.bal_spread, P_val, Nat.cast_succ]
    linarith [hcg (gen ρ false x), hcg (gen ρ true x)]

private theorem cone_nonneg (ρ : Action) (hp : PolyAction ρ) (hc : PickComm)
    (hinj : Function.Injective ρ) (t : ℝ) (h : const t ∈ cone ρ) : 0 ≤ t := by
  obtain ⟨b, f, ht⟩ := h
  obtain ⟨C, hf⟩ := f.property
  by_contra! hn
  obtain ⟨n, hnt⟩ := exists_nat_gt ((2*C)/(-t))
  obtain ⟨c, g, hg, hcg⟩ := telescope ρ b f t C ht hf n
  obtain ⟨x, hx⟩ := c.witness ρ hp hc hinj
  have hb : 0 ≤ c.bal ρ x := sub_nonneg.mpr hx
  have hlt := (div_lt_iff₀ (neg_pos.mpr hn)).mp hnt
  linarith [(abs_le.mp (hf x)).2, (abs_le.mp (hg x)).1, hcg x]

private def origin : Point := ⟨0, le_rfl, zero_lt_one⟩

private def constants : Submodule ℝ Vec where
  carrier := {f | ∀ x, f.val x = f.val origin}
  zero_mem' := fun _ => rfl
  add_mem' := fun hf hg x => congrArg₂ (· + ·) (hf x) (hg x)
  smul_mem' := fun a _ hf x => congrArg (a * ·) (hf x)

private def onConstants : Vec →ₗ.[ℝ] ℝ :=
  ⟨constants, { toFun := fun f => f.val.val origin
                map_add' := fun _ _ => rfl
                map_smul' := fun _ _ => rfl }⟩

/-- A positive normalized functional with the support gap and stationarity equations. -/
structure State (ρ : Action) where
  eval : Vec →ₗ[ℝ] ℝ
  norm : ∀ t, eval (const t) = t
  mono : ∀ (f g : Vec), (∀ x, f.val x ≤ g.val x) → eval f ≤ eval g
  stat : ∀ f, eval (P ρ f) = eval f
  gap : ∀ w, w ≠ 1 → 1/10 ≤ eval (flag (mov ρ w))

theorem state_exists (ρ : Action) (hp : PolyAction ρ) (hc : PickComm)
    (hinj : Function.Injective ρ) : Nonempty (State ρ) := by
  have h₁ : ∀ x : onConstants.domain, (x : Vec) ∈ cone ρ → 0 ≤ onConstants x := by
    rintro ⟨f, hf⟩ h
    have he : f = const (f.val origin) := vec_ext hf
    change f ∈ cone ρ at h
    rw [he] at h
    exact cone_nonneg ρ hp hc hinj _ h
  have h₂ : ∀ y : Vec, ∃ x : onConstants.domain, (x : Vec) + y ∈ cone ρ := by
    intro y
    obtain ⟨C, hC⟩ := y.property
    refine ⟨⟨const C, fun _ => rfl⟩, feasible_pos ρ _ (fun x => ?_)⟩
    change 0 ≤ C + y.val x
    linarith [(abs_le.mp (hC x)).1]
  obtain ⟨m, hm, hmpos⟩ := riesz_extension (cone ρ) onConstants h₁ h₂
  have hnorm (c : ℝ) : m (const c) = c := hm ⟨const c, fun _ => rfl⟩
  refine ⟨⟨m, hnorm, ?_, ?_, ?_⟩⟩
  · intro f g h
    have hi := hmpos (g - f) (feasible_pos ρ _ (fun x => sub_nonneg.mpr (h x)))
    rwa [map_sub, sub_nonneg] at hi
  · intro f
    have hpos : 0 ≤ m (P ρ f - f) := by
      apply hmpos
      refine ⟨Law.empty, f, fun x => ?_⟩
      rw [Law.bal_empty, zero_add]
      exact le_rfl
    have hneg : 0 ≤ m (f - P ρ f) := by
      apply hmpos
      refine ⟨Law.empty, -f, fun x => ?_⟩
      rw [Law.bal_empty, P_val]
      simp only [Submodule.coe_neg, Pi.neg_apply, Submodule.coe_sub, Pi.sub_apply, P_val]
      linarith
    rw [map_sub] at hpos hneg
    linarith
  · intro w hw
    have hpos : 0 ≤ m (flag (mov ρ w) - const (1/10)) := by
      apply hmpos
      refine ⟨Law.single w hw, 0, fun x => ?_⟩
      simp only [Law.bal, Law.mass, Law.pay, Law.avg_single, P_val]
      change hit ρ w x - (1:ℝ)/10 + (0+0)/2 - 0 ≤ hit ρ w x - 1/10
      linarith
    rwa [map_sub, hnorm, sub_nonneg] at hpos

end IET35.Sparse

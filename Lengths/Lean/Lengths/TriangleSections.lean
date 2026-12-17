import Lengths.TriangleZones
import Lengths.TrianglePara
import Lengths.WordsCollars

/-!
# End sections in the rotated frames

The same local side family is used in three rotations and in both orientations.
The seam chart is reflected by the involution in the global coordinates.
-/
set_option autoImplicit false
noncomputable section
open Filter Topology Real
namespace Lengths.Hyp.Triangle
open Lengths.Words (Letter Transfer Passages Ends phase radial clock)

def d (L : ℝ) : ℝ := exp (-L) / 2
def μ (L : ℝ) : ℝ := exp (-2 * L)

def offset (L : ℝ) (i j : Letter) : ℝ := if j = i + 1 then d L else -d L

def transfer (L : ℝ) : Transfer :=
  Words.affineTransfer (offset L) (fun i j => offset L j i) (fun _ _ => -μ L) (fun _ _ => -μ L)

theorem d_pos (L : ℝ) : 0 < d L := by unfold d; positivity

theorem μ_pos (L : ℝ) : 0 < μ L := exp_pos _

theorem μ_lt_one {L : ℝ} (hl : 0 < L) : μ L < 1 := by
  apply Real.exp_lt_one_iff.mpr
  linarith

theorem offset_abs (L : ℝ) (i j : Letter) : |offset L i j| = d L := by
  unfold offset
  split <;> simp [abs_of_pos (d_pos L)]

theorem cyclic_ne (i : Letter) : i ≠ i + 1 := by
  have h : ∀ j : Fin 3, j ≠ j + 1 := by decide
  exact h i

theorem cyclic_back (i : Letter) : i ≠ i + 1 + 1 := by
  have h : ∀ j : Fin 3, j ≠ j + 1 + 1 := by decide
  exact h i

theorem orientation {i j : Letter} (h : i ≠ j) : j = i + 1 ∨ i = j + 1 := by
  have h' : ∀ k l : Fin 3, k ≠ l → l = k + 1 ∨ k = l + 1 := by decide
  exact h' i j h

theorem transfer_in (L : ℝ) (i j : Letter) (v : ℝ) :
    (transfer L).input i j v = offset L i j + -μ L * v := rfl

theorem transfer_out (L : ℝ) (i j : Letter) (u : ℝ) :
    (transfer L).output i j u = offset L j i + -μ L * u := rfl

theorem transfer_pos (L : ℝ) (i : Letter) (v : ℝ) :
    (transfer L).input i (i + 1) v = d L - μ L * v := by
  simp [transfer_in, offset, sub_eq_add_neg]

theorem transfer_neg (L : ℝ) (i : Letter) (u : ℝ) :
    (transfer L).output i (i + 1) u = -d L - μ L * u := by
  simp [transfer_out, offset, cyclic_back i, sub_eq_add_neg]

abbrev Segment := ℝ → ℝ → ℝ → V

/-- Position on the chosen side before applying the ambient frame. -/
def central (P : Segment) : Passages V :=
  fun i j u v s =>
    if j = i + 1 then (side i).act (P u v s) else (side j).act (P v u (-s))

/-- Written in the clock variable, the chart is simply ψ centered at D. -/
def ends (ψ : V → V) (D : ℝ) : Ends V :=
  fun i t x y => (seamFrame D i).act (ψ (vec (t - phase x y - D) x y))

theorem clock_ends (ψ : V → V) (D : ℝ) (i : Letter) (t x y : ℝ) :
    clock (ends ψ D) i t x y = (seamFrame D i).act (ψ (vec (t - D) x y)) := by
  rw [clock, ends, add_sub_cancel_right]

theorem radial_ends (ψ : V → V) (D T : ℝ) (i : Letter) (x y r : ℝ) :
    radial (ends ψ D) T i x y r =
      (seamFrame D i).act (ψ (vec (T + r - D) (x * exp (-r)) (y * exp r))) := by
  rw [radial, clock_ends]

/-- Uniform families in the standard side and seam charts. The end clock of
the side equals L + a at either section. -/
structure CentralModel (P : Segment) (L : ℝ) : Prop where
  onAxis : ∀ s, P 0 0 s = cyl s 0 0
  cont : Continuous (fun p : ℝ × ℝ × ℝ => P p.2.1 p.2.2 p.1)
  incoming : ∀ u v, ∀ᶠ s in 𝓝 (-L),
    P u v s = rev.act (para (-s) (-μ L * v * exp (L + s)) (u * exp (-L - s)))
  outgoing : ∀ u v, ∀ᶠ s in 𝓝 L,
    P u v s = para s (μ L * u * exp (L - s)) (v * exp (s - L))

structure SeamModel (ψ : V → V) (A : ℝ) : Prop where
  onAxis : ∀ s, ψ (vec s 0 0) = cyl s 0 0
  cont : Continuous ψ
  left : ∀ s x y, s < -A → ψ (vec s x y) = para s x y
  reflects : ∀ s x y, swap.act (ψ (vec s x y)) = ψ (vec (-s) y x)

variable {P : Segment} {ψ : V → V} {L T A D : ℝ}

theorem SeamModel.reflection (h : SeamModel ψ A) (D : ℝ) (i : Letter) (t x y : ℝ) :
    (R D i).act (ends ψ D i t x y) = ends ψ D i (2 * D - t) y x := by
  rw [ends, R_seamFrame, h.reflects, ends, Words.phase_swap x y,
    show -(t - phase x y - D) = 2 * D - t - -phase x y - D by ring]

theorem shift_para (D t x y : ℝ) : (shift D).act (para t x y) = para (D + t) x y := by
  rw [para, shift_cyl, para, add_assoc]

theorem SeamModel.radial_para (h : SeamModel ψ A) (i : Letter) (x y r : ℝ)
    (hr : T + r - D < -A) :
    radial (ends ψ D) T i x y r = (E i).act (para (T + r) (x * exp (-r)) (y * exp r)) := by
  rw [radial_ends, h.left _ _ _ hr, seamFrame_act, shift_para, add_sub_cancel]

private theorem d_mul_exp (L s : ℝ) : d L * exp (L + s) = exp s / 2 := by
  rw [d, div_mul_eq_mul_div, ← exp_add, neg_add_cancel_left]

private theorem entry_algebra (L s v : ℝ) :
    -μ L * v * exp (L + s) + exp s / 2 = (d L - μ L * v) * exp (-(-L - s)) := by
  rw [show -(-L - s) = L + s by ring, sub_mul, d_mul_exp]
  ring

private theorem exit_algebra (L s u : ℝ) :
    -(μ L * u * exp (L - s)) - exp (-s) / 2 = (-d L - μ L * u) * exp (-(s - L)) := by
  rw [show -(s - L) = L - s by ring, sub_mul, neg_mul, sub_eq_add_neg L s, d_mul_exp]
  ring

theorem CentralModel.entry (h : CentralModel P L) (hm : SeamModel ψ A)
    (hD : L + a + A < D) (i : Letter) (u v : ℝ) :
    ∀ᶠ s in 𝓝 (-L), (side i).act (P u v s) =
      radial (ends ψ D) (L + a) i ((transfer L).input i (i + 1) v) u (-L - s) := by
  have hl : L + a - L - D + A < -L := by linarith
  filter_upwards [h.incoming u v, eventually_gt_nhds hl] with s hs hlt
  rw [hs, side_left, hm.radial_para _ _ _ _ (by linarith), transfer_pos, entry_algebra,
    show a - s = L + a + (-L - s) by ring]

theorem CentralModel.exit (h : CentralModel P L) (hm : SeamModel ψ A)
    (hD : L + a + A < D) (i : Letter) (u v : ℝ) :
    ∀ᶠ s in 𝓝 L, (side i).act (P u v s) =
      radial (ends ψ D) (L + a) (i + 1) ((transfer L).output i (i + 1) u) v (s - L) := by
  have hu : L < D - a - A := by linarith
  filter_upwards [h.outgoing u v, eventually_lt_nhds hu] with s hs hlt
  rw [hs, side_right, hm.radial_para _ _ _ _ (by linarith), transfer_neg, exit_algebra,
    show a + s = L + a + (s - L) by ring]

theorem central_forward (P : Segment) (i : Letter) (u v s : ℝ) :
    central P i (i + 1) u v s = (side i).act (P u v s) := by simp [central]

theorem central_reverse (P : Segment) (i : Letter) (u v s : ℝ) :
    central P (i + 1) i u v s = (side i).act (P v u (-s)) := by
  rw [central, ite_eq_right (cyclic_back i)]

theorem CentralModel.collars (h : CentralModel P L) (hm : SeamModel ψ A)
    (hD : L + a + A < D) (B : ℝ) :
    Words.CollarsAgree (ends ψ D) (central P) (transfer L) B L (L + a) := by
  intro i j hne u v _ _
  rcases orientation hne with rfl | rfl
  · constructor
    · filter_upwards [h.entry hm hD i u v] with s hs
      rw [central_forward, hs]
    · filter_upwards [h.exit hm hD i u v] with s hs
      rw [central_forward, hs]
  · constructor
    · have hneg : Tendsto (fun s : ℝ => -s) (𝓝 (-L)) (𝓝 L) := by
        simpa only [neg_neg] using (continuous_neg.tendsto (-L))
      filter_upwards [hneg.eventually (h.exit hm hD j v u)] with s hs
      rw [central_reverse, hs, show -s - L = -L - s by ring]
      rfl
    · have hneg : Tendsto (fun s : ℝ => -s) (𝓝 L) (𝓝 (-L)) := continuous_neg.tendsto L
      filter_upwards [hneg.eventually (h.entry hm hD j v u)] with s hs
      rw [central_reverse, hs, show -L - -s = s - L by ring]
      rfl

end Lengths.Hyp.Triangle

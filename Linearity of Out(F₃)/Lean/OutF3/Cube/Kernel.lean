import OutF3.Cube.Fit
import OutF3.CubeLift.Moves
import OutF3.Nielsen.Generation

/-!
Global detection uses the actual generating theorem. Nothing about a bounded
word search or the faithfulness of an auxiliary tuple action is required.
-/
set_option autoImplicit false
namespace OutF3.Cube
open OutF3.CubeLift

def Tracks (φ : MulAut F) (x : Target) : Prop :=
  ∀ α, chart α (act φ T) = right (x.f α) (chart (x.p α) T)

theorem tracks_one : Tracks 1 1 := by
  intro α
  simp

theorem Tracks.step {φ ψ : MulAut F} {x y : Target} {v : Equiv.Perm C}
    (h : Tracks φ x) (hc : Commute (act φ) v)
    (ht : v T = act ψ T) (hy : Fits y v) : Tracks (φ * ψ) (x * y) := by
  intro α
  have hc' : act φ (v T) = v (act φ T) :=
    congrArg (fun f : Equiv.Perm C => f T) hc.eq
  rw [map_mul, Equiv.Perm.mul_apply, ← ht, hc',
    ← Equiv.Perm.mul_apply, hy α, Equiv.Perm.mul_apply,
    h, Wreath.mul_f, right_mul, Equiv.Perm.mul_apply, Wreath.mul_p, Equiv.Perm.mul_apply]

theorem tracks_all (m : MulAut F →* Target)
    (hE : ∀ x y : Nielsen.Letter, x.1 ≠ y.1 → m (Nielsen.E x y) = read (move x y))
    (hD : m (Nielsen.signed (Nielsen.flipAt 2)) = D)
    (φ : MulAut F) : Tracks φ (m φ) := by
  induction φ using Nielsen.induction_on with
  | one => rw [map_one]; exact tracks_one
  | step φ x y hxy ih =>
    rw [map_mul, hE x y hxy]
    exact ih.step (act_applyWord φ _) (move_T x y) (fits_read _)
  | flip φ ih =>
    rw [map_mul, hD]
    exact ih.step (act_rev φ) rev_T fits_D

theorem detects (m : MulAut F →* Target)
    (hE : ∀ x y : Nielsen.Letter, x.1 ≠ y.1 → m (Nielsen.E x y) = read (move x y))
    (hD : m (Nielsen.signed (Nielsen.flipAt 2)) = D)
    (φ : MulAut F) (h : m φ = 1) : IsInner φ := by
  have ht := tracks_all m hE hD φ
  rw [h] at ht
  apply (act_T_iff φ).mp
  apply (chart (0, false)).injective
  simpa only [Wreath.one_p, Wreath.one_f, right_one, Equiv.Perm.one_apply] using ht (0, false)

end OutF3.Cube

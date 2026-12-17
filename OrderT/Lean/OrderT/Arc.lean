import OrderT.Periodic

/-! Uniform interpolation on compact arcs of the line modulo integer translations. -/
set_option autoImplicit false
noncomputable section
namespace OrderT.Arc

variable {a b c p q r s x L D : ℝ}

def interp (a b p q x : ℝ) : ℝ := p + (x-a)/(b-a)*(q-p)

theorem interp_left (a b p q : ℝ) : interp a b p q a = p := by simp [interp]

theorem interp_right (h : a < b) (p q : ℝ) : interp a b p q b = q := by
  simp [interp, (sub_pos.mpr h).ne']

theorem interp_id (h : a < b) (x : ℝ) : interp a b a b x = x := by
  simp only [interp, div_mul_cancel₀ _ (sub_pos.mpr h).ne']
  ring

theorem interp_seg (h : a < b) (k : Slope L (b-a) (q-p)) :
    OnSeg L a b (interp a b p q) := by
  intro x y _ xy _
  have hp : 0 < b-a := sub_pos.mpr h
  have t := k.scale (div_nonneg (sub_nonneg.mpr xy) hp.le)
  rw [div_mul_cancel₀ _ hp.ne'] at t
  rw [show interp a b p q y - interp a b p q x = (y-x)/(b-a)*(q-p) by
    unfold interp; ring]
  exact t

theorem interp_dep (h : a < b) (hx : a ≤ x) (hx' : x ≤ b)
    (hp : |p-r| ≤ D) (hq : |q-s| ≤ D) :
    |interp a b p q x - interp a b r s x| ≤ D := by
  let t := (x-a)/(b-a)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr h.le)
  have ht' : 0 ≤ 1-t :=
    sub_nonneg.mpr ((div_le_one (sub_pos.mpr h)).mpr (by linarith))
  calc
    _ = |(1-t)*(p-r) + t*(q-s)| := by unfold interp; dsimp [t]; congr 1; ring
    _ ≤ |(1-t)*(p-r)| + |t*(q-s)| := abs_add_le _ _
    _ = (1-t)*|p-r| + t*|q-s| := by
      rw [abs_mul, abs_mul, abs_of_nonneg ht', abs_of_nonneg ht]
    _ ≤ (1-t)*D + t*D :=
      add_le_add (mul_le_mul_of_nonneg_left hp ht') (mul_le_mul_of_nonneg_left hq ht)
    _ = D := by ring

theorem seg_congr {f g : ℝ → ℝ} (hf : OnSeg L a b f)
    (he : ∀ x, a ≤ x → x ≤ b → g x = f x) : OnSeg L a b g := by
  intro x y hx hxy hy
  rw [he _ hx (hxy.trans hy), he _ (hx.trans hxy) hy]
  exact hf hx hxy hy

theorem seg_id (hL : 1 ≤ L) (a b : ℝ) : OnSeg L a b id := by
  intro x y _ hxy _
  exact Slope.refl hL (sub_nonneg.mpr hxy)

/-- A common bi-Lipschitz bound for line segments of fixed horizontal length
and vertical lengths in a compact interval of positive reals. -/
theorem slopes_exist (dx δ M : ℝ) (hdx : 0 < dx) (hδ : 0 < δ) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ y, δ ≤ y → y ≤ M → Slope L dx y := by
  let L := max 1 (max (M/dx) (dx/δ))
  have hl : 1 ≤ L := le_max_left _ _
  refine ⟨L, hl, ?_⟩
  intro y hy hy'
  have h1 : M/dx ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have h2 : dx/δ ≤ L := (le_max_right _ _).trans (le_max_right _ _)
  exact ⟨hy'.trans ((div_le_iff₀ hdx).mp h1), ((div_le_iff₀ hδ).mp h2).trans
    (mul_le_mul_of_nonneg_left hy (zero_le_one.trans hl))⟩

theorem extended (f : Input → ℝ → ℝ) (a L C : ℝ) (hL : 1 ≤ L) (hC : 1 ≤ C)
    (hs : ∀ X, OnSeg L a (a+1) (f X)) (hp : ∀ X, f X (a+1) = f X a + 1)
    (hn : ∀ X Y ε, 0 ≤ ε → Near X Y ε →
      ∀ t, a ≤ t → t ≤ a+1 → |f X t - f Y t| ≤ C * ε) :
    ∃ B : Input → Lift, Admissible B ∧ ∀ X t, a ≤ t → t ≤ a+1 → B X t = f X t := by
  refine ⟨fun X => extend a (f X) hL (hs X) (hp X),
    ⟨L,C,hC,fun _ => extend_bi,?_⟩,fun _ _ hx hy => extend_eq hx hy⟩
  intro X Y ε he hne x
  exact extend_near (hn X Y ε he hne) x

end OrderT.Arc


import Surface29.CuspEdge

/-!
# Uniform bound for the ambient word metric

The input is any expression using the signed letters R, S, conjugation by a,
and conjugation by b. The conclusion concerns *every* conjugator for the
resulting image of c. Thus the result applies at minimal ambient length.
-/

set_option autoImplicit false
namespace Surface29.Certificate

theorem Uniform.enlarge {v w : Col} {j k : ℤ} (h : Uniform j v w) (hjk : j ≤ k) :
    Uniform k v w :=
  fun s hs => le_trans (h s hs) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hjk (abs_nonneg _)) (abs_nonneg _))

theorem Uniform.scale_right {v w : Col} {j : ℤ} (h : Uniform j v w) (r : Eis) :
    Uniform j v (w.scale r) := by
  intro s hs
  have e : v.wedge (w.scale r) = r * v.wedge w := by
    have ht := Col.wedge_scale v w 1 r
    have hv : v.scale 1 = v := by simp [Col.scale]
    rwa [hv, one_mul] at ht
  unfold Near
  rw [e, Eis.norm_mul, Form.eval_scale, abs_mul, abs_of_nonneg (Eis.norm_nonneg _)]
  exact (mul_le_mul_of_nonneg_left (h s hs) r.norm_nonneg).trans_eq (by ring)

end Surface29.Certificate
namespace Surface29.Nielsen
open Certificate

def Step (g : Aut) : Prop := Signed g ∨
  ∃ x : K, (x = a ∨ x = b ∨ x = a⁻¹ ∨ x = b⁻¹) ∧ g = MulAut.conj x

open scoped Classical in
noncomputable def ambient : Finset Aut := {R,S,MulAut.conj a,MulAut.conj b}

theorem isStep {g : Aut} (h : g ∈ ambient ∨ g⁻¹ ∈ ambient) : Step g := by
  classical
  simp only [ambient, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with (rfl|rfl|rfl|rfl)|(h|h|h|h)
  · exact .inl (.inl rfl)
  · exact .inl (.inr (.inl rfl))
  · exact .inr ⟨_,.inl rfl,rfl⟩
  · exact .inr ⟨_,.inr (.inl rfl),rfl⟩
  · exact .inl (.inr (.inr (.inl (inv_eq_iff_eq_inv.mp h))))
  · exact .inl (.inr (.inr (.inr (inv_eq_iff_eq_inv.mp h))))
  · exact .inr ⟨_,.inr (.inr (.inl rfl)), by rw [map_inv, ← h, inv_inv]⟩
  · exact .inr ⟨_,.inr (.inr (.inr rfl)), by rw [map_inv, ← h, inv_inv]⟩

theorem conj_move (δ : Aut) (x : K) :
    δ * MulAut.conj x = MulAut.conj (δ x) * δ := by
  apply MulEquiv.ext
  intro y
  simp [MulAut.mul_apply, MulAut.conj_apply]

def factor : ℤ := 96 * edgeConstant
theorem factor_ge : 1 ≤ factor := by decide +kernel

def Track (g : Aut) (n : ℕ) : Prop :=
  ∃ (k : K) (δ : Aut), Normal δ ∧ δ c = c ∧ g = MulAut.conj k * δ ∧
  Uniform (factor ^ n) base ((rho k).act base)

theorem track_one : Track 1 0 := by
  refine ⟨1,1,normal_one,rfl,by simp,?_⟩
  rw [map_one, Mat.act_one, pow_zero]
  intro s _
  have hb : base.wedge base = 0 := by decide +kernel
  unfold Near
  rw [hb, Eis.norm_zero,one_mul]
  exact mul_nonneg (abs_nonneg _) (abs_nonneg _)

theorem Track.step {g f : Aut} {n : ℕ} (h : Track g n) (hf : Step f) :
    Track (g*f) (n+1) := by
  obtain ⟨k,δ,hd,hc,rfl,hk⟩ := h
  rcases hf with hs | ⟨x,hx,rfl⟩
  · refine ⟨k, δ*f, hd.step hs, ?_, mul_assoc _ _ _, hk.enlarge ?_⟩
    · rw [MulAut.mul_apply,hs.fixes,hc]
    · exact pow_le_pow_right₀ factor_ge (Nat.le_succ _)
  · refine ⟨k*δ x, δ, hd, hc, ?_, ?_⟩
    · rw [mul_assoc, conj_move, ← mul_assoc, ← map_mul]
    · have hx' : Good (δ x) := by
        rcases hx with rfl|rfl|rfl|rfl
        · exact hd.edges.1
        · exact hd.edges.2
        · rw [map_inv]; exact hd.edges.1.inv
        · rw [map_inv]; exact hd.edges.2.inv
      have hz := Uniform.act hx' (g := rho k) (by simp)
      rw [← Mat.mul_act, ← map_mul] at hz
      have he : factor ^ (n+1) = 96 * (factor ^ n) * edgeConstant := by
        rw [pow_succ]; unfold factor; ring
      rw [he]
      intro s hs
      exact Near.compose hs (one_le_pow₀ factor_ge) edge_ge (eval_valid hs k) (hk s hs) (hz s hs)

theorem track_word (w : List Aut) (h : ∀ f ∈ w, Step f) : Track w.prod w.length := by
  induction w using List.reverseRecOn with
  | nil => exact track_one
  | append_singleton w f ih =>
    rw [List.forall_mem_append] at h
    rw [List.prod_append, List.prod_singleton, List.length_append, List.length_singleton]
    exact (ih h.1).step (h.2 _ (by simp))

theorem parabolic_line {v : Col} (e : (rho c).act v = v.scale (-1)) :
    v = base.scale v.q := by
  have hm : rho c = ⟨⟨-5,2⟩,⟨2,2⟩,⟨-2,4⟩,⟨3,-2⟩⟩ := by rw [rho_c]; decide +kernel
  rw [hm] at e
  have hx := congrArg (fun w => w.q.x) e
  have hy := congrArg (fun w => w.q.y) e
  apply Col.ext
  · apply Eis.ext <;>
      simp only [Mat.act, Col.scale, base, Eis.mul_x, Eis.mul_y, Eis.add_x, Eis.add_y,
        Eis.neg_x, Eis.neg_y, Eis.one_x, Eis.one_y] at hx hy ⊢ <;> omega
  · simp [base, Col.scale]

theorem central_scale (g : K) (h : c*g = g*c) :
    ∃ r : Eis, (rho g).act base = base.scale r := by
  refine ⟨_, parabolic_line ?_⟩
  rw [← Mat.mul_act, ← map_mul, h, map_mul, Mat.mul_act, c_base, Mat.act_scale]

theorem Track.bound {g : Aut} {n : ℕ} (h : Track g n)
    {l : K} (hc : g c = l*c*l⁻¹) : Uniform (factor ^ n) base ((rho l).act base) := by
  obtain ⟨k,δ,_,hδ,rfl,hk⟩ := h
  rw [MulAut.mul_apply,hδ,MulAut.conj_apply] at hc
  have e : c * (k⁻¹*l) = (k⁻¹*l) * c := by
    calc
      _ = k⁻¹ * (k*c*k⁻¹) * l := by group
      _ = _ := by rw [hc]; group
  obtain ⟨r,hr⟩ := central_scale _ e
  have el : (rho l).act base = ((rho k).act base).scale r := by
    rw [← Mat.act_scale, ← hr, ← Mat.mul_act, ← map_mul, mul_inv_cancel_left]
  rw [el]
  exact hk.scale_right r

/-- For the very same word metric test as in the problem, control the
displacement of the peripheral fixed line at any proposed word length. -/
theorem ambient_projection {g : Aut} {n : ℕ} (h : Within ambient 1 g n)
    {k : K} (hc : g c = k*c*k⁻¹) :
    Uniform (factor ^ n) base ((rho k).act base) := by
  obtain ⟨w,hlen,hw,hp⟩ := h
  rw [one_mul] at hp
  subst g
  exact ((track_word w (fun f hf => isStep (hw f hf))).bound hc).enlarge
    (pow_le_pow_right₀ factor_ge hlen)

end Surface29.Nielsen

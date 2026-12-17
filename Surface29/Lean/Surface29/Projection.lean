import Surface29.Certificate
import Surface29.ProjectionCut
import Surface29.ProjectionMeeting
import Surface29.ProjectionWords

/-!
# Uniform algebraic projection estimate for positive words

At each cut of an arbitrary positive word, move the two endpoint columns and
the Hermitian form by the inverse prefix. If their determinant quotient were too
large, the cut lemma would force eleven consecutive forms in the finite graph.
The verified exclusion of a path of length ten gives the desired uniform bound.
-/
set_option autoImplicit false
namespace Surface29.Certificate

def prefixMat (w : List Bool) (i : ℕ) : Mat := word (w.take i)
def leftCol (w : List Bool) (i : ℕ) : Col := (prefixMat w i).adj.act cusp
def rightCol (w : List Bool) (i : ℕ) : Col := (word (w.drop i)).act cusp

def cutForm (s : Form) (w : List Bool) (i : ℕ) : Form := (s.raw (prefixMat w i)).canon

@[simp] theorem det_prefix (w : List Bool) (i : ℕ) : (prefixMat w i).det = 1 :=
  det_word _

theorem prefix_succ (w : List Bool) {i : ℕ} (hi : i < w.length) :
    prefixMat w (i+1) = prefixMat w i * letter w[i] := by
  unfold prefixMat
  rw [List.take_succ_eq_append_getElem hi, word_append, word_cons, word_nil, mul_one]

theorem prefix_left (w : List Bool) (i : ℕ) :
    (prefixMat w i).act (leftCol w i) = cusp :=
  Mat.act_adj_cancel (det_prefix w i) _

theorem prefix_right (w : List Bool) (i : ℕ) :
    (prefixMat w i).act (rightCol w i) = (word w).act cusp := by
  unfold prefixMat rightCol
  rw [← Mat.mul_act, ← word_append, List.take_append_drop]

theorem left_step (w : List Bool) {i : ℕ} (hi : i < w.length) :
    (leftCol w (i+1)).norm ≤ 7 * (leftCol w i).norm := by
  unfold leftCol
  rw [prefix_succ w hi, Mat.adj_product, Mat.mul_act]
  exact norm_adj_letter _ _

theorem right_step (w : List Bool) {i : ℕ} (hi : i < w.length) :
    (rightCol w i).norm ≤ 7 * (rightCol w (i+1)).norm := by
  unfold rightCol
  rw [List.drop_eq_getElem_cons hi, word_cons, Mat.mul_act]
  exact norm_act_letter _ _

theorem cut_hadamard (w : List Bool) (i : ℕ) :
    (cusp.wedge ((word w).act cusp)).norm ≤ (leftCol w i).norm * (rightCol w i).norm := by
  have h := (prefixMat w i).wedge_act (leftCol w i) (rightCol w i)
  rw [det_prefix, one_mul, prefix_left, prefix_right] at h
  rw [h]
  exact Col.hadamard _ _

theorem cut_step {s : Form} (hs : s.Valid) (w : List Bool) {i : ℕ} (hi : i < w.length) :
    pull (cutForm s w i) (letter w[i]) = cutForm s w (i + 1) := by
  unfold cutForm
  rw [prefix_succ w hi, Form.raw_mul,
    (hs.raw_det_one (det_prefix w i)).pull_canon (det_letter w[i])]

theorem cut_live {s : Form} (hs : s.Valid) (w : List Bool) {i : ℕ}
    (hi : 4 ≤ i) (hi' : i ≤ w.length)
    (hx : 2401 * |s.eval cusp| ≤ (leftCol w i).norm)
    (hy : 2401 * |s.eval ((word w).act cusp)| ≤ (rightCol w i).norm) :
    Live (cutForm s w i) := by
  have h := hs.raw_det_one (det_prefix w i)
  have hleft : SmallDisk 0 (leftCol w i) :=
    inverse_word_small (w.take i) (by rw [List.length_take]; omega)
  have hright : SmallDisk center (rightCol w i) := word_small (w.drop i)
  apply h.canon.live_of_small h.canon_pos hleft hright
  · linarith only [hx, hs.cusp_pos]
  · have hp := (hs.raw_det_one (det_word w)).cusp_pos
    rw [Form.raw_eval] at hp
    linarith only [hy, hp]
  · rwa [Form.abs_canon_eval, Form.raw_eval, prefix_left]
  · rwa [Form.abs_canon_eval, Form.raw_eval, prefix_right]

/-- Exact determinant-quotient estimate, for every integral Hermitian form
of discriminant 23 and every word in the positive alphabet A,B, including
the empty word. The squared modulus is `Eis.norm`. -/
theorem projection_bound (s : Form) (hs : s.Valid) (w : List Bool) :
    (cusp.wedge ((word w).act cusp)).norm ≤
      7^20 * |s.eval cusp| * |s.eval ((word w).act cusp)| := by
  by_contra! hlarge
  have hb := (hs.raw_det_one (det_word w)).cusp_pos
  rw [Form.raw_eval] at hb
  obtain ⟨j,hj,hj',hwindow⟩ := eleven_cuts
      (X := fun i => (leftCol w i).norm) (Y := fun i => (rightCol w i).norm)
      (n := w.length) hs.cusp_pos hb
      (fun i => (leftCol w i).norm_nonneg) (fun i => (rightCol w i).norm_nonneg)
      (by simpa [prefixMat] using congrArg Col.norm (prefix_left w 0))
      (by simp [rightCol])
      (fun _ hi => left_step w hi) (fun _ hi => right_step w hi)
      (fun i _ => hlarge.trans_le (cut_hadamard w i))
  apply no_ten_steps (fun k => cutForm s w (j+k))
  · intro k hk
    exact cut_live hs w (by omega) (by omega) (hwindow k hk).1 (hwindow k hk).2
  · intro k hk
    have hlt : j + k < w.length := by omega
    exact ⟨w[j+k], cut_step hs w hlt⟩

end Surface29.Certificate

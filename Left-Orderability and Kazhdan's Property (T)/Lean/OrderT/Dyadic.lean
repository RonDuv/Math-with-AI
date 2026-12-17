import OrderT.Arc

/-! Copies supported in successive halves of the remaining interval. We
truncate at depth n, prove uniform estimates independent of n, and observe
that the values stabilize at each point. -/
set_option autoImplicit false

noncomputable section
namespace OrderT.Dyadic
open Arc

def rise (t : ℝ) := (1+t)/2
def down (s : ℝ) := 2*s - 1

theorem down_rise (t : ℝ) : down (rise t) = t := by unfold down rise; ring

def trunc (f : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, t => t
  | n+1, t =>
      if t ≤ 1/2 then t
      else if t ≤ 3/4 then f t else rise (trunc f n (down t))

variable {f g : ℝ → ℝ} {s t L D : ℝ}

theorem trunc_left (f : ℝ → ℝ) (n : ℕ) (ht : t ≤ 1/2) : trunc f n t = t := by
  cases n with
  | zero => rfl
  | succ n => rw [trunc, ite_eq_left ht]

theorem trunc_mid (h : f (1/2) = 1/2) (n : ℕ) (ht : 1/2 ≤ t) (hu : t ≤ 3/4) :
    trunc f (n+1) t = f t := by
  rcases ht.eq_or_lt with rfl|he
  · rw [trunc_left _ _ le_rfl,h]
  · rw [trunc, ite_eq_right he.not_ge,ite_eq_left hu]

theorem trunc_right (h : f (3/4) = 3/4) (n : ℕ) (ht : 3/4 ≤ t) :
    trunc f (n+1) t = rise (trunc f n (down t)) := by
  rw [trunc, ite_eq_right (by linarith : ¬ t ≤ 1/2)]
  rcases ht.eq_or_lt with rfl|he
  · rw [ite_eq_left le_rfl, h, trunc_left _ _ (by unfold down; norm_num)]
    norm_num [rise,down]
  · rw [ite_eq_right he.not_ge]

theorem trunc_one (f : ℝ → ℝ) (n : ℕ) : trunc f n 1 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [trunc, ite_eq_right (by norm_num : ¬(1 : ℝ) ≤ 1/2),
      ite_eq_right (by norm_num : ¬(1 : ℝ) ≤ 3/4),show down 1 = 1 by norm_num [down],ih]
    norm_num [rise]


theorem trunc_seg (hl : 1 ≤ L) (h₁ : f (1/2) = 1/2) (h₂ : f (3/4) = 3/4)
    (hs : OnSeg L (1/2) (3/4) f) (n : ℕ) : OnSeg L 0 1 (trunc f n) := by
  induction n with
  | zero => exact seg_id hl 0 1
  | succ n ih =>
    have a : OnSeg L 0 (1/2) (trunc f (n+1)) :=
      seg_congr (seg_id hl _ _) (fun _ _ hx => trunc_left f _ hx)
    have b : OnSeg L (1/2) (3/4) (trunc f (n+1)) :=
      seg_congr hs (fun _ hx hy => trunc_mid h₁ n hx hy)
    apply (a.join b).join
    intro s t hs hst ht
    rw [trunc_right h₂ _ (hs.trans hst),trunc_right h₂ _ hs]
    have hs' : 0 ≤ down s := by unfold down; linarith
    have hst' : down s ≤ down t := by unfold down; linarith
    have ht' : down t ≤ 1 := by unfold down; linarith
    have v := (ih hs' hst' ht').scale (show (0 : ℝ) ≤ 1/2 by norm_num)
    rw [show 1/2 * (down t - down s) = t-s by unfold down; ring] at v
    rw [show rise (trunc f n (down t)) - rise (trunc f n (down s)) =
      1/2 * (trunc f n (down t) - trunc f n (down s)) by unfold rise; ring]
    exact v

theorem trunc_dep (hd : 0 ≤ D)
    (he : ∀ x, 1/2 ≤ x → x ≤ 3/4 → |f x - g x| ≤ D) (n : ℕ) (t : ℝ) :
    |trunc f n t - trunc g n t| ≤ D := by
  induction n generalizing t with
  | zero => simpa [trunc] using hd
  | succ n ih =>
    rw [trunc,trunc]
    split
    · simpa using hd
    split
    · exact he _ (by linarith) (by assumption)
    have e := abs_le.mp (ih (down t))
    unfold rise
    apply abs_le.mpr
    constructor <;> linarith

theorem stabilizes (f : ℝ → ℝ) (N : ℕ) (ht : 1/2 ≤ (2:ℝ)^N * (1-t)) :
    ∀ m, N ≤ m → trunc f m t = trunc f N t := by
  induction N generalizing t with
  | zero =>
    rw [pow_zero,one_mul] at ht
    intro m _
    rw [trunc_left f m (by linarith)]
    rfl
  | succ N ih =>
    rintro (_|m) hm
    · exact (Nat.not_succ_le_zero _ hm).elim
    rw [trunc,trunc]
    split
    · rfl
    split
    · rfl
    have e : 1/2 ≤ (2:ℝ)^N * (1-down t) := by
      rw [show (2:ℝ)^N * (1-down t) = 2^(N+1) * (1-t) by
        unfold down; rw [pow_succ]; ring]
      exact ht
    rw [ih e m (Nat.le_of_succ_le_succ hm)]


theorem depth_exists (t : ℝ) : ∃ N : ℕ, t < 1 → 1/2 ≤ (2:ℝ)^N * (1-t) := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ((1/2)/(1-t)) (show (1:ℝ) < 2 by norm_num)
  exact ⟨n,fun e => (div_le_iff₀ (sub_pos.mpr e)).mp hn.le⟩

def depth (t : ℝ) : ℕ := (depth_exists t).choose
def copies (f : ℝ → ℝ) (t : ℝ) := trunc f (depth t) t

theorem copies_eq (f : ℝ → ℝ) (ht : t ≤ 1) {n : ℕ} (hn : depth t ≤ n) :
    copies f t = trunc f n t := by
  rcases ht.eq_or_lt with rfl|e
  · rw [copies,trunc_one,trunc_one]
  exact (stabilizes f (depth t) ((depth_exists t).choose_spec e) n hn).symm

theorem copies_left (f : ℝ → ℝ) (ht : t ≤ 1/2) : copies f t = t := trunc_left f _ ht

theorem copies_mid (h : f (1/2) = 1/2) (ht : 1/2 ≤ t) (hu : t ≤ 3/4) :
    copies f t = f t := by
  rw [copies_eq f (show t ≤ 1 by linarith) (Nat.le_succ (depth t)), trunc_mid h _ ht hu]

theorem copies_rise (h : f (3/4) = 3/4) (ht : 1/2 ≤ t) (hu : t ≤ 1) :
    copies f (rise t) = rise (copies f t) := by
  let n := max (depth (rise t)) (depth t)
  have ha : depth (rise t) ≤ n+1 := (le_max_left _ _).trans (Nat.le_succ n)
  have hb : depth t ≤ n := le_max_right _ _
  rw [copies_eq f (by unfold rise; linarith) ha,copies_eq f hu hb,
    trunc_right h _ (by unfold rise; linarith),down_rise]

theorem copies_seg (hl : 1 ≤ L) (h₁ : f (1/2) = 1/2) (h₂ : f (3/4) = 3/4)
    (hs : OnSeg L (1/2) (3/4) f) : OnSeg L 0 1 (copies f) := by
  intro s t h₀ hst ht
  rw [copies_eq f ht (le_max_right (depth s) (depth t)),
    copies_eq f (hst.trans ht) (le_max_left (depth s) (depth t))]
  exact trunc_seg hl h₁ h₂ hs _ h₀ hst ht


/-- Assemble a uniformly controlled family from a family on [1/2,3/4]. -/
theorem recipe {C : ℝ} (u : Input → ℝ → ℝ) (hl : 1 ≤ L) (hc : 1 ≤ C)
    (h₁ : ∀ X, u X (1/2) = 1/2) (h₂ : ∀ X, u X (3/4) = 3/4)
    (hs : ∀ X, OnSeg L (1/2) (3/4) (u X))
    (hn : ∀ X Y ε, 0 ≤ ε → Near X Y ε →
      ∀ s, 1/2 ≤ s → s ≤ 3/4 → |u X s - u Y s| ≤ C * ε) :
    ∃ p : Recipe, ∀ X,
      (∀ t, 0 ≤ t → t ≤ 1/2 → p.val X t = t) ∧
      (∀ t, 1/2 ≤ t → t ≤ 3/4 → p.val X t = u X t) ∧
      (∀ t, 1/2 ≤ t → t ≤ 1 → p.val X (rise t) = rise (p.val X t)) := by
  have hseg (X : Input) : OnSeg L 0 (0+1) (copies (u X)) := by
    rw [zero_add]
    exact copies_seg hl (h₁ X) (h₂ X) (hs X)
  have hp (X : Input) : copies (u X) (0+1) = copies (u X) 0 + 1 := by
    rw [copies_left _ (show (0:ℝ) ≤ 1/2 by norm_num),zero_add,copies,trunc_one]
  obtain ⟨P,hP,he⟩ := extended (fun X => copies (u X)) 0 L C hl hc hseg hp
    (fun X Y ε hε hxy t _ _ =>
      trunc_dep (mul_nonneg (zero_le_one.trans hc) hε) (hn X Y ε hε hxy) (depth t) t)
  have hleft (X : Input) (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1/2) : P X t = t := by
    rw [he _ t ht (by linarith), copies_left _ hu]
  refine ⟨⟨P,hP,fun X => hleft X 0 le_rfl (by norm_num)⟩,fun X => ⟨hleft X,?_,?_⟩⟩
  · intro t ht hu
    change P X t = _
    rw [he _ _ (by linarith) (by linarith),copies_mid (h₁ X) ht hu]
  · intro t ht hu
    change P X (rise t) = rise (P X t)
    rw [he _ (rise t) (by unfold rise; linarith) (by unfold rise; linarith),
      he _ t (by linarith) (by linarith), copies_rise (h₂ X) ht hu]

end OrderT.Dyadic


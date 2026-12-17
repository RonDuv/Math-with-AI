import IET35.TowerLabels
import IET35.TowerBins
import IET35.TowerCharge

/-! Simultaneously choose a small-boundary partition and many words with few cuts
in the union and in each prescribed part. -/
set_option autoImplicit false
noncomputable section
namespace IET35
open Finset
open scoped Classical
namespace Tower

variable {ρ : Action} {μ : Mean} {u : Word} {t N : ℕ}

private theorem bin_size (ht : 40 ≤ t) :
    2 * ((t^4 : ℕ) : ℝ) * (1/(t:ℝ)^5) ≤ 1/20 := by
  have h : (40 : ℝ) ≤ t := by exact_mod_cast ht
  have hp : 0 < (t : ℝ) := by linarith
  push_cast
  have he : 2 * (t:ℝ)^4 * (1/(t:ℝ)^5) = 2 / (t:ℝ) := by field_simp
  rw [he, div_le_iff₀ hp]
  linarith

private theorem to_partition (B : Book ρ) (ht : 40 ≤ t)
    (hN : 0 < N) (W₀ : Finset Word) (hW : W₀.card = 2^N)
    (hwl : ∀ w ∈ W₀, wl w ≤ N)
    {α : Type} {s : Finset Point} {F : Point → α} {T : Finset α}
    (hs : s.card ≤ N / t^5)
    (hmov : CutsSet s (mov ρ u)) (hc : OnCells s F)
    (hbound : μ {x | F x ≠ F (ρ u x)} ≤ 1/(t:ℝ)^4)
    (hres : 1/10 ≤ μ {x | x ∈ mov ρ u ∧ F x ∈ T})
    (hsmall : ∀ a ∈ T, μ {x | F x = a} ≤ 1/(t:ℝ)^5) :
    TowerOut μ ρ B u W₀ (320*B.C) N t := by
  have ht0 : 0 < t := by omega
  have htR : 0 < (t : ℝ) := by exact_mod_cast ht0
  let P : α → Set Point := fun a => {x | x ∈ mov ρ u ∧ F x = a}
  have hd : ∀ a b, a ≠ b → Disjoint (P a) (P b) :=
    fun a b hab => Set.disjoint_left.mpr fun _ ha hb => hab (ha.2.symm.trans hb.2)
  have hp (r : Finset α) (x : Point) :
      x ∈ (⋃ a ∈ r, P a) ↔ x ∈ mov ρ u ∧ F x ∈ r := by
    constructor
    · intro h
      obtain ⟨a, ha, hx⟩ := Set.mem_iUnion₂.mp h
      exact ⟨hx.1, hx.2.symm ▸ ha⟩
    · rintro ⟨hx, hFx⟩
      exact Set.mem_iUnion₂.mpr ⟨F x, hFx, hx, rfl⟩
  have hmass : 1/10 ≤ ∑ a ∈ T, μ (P a) := by
    rw [← μ.biUnion T P (fun i _ j _ => hd i j)]
    have he : (⋃ a ∈ T, P a) = {x | x ∈ mov ρ u ∧ F x ∈ T} := Set.ext (hp T)
    rw [he]
    exact hres
  let Z : ℝ := 2 * B.C * N * W₀.card
  have hZ : 0 < Z := by
    have := B.Cpos
    have hWpos : 0 < W₀.card := by rw [hW]; positivity
    unfold Z
    positivity
  have hload : (∑ a ∈ T, charge B W₀ (P a)) ≤ Z := by
    rw [← charge_biUnion B W₀ T P hd]
    exact charge_total B W₀ hN hwl _
  obtain ⟨G, _, hdis, hbins⟩ := charge_bins (t^4) T (fun a => μ (P a))
    (fun a => charge B W₀ (P a)) (by positivity : 0 < 1/(t:ℝ)^5) hZ
    (fun a ha => (μ.mono (show P a ⊆ {x | F x = a} from fun _ hx => hx.2)).trans
      (hsmall a ha)) hmass (fun _ => charge_nonneg ..) hload (bin_size ht)
  let E : Fin (t^4) → Set Point := fun i => ⋃ a ∈ G i, P a
  have hE (i : Fin (t^4)) (x : Point) : x ∈ E i ↔ x ∈ mov ρ u ∧ F x ∈ G i :=
    hp (G i) x
  have hEd : ∀ i j, i ≠ j → Disjoint (E i) (E j) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun x hx hy => disjoint_left.mp (hdis i j hij)
      ((hE i x).mp hx).2 ((hE j x).mp hy).2
  have hEm (i : Fin (t^4)) : 1/(t:ℝ)^5 ≤ μ (E i) := by
    rw [show E i = ⋃ a ∈ G i, P a from rfl,
      μ.biUnion (G i) P (fun a _ b _ => hd a b)]
    exact (hbins i).1
  have hEc (i : Fin (t^4)) : charge B W₀ (E i) ≤ 40 * Z * (1/(t:ℝ)^5) := by
    rw [show E i = ⋃ a ∈ G i, P a from rfl, charge_biUnion B W₀ (G i) P hd]
    exact (hbins i).2
  have hX (i : Fin (t^4)) :
      charge B W₀ (E i) * (t:ℝ)^5 ≤ 80 * B.C * N * W₀.card := by
    refine (mul_le_mul_of_nonneg_right (hEc i) (by positivity : 0 ≤ (t:ℝ)^5)).trans_eq ?_
    unfold Z
    field_simp
    ring
  have hY : charge B W₀ (⋃ j, E j) * (t:ℝ) ≤ 80 * B.C * N * W₀.card := by
    rw [charge_iUnion B W₀ E hEd]
    have hsum := sum_le_sum (s := univ) (fun i _ => hEc i)
    refine (mul_le_mul_of_nonneg_right hsum htR.le).trans_eq ?_
    simp only [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin, Nat.cast_pow]
    unfold Z
    field_simp
    ring
  choose W hsub hcard hgood using fun i => markov_two B W₀ ht0 hN hW (hX i) hY
  refine ⟨s, E, W, hs, ?_, fun i x hx => ((hE i x).mp hx).1, hEd, ?_, ?_,
    fun i => ⟨hsub i, hcard i, hgood i⟩⟩
  · intro i x y h
    rw [hE, hE, hmov h, hc h]
  · rw [μ.iUnion E hEd]
    refine le_trans ?_ (sum_le_sum (s := univ) fun i _ => hEm i)
    simp only [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin, Nat.cast_pow]
    field_simp
    norm_num
  · refine (μ.mono ?_).trans hbound
    rintro x ⟨hx, hy⟩
    change F x ≠ F (ρ u x)
    intro heq
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    obtain ⟨hm, hgi⟩ := (hE i x).mp hi
    have hm' : ρ u x ∈ mov ρ u := fun h => hm ((ρ u).injective h)
    exact hy (Set.mem_iUnion.mpr ⟨i, (hE i _).mpr ⟨hm', heq ▸ hgi⟩⟩)

end Tower

/-- Extract a family of controlled parts and, for each part, at least half the
input words with few cuts both there and in the whole union. -/
theorem tower_select {ρ : Action} (B : Book ρ) :
    ∃ C' t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
      ∀ N : ℕ, N = 2^((t+1)^4 - t^2) →
      ∀ (μ : Mean), Invariant μ ρ →
      ∀ u : Word, wl u ≤ 2^(t^4) → FineGrid μ ρ u t →
      ∀ W₀ : Finset Word, W₀.card = 2^N → (∀ w ∈ W₀, wl w ≤ N) →
        TowerOut μ ρ B u W₀ C' N t := by
  refine ⟨320*B.C, max 40 B.C, ?_⟩
  intro t ht N hN μ hi u hu hg W₀ hW hwl
  obtain ⟨ht', hC⟩ := max_le_iff.mp ht
  obtain ⟨α, s, F, T, hs, hm, hc, hb, hr, hp⟩ := Tower.exists_labels B hi ht' hC hu hg
  rw [← hN] at hs
  exact Tower.to_partition B ht' (by rw [hN]; positivity) W₀ hW hwl hs hm hc hb hr hp

end IET35

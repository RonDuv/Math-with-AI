import IET35.SparseLaw

set_option autoImplicit false
noncomputable section

namespace IET35.Sparse

private theorem hasPick (hc : PickComm) (u v : Word) :
    ∃ g ∈ ({1, FreeGroup.of false, FreeGroup.of true} : Finset Word),
      u ≠ 1 → v ≠ 1 → ¬ Commute (cg g u) v := by
  by_cases hu : u ≠ 1
  · by_cases hv : v ≠ 1
    · obtain ⟨g, hg, h⟩ := hc u v hu hv
      exact ⟨g, hg, fun _ _ => h⟩
    · exact ⟨1, by simp, fun _ h => (hv h).elim⟩
  · exact ⟨1, by simp, fun h => (hu h).elim⟩

private def pick (hc : PickComm) (u v : Word) := (hasPick hc u v).choose

private theorem pick_cases (hc : PickComm) (u v : Word) :
    pick hc u v = 1 ∨ pick hc u v = FreeGroup.of false ∨ pick hc u v = FreeGroup.of true := by
  simpa only [pick, Finset.mem_insert, Finset.mem_singleton] using
    (hasPick hc u v).choose_spec.1

private def step (hc : PickComm) (u v : Word) : Word := comm (cg (pick hc u v) u) v

private theorem step_ne (hc : PickComm) {u v : Word} (hu : u ≠ 1) (hv : v ≠ 1) :
    step hc u v ≠ 1 :=
  comm_ne ((hasPick hc u v).choose_spec.2 hu hv)

private theorem step_length (hc : PickComm) (u v : Word) :
    wl (step hc u v) + 2 ≤ 2 * (wl u + 2) + 2 * (wl v + 2) := by
  let g := pick hc u v
  have hg : wl g ≤ 1 := by
    unfold g
    rcases pick_cases hc u v with h|h|h <;> simp [h]
  have hp : wl (cg g u) ≤ wl u + 2 := by
    have h₁ := wl_mul_le g u
    have h₂ := wl_mul_le (g*u) g⁻¹
    rw [wl_inv] at h₂
    unfold cg
    omega
  have hs := wl_mul_le (v * cg g u)⁻¹ (cg g u * v)
  rw [wl_inv] at hs
  have h₁ := wl_mul_le v (cg g u)
  have h₂ := wl_mul_le (cg g u) v
  change wl ((v * cg g u)⁻¹ * (cg g u * v)) + 2 ≤ _
  omega

private theorem step_hit (ρ : Action) (hc : PickComm) (u v : Word) (x : Point) :
    hit ρ (step hc u v) x ≤
      err ρ (cg 1 u) v x + err ρ (cg (FreeGroup.of false) u) v x +
      err ρ (cg (FreeGroup.of true) u) v x := by
  refine (hit_comm ρ (cg (pick hc u v) u) v x).trans ?_
  have h₀ := err_nn ρ (cg 1 u) v x
  have h₁ := err_nn ρ (cg (FreeGroup.of false) u) v x
  have h₂ := err_nn ρ (cg (FreeGroup.of true) u) v x
  rcases pick_cases hc u v with h|h|h <;> rw [h] <;> linarith

namespace Law

variable (b : Law)

def kick (hc : PickComm) : Law :=
  ⟨b.ι × b.ι, inferInstance, fun i => step hc (b.atom i.1) (b.atom i.2),
    fun i => b.wt i.1 * b.wt i.2, fun i => step_ne hc (b.good i.1) (b.good i.2),
    fun i => mul_nonneg (b.nn i.1) (b.nn i.2)⟩

theorem length_kick (hc : PickComm) (L : ℕ) (hL : ∀ i, wl (b.atom i) + 2 ≤ L)
    (i : (b.kick hc).ι) : wl ((b.kick hc).atom i) + 2 ≤ 4 * L := by
  change b.ι × b.ι at i
  exact (step_length hc (b.atom i.1) (b.atom i.2)).trans (by
    have := hL i.1
    have := hL i.2
    omega)

private theorem avg_kick (hc : PickComm) (f : Word → ℝ) :
    (b.kick hc).avg f = b.avg (fun u => b.avg fun v => f (step hc u v)) := by
  change (∑ i : b.ι × b.ι, b.wt i.1 * b.wt i.2 * f (step hc (b.atom i.1) (b.atom i.2))) = _
  rw [Fintype.sum_prod_type]
  simp only [avg, Finset.mul_sum, mul_assoc]

theorem mass_kick (hc : PickComm) (hm : b.mass = 1) : (b.kick hc).mass = 1 := by
  unfold mass at *
  rw [avg_kick, hm, hm]

private theorem pair_hit (ρ : Action) (q : ℝ) (hq : 0 ≤ q) (p r : Word → Word)
    (hp : ∀ y, b.avg (fun u => hit ρ (p u) y) ≤ q)
    (hr : ∀ y, b.avg (fun v => hit ρ (r v) y) ≤ q) (x : Point) (y : Word → Point) :
    b.avg (fun u => b.avg fun v => hit ρ (p u) x * hit ρ (r v) (y u)) ≤ q^2 := by
  calc
    _ ≤ b.avg (fun u => q * hit ρ (p u) x) := by
      apply b.avg_mono
      intro u
      rw [avg_smul, mul_comm q]
      exact mul_le_mul_of_nonneg_left (hr _) (hit_nonneg ..)
    _ ≤ q^2 := by
      rw [avg_smul, sq]
      exact mul_le_mul_of_nonneg_left (hp _) hq

private theorem avg_err (ρ : Action) (q : ℝ) (hq : 0 ≤ q) (hp : ∀ x, b.pay ρ x ≤ q)
    (g : Word) (x : Point) :
    b.avg (fun u => b.avg fun v => err ρ (cg g u) v x) ≤ 3*q^2 := by
  have hg : ∀ y, b.avg (fun u => hit ρ (cg g u) y) ≤ q := by
    intro y
    simp only [hit_cg]
    exact hp _
  have h₁ := b.pair_hit ρ q hq (cg g) id hg hp x (fun _ => x)
  have h₂ := b.pair_hit ρ q hq (cg g) id hg hp x (fun u => ρ (cg g u) x)
  have h₃ := b.pair_hit ρ q hq id (cg g) hp hg x (fun v => ρ v x)
  rw [avg_swap] at h₃
  simp only [id] at h₁ h₂ h₃
  simp only [err, avg_add]
  linarith

theorem pay_kick (ρ : Action) (hc : PickComm) (q : ℝ) (hq : 0 ≤ q)
    (hp : ∀ x, b.pay ρ x ≤ q) (x : Point) : (b.kick hc).pay ρ x ≤ 9*q^2 := by
  rw [pay, avg_kick]
  refine (b.avg_mono (fun u => b.avg_mono (fun v => step_hit ρ hc u v x))).trans ?_
  simp only [avg_add]
  linarith [b.avg_err ρ q hq hp 1 x, b.avg_err ρ q hq hp (FreeGroup.of false) x,
    b.avg_err ρ q hq hp (FreeGroup.of true) x]

end Law
end IET35.Sparse

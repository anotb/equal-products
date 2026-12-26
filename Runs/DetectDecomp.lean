module

public import OAI.NumberTheory.ABC.Witt.JetBasic

/-!
# Removing projected factors before the ordinary divisions

For a finite family U of projected multipliers, Decomp expresses R as
a linear combination of U with degree and energy bounds on the residual
coefficients. The same decomposition suffices at every label.
-/

@[expose] public section

namespace Consecutive.Detect

open MvPolynomial Finset OAI.NumberTheory.ABC.Witt

variable {β σ K : Type*} [Fintype β] [Field K] {s p : ℕ}

def Decomp (p : ℕ) (w : σ → ℝ) (δ e : ℝ) (U : β → WP σ s K) (R : WP σ s K) : Prop :=
  ∃ q : β → WP σ s K, R = ∑ i, q i * U i ∧
    (∀ i, Deg (scaledWt p w) δ (q i)) ∧ (∀ i, Deg (energy p) e (q i))

namespace Decomp

variable {w : σ → ℝ} {δ e : ℝ} {U : β → WP σ s K} {R S : WP σ s K}

theorem zero : Decomp p w δ e U 0 :=
  ⟨fun _ => 0, by simp, fun _ => .zero, fun _ => .zero⟩

theorem add (h : Decomp p w δ e U R) (h' : Decomp p w δ e U S) :
    Decomp p w δ e U (R + S) := by
  obtain ⟨q,rfl,hq,he⟩ := h
  obtain ⟨v,rfl,hv,hf⟩ := h'
  exact ⟨fun i => q i + v i, by simp only [add_mul, sum_add_distrib],
    fun i => (hq i).add (hv i), fun i => (he i).add (hf i)⟩

theorem sum {ι : Type*} {t : Finset ι} {f : ι → WP σ s K}
    (h : ∀ i ∈ t, Decomp p w δ e U (f i)) : Decomp p w δ e U (∑ i ∈ t, f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [sum_empty]; exact zero
  | @insert i t hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem single (i : β) (hR : Deg (scaledWt p w) δ R) (he : Deg (energy p) e R) :
    Decomp p w δ e U (R * U i) := by
  classical
  refine ⟨fun j => if i = j then R else 0, by simp [ite_mul], ?_, ?_⟩
  · intro j
    dsimp only
    split
    · exact hR
    · exact .zero
  · intro j
    dsimp only
    split
    · exact he
    · exact .zero

theorem C_mul (h : Decomp p w δ e U R) (c : K) : Decomp p w δ e U (C c * R) := by
  obtain ⟨q,rfl,hq,he⟩ := h
  exact ⟨fun i => C c * q i, by simp only [Finset.mul_sum, mul_assoc],
    fun i => (hq i).C_mul _, fun i => (he i).C_mul _⟩

theorem mono {δ' e' : ℝ} (h : Decomp p w δ e U R) (hδ : δ ≤ δ') (he : e ≤ e') :
    Decomp p w δ' e' U R := by
  obtain ⟨q,rfl,hq,hf⟩ := h
  exact ⟨q,rfl,fun i => (hq i).mono hδ, fun i => (hf i).mono he⟩

/-- Multiplying by d and replacing each projected factor by its ordinary
remainder and quotient works at all centers with one choice of A and H.
The energy does not increase. -/
theorem split [Fact p.Prime] {d t : WP σ s K} {r q : β → WP σ s K}
    {Z : Set (σ → W p s K)} {ρ cr cq : ℝ}
    (h : Decomp p w δ e U R)
    (hjet : ∀ z ∈ Z, ∀ i, Jet z ρ (d * U i) (r i + t * q i))
    (hr : ∀ i, Deg (scaledWt p w) cr (r i))
    (hq : ∀ i, Deg (scaledWt p w) cq (q i))
    (her : ∀ i, Deg (energy p) 0 (r i))
    (heq : ∀ i, Deg (energy p) 0 (q i)) :
    ∃ A H : WP σ s K, (∀ z ∈ Z, Jet z ρ (d * R) (A + t * H)) ∧
      Deg (scaledWt p w) (δ + cr) A ∧ Deg (scaledWt p w) (δ + cq) H ∧
      Deg (energy p) e A ∧ Deg (energy p) e H := by
  obtain ⟨a,rfl,ha,he⟩ := h
  refine ⟨∑ i, a i * r i, ∑ i, a i * q i, ?_,
    Deg.sum (fun i _ => (ha i).mul (hr i)), Deg.sum (fun i _ => (ha i).mul (hq i)),
    Deg.sum (fun i _ => ((he i).mul (her i)).mono (add_zero e).le),
    Deg.sum (fun i _ => ((he i).mul (heq i)).mono (add_zero e).le)⟩
  intro z hz
  rw [Finset.mul_sum, Finset.mul_sum, ← sum_add_distrib]
  apply Jet.sum
  intro i _
  rw [mul_left_comm d, mul_left_comm t, ← mul_add]
  exact (hjet z hz i).mul_left _

end Decomp

end Consecutive.Detect

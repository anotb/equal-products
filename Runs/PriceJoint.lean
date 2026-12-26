module

public import Runs.PriceInsert
public import OAI.NumberTheory.ABC.HeightPrice.Close

/-! Arithmetic part of the position test. All helper groups share
a budget. The local matrix and the selected group are allowed to vary
over the individual places of the number field. -/

@[expose] public section
noncomputable section

namespace Consecutive.Price

open OAI.NumberTheory.ABC OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith NumberField
open Real (exp log)

open OAI.NumberTheory.ABC.Cost

variable {K I C X : Type} [Field K] [NumberField K] [Finite I] [Finite X]
  [Fintype C] [DecidableEq I] [DecidableEq C]
variable {s : Finset Plane} {M : Plane} {L : Layout Plane X} {H : ColdPrice K}

def toll (s : Finset Plane) (ζ : ℝ) : ℝ := 1/2 + (Flat.width s + 1) * 300 / ζ

omit [Finite I] [DecidableEq I] [Finite X] [Fintype C] [DecidableEq C] in
theorem div_spike (I : Type) {D : C × X → K} {c : K} {g : ℤ}
    (hdiv : ∀ (w : FinPlace K) x, w.abv (c * D x) ≤ w.abv g) :
    ∀ (w : FinPlace K) x, w.abv (c * spike I D x) ≤ w.abv g := by
  rintro w ⟨_ | (_ | i), z⟩
  · simp [spike, w.abv.nonneg]
  · exact hdiv w z
  · simp [spike, w.abv.nonneg]

omit [Finite X] [Finite I] [DecidableEq I] [Fintype C] [DecidableEq C] in
theorem bound_zero {d : K} {h : ℝ} : Bound (d • (0 : X → K)) h := by
  intro v x
  simp [(Real.exp_pos _).le]

/-- A bounded nonempty set of helpers works at every length, with
one constant independent of the requested position range k. -/
theorem price_stack (hm : HeightPrice.Menu H) (hM : M ∈ s) (hL : L.supp ⊆ s)
    (U : I → C × X → K) (D E : C × X → K) (i₀ : I)
    {lo hi : ℝ} (hlo : lo ≤ H.real (scene I C M L) (stack U {i₀} 0))
    (hhi : ∀ S, S.Nonempty → H.real (scene I C M L) (stack U S 0) ≤ hi)
    {h e a ζ : ℝ} (m : ℤ) (n k : ℕ) (hk : 0 < k) (hh : 16 ≤ ζ * h)
    (hz : 0 < ζ) (hz' : ζ ≤ 1) (he : 0 ≤ e)
    (hcard : 8 * log (Nat.card (Space I C X)) ≤ h)
    (hcount : ∀ r : ℕ, r ≤ k →
      8 * log (Nat.card (Fin r × (Fin r → Space I C X))) ≤ ζ * h)
    (d : 𝓞 K) (hd : d ≠ 0)
    (hU : ∀ i, Bound ((d : K) • U i) h)
    (hD : Bound ((d : K) • (D - E)) h)
    (hn : 1200 * k * (Flat.width s + 1) ≤ n)
    (hmass : 2 * (n * h) ≤ log |(m : ℝ)|)
    (hmatch : ∀ w : FinPlace K, w.abv m < 1 →
      ∃ i A, ∀ z, w.abv ((D - E) z - columns A (U i) z) ≤ w.abv m)
    (b c : K) (hb : b ≠ 0) (hc : c ≠ 0)
    (hu : ∀ i, Bound (b • U i) e) (ht : Bound (c • D) a)
    (ha : a + k * e ≤ 10 * h)
    (g : ℤ) (hgain : a + k * e + ζ * h / 2 ≤ log |(g : ℝ)|)
    (hdiv : ∀ (w : FinPlace K) z, w.abv (c * E z) ≤ w.abv g) :
    ∃ S : Finset I, S.Nonempty ∧ (S.card : ℝ) ≤ 1 + 4 * k * (hi - lo) ∧
      H.real (scene I C M L) (stack U S 0) ∈ Set.Icc lo hi ∧
      H.val (scene I C M L) (stack U S (D - E)) ≤
        ↑(H.real (scene I C M L) (stack U S 0) + 1 / (2 * k)) ∧
      ∀ r : ℕ, r ≤ k → H.val (wave (scene I C M L) M r)
          (markedTensor r (stack U S 0) (spike I D)) ≤
        ↑((r : ℝ) * H.real (scene I C M L) (stack U S 0) + toll s ζ) := by
  have hpos : 0 < h := pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num) hh) hz.le
  have hh' : 16 ≤ h := hh.trans (mul_le_of_le_one_left hpos.le hz')
  obtain ⟨S, hS, hl, hsize, hδ⟩ := extract_stack hm hM hL U (D - E) i₀ hlo hhi
    m n k hk hh' hcard d hd hU hD hn hmass hmatch
  refine ⟨S, hS, hsize, ⟨hl, hhi S hS⟩, hδ, fun r hr => ?_⟩
  have hre := mul_le_mul_of_nonneg_right (show (r : ℝ) ≤ k by exact_mod_cast hr) he
  rw [toll, ← add_assoc]
  exact insert_from_difference hm hM (supp_scene I C hM hL) r b c hb hc hz hz' hh he
    (hcount r hr) (stack_bound S (fun i _ => hu i) bound_zero) (spike_bound I ht)
    (by linarith only [ha, hre]) g (by linarith only [hgain, hre]) (div_spike I hdiv)
    (cost_of_difference U S D E hk hδ r hr)

/-- One price works for all choices of stacks and moduli and for
the simultaneous residue comparison. -/
theorem exists_price (K : Type) [Field K] [NumberField K] :
    ∃ H : ColdPrice K, HeightPrice.Menu H ∧ H.ProductFormulaAt (RingHom.id K) :=
  HeightPrice.exists_price K

end Consecutive.Price

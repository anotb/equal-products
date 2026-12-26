module

public import Runs.DecodeInverse

/-!
# A simultaneous decoder

Use one auxiliary selector for each target and ordinary order. All rows
have the same Witt degree bound. At every helper the resulting decoder
annihilates the differences of the original blocks through the full depth.
-/

@[expose] public section
noncomputable section

namespace Consecutive.Decode

open MvPolynomial OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Split
open Finsupp (weight)

open OAI.NumberTheory.Transcendence.PolyAction

variable {σ K Λ τ ι : Type*} [Field K] [DecidableEq σ] [DecidableEq Λ]
  {p s J : ℕ} [Fact p.Prime] [NeZero s] {v : σ → ℝ} {b d : ℝ}
  {z : ι → σ → W p s K} {target : Λ → ι} {Φ : WP σ s K}

/-- Normalize against a common polynomial coming from the power split. -/
theorem simultaneous_normalize (J : ℕ)
    (hx : Separated (fun l => center (z (target l))) v b)
    (hv : ∀ i, v i ≤ 1) (hn : ∀ l, waeval (z (target l)) Φ ≠ 0) (d : ℝ)
    (c : Λ × Mon σ J) :
    ∃ V : Mixed σ s K, WittDeg p d V ∧ Deg v (selectorCost b J) V ∧
      ∀ l (k : Mon σ J), Jet (z (target l)) d
        (coeff k.val (C Φ * ordShift (center (z (target l))) V))
        (if c = (l,k) then 1 else 0) := by
  rcases c with ⟨l,m⟩
  obtain ⟨A,hA,hInv⟩ := exists_jet_inverse (isUnit_iff_ne_zero.mpr (hn l)) d
  obtain ⟨V,hV,hVal⟩ := hx.select hv l m (f := 1) (by simp)
  refine ⟨C A * ordinary V, ((WittDeg.C hA).mul (.ordinary _)).mono (add_zero d).le,
    (hV.map C).C_mul _, ?_⟩
  intro l' k
  have hv' := hVal l' k
  rw [one_mul] at hv'
  rw [map_mul, ordShift_C, ← mul_assoc, ← map_mul, ← ordinary_translate,
    coeff_C_mul_apply, coeff_ordinary, hv']
  split
  next he =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    rw [map_one, mul_one]
    exact hInv
  · rw [map_zero, mul_zero]

variable [Fintype τ] [DecidableEq τ] {I : τ → Finset (σ →₀ ℕ)}
  {h : τ → MvPolynomial σ K} {D : ℝ} {L : τ → ℝ}

/-- Power-split representatives of the same Witt jet supply all probe identities. -/
theorem simultaneous (first : τ)
    (hx : Separated (fun l => center (z (target l))) v b)
    (hv : ∀ i, v i ≤ 1) (hn : ∀ l, waeval (z (target l)) Φ ≠ 0)
    (hcov : ∀ t, Covers (I t) v (L t + selectorCost b J))
    (hB : ∀ t, ∃ B : Mixed σ s K, WittDeg p D B ∧ Deg v (L t) B ∧
      ∀ i, Rect (z i) d J (ordShift (center (z i)) (ordinary (h t) * B)) (C Φ)) :
    SimCert z (fun i => probe J I h (center (z i))) first target (D+d) d := by
  choose B hW hL hΩ using hB
  choose V hw hv' hN using simultaneous_normalize J hx hv hn d
  let G : Matrix (Λ × Mon σ J) (Row I) (WP σ s K) :=
    Matrix.of fun c r => coeff r.2.val (B r.1 * V c)
  have product (i : ι) (a : τ) (c : Λ × Mon σ J) (k : Mon σ J) :
      Jet (z i) d
        ((G * (probe J I h (center (z i)) a).map (C (σ := σ × Fin s))) c k)
        (coeff k.val (C Φ * ordShift (center (z i)) (V c))) := by
    have supp (t : τ) : (B t * V c).support ⊆ I t :=
      (hcov t).support ((hL t).mul (hv' c))
    have he := mixedPair (B := fun t => B t * V c) supp (center (z i)) h a k
    rw [← mul_assoc, map_mul] at he
    exact (Jet.of_eq he).trans ((hΩ a i).mul_right _ k.val k.le)
  exact ⟨G, fun c r => ((hW r.1).mul (hw c)) r.2.val,
    fun i a c k => (product i first c k).trans (product i a c k).symm,
    fun l c k => (product (target l) first c k).trans (hN c l k)⟩

end Consecutive.Decode

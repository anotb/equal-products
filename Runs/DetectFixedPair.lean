module

public import Runs.DetectFixedCode

/-!
# The simultaneous detector for one fixed length

This is the finite-instance statement. The proof starts from a nonzero
Witt packet, eliminates the second variable, then chooses a single pair
of polynomials nonzero at every target. The output bounds are in terms
of the sizes of the digit strings, including the second-variable digits.
-/

@[expose] public section
noncomputable section

namespace Consecutive.Detect

open MvPolynomial OAI.NumberTheory.ABC.Witt
open Consecutive.WittGrid Consecutive.Elim Five Six
open scoped Polynomial

variable {α σ K : Type} [Field K] [Fintype K] [Fintype α] [DecidableEq σ]
  {p m k l z b C₀ W₀ D e n L J : ℕ} [Fact p.Prime] [CharP K p]
  {x₀ y₀ B b₀ Bx Bθ ny : ℕ} {x θ : σ} {y : Fin ny → σ}
  {Q : Six → MvPolynomial σ ℤ} {r q : Grid L J → MvPolynomial σ ℤ}
  {v : Six → ℝ} {w : σ → ℝ} {ω rs qs dx dy : ℝ}
  {Z : Set (σ → W p (m+1) K)} {T : α → σ → W p (m+1) K}
  {δ : α → ℤ} {κ : Bool → W p (m+1) K}

theorem FixedCode.pair (c : FixedCode Q r q x θ y v w ω rs qs)
    {hz : z ≤ k} {S : Indices m}
    {g : FixedIndex k S → WP Bool (m+1) K} {M : FixedIndex k S → WP Six (m+1) K}
    {R : ShortIndex k z S → WP Bool (m+1) K} {V : MvPolynomial Bool K}
    (h : FixedSystem b C₀ W₀ D e n l dx dy hz κ (scaledT K B n) S g M R V)
    (hx : 3*k+1 ≤ x₀) (hy : 0 < y₀) (hB : 0 < B) (hn : 0 < n)
    (hp : x₀+k+n < p) (hpy : y₀ < p) (hpB : B < p) (hpL : L*Bx < p)
    (hL : n+k+z*D+D < (L+1)*Bx) (hJ : (z+z)*(ny-1) < (J+1)*Bθ)
    (hcard : Fintype.card α < Fintype.card K)
    (hδ : ∀ a, -(k:ℤ) ≤ δ a ∧ δ a ≤ k)
    (hT : ∀ a, readAt Q (T a) = target p m K x₀ y₀ k l b₀ B (δ a))
    (hZ : ∀ a, T a ∈ Z)
    (hnorm : ∀ u ∈ Z, Normalized (inner k) (positive l) κ (readAt Q u))
    (htable : ∀ u ∈ Z, FixedTable Q r q x θ B n z b Bx Bθ u) :
    let j := denExp m W₀ * v unit
    let d := b*dWt v
    let t := leadingCost v n z
    let res := residualCost (w x) (w θ) ω Bx Bθ z e
    ∃ F G, Pair w Z T (fixedFactor K Q B n z b)
      (leftCost j d t (errorCost v k n z) (res+rs) (inputCost v dx dy))
      (rightCost j d t (res+qs) (contactCost v dx dy k l m W₀))
      (leftCost 0 0 0 0 e C₀) (rightCost 0 0 0 e W₀) F G := by
  have hBK : (B : K) ≠ 0 := nonzero_dvd_factorial K (Nat.dvd_factorial hB le_rfl) hpB
  have htarget (a : α) := fixed_nonvanishing (hT a) (hδ a).2 hx hy hB hn hp hpy hpB
    (denExp m W₀) b z
  have hdec (i : ShortIndex k z S) := decomp_binom (B':=Bθ)
    (h.multipliers i) c.hx c.hy c.diff c.digits_ne c.w_nonneg c.ω_nonneg c.digits_small
    hBK hpL hL hJ
  have hd := (lift_deg (K:=K) (c.coord (five common))).pow b
  have hu := (lift_deg (K:=K) (c.coord unit)).pow (denExp m W₀)
  have ht := leading_degree z c.coord c.v_nonneg
    (scaledT_natDegree (n:=n) hBK (by omega : n < p)).le
  have he := xySub_deg (K:=K) c.coord
    (h.error (fun i => v (five (Five.coord i))) (fun i => c.v_nonneg _))
  exact projected_pair (embed hz) T hZ (fun a => (htarget a).1) (fun a => (htarget a).2)
    hcard (fixed_reach h hT hx hδ) (fixed_identity h Q)
    (fun u hU i => fixed_contact (h.contact i) (hnorm u hU))
    (r:=fun i => liftPoly K (r i)) (q:=fun i => liftPoly K (q i)) htable
    hdec hu hd ht he
    (fun i => input_bounds (h.inputs i) c.coord c.v_nonneg)
    (fun i => contact_bounds (h.contact i) c.coord c.v_nonneg)
    (fun i => lift_deg (c.rem i)) (fun i => lift_deg (c.quot i))

end Consecutive.Detect

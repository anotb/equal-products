module

public import Runs.DetectEquations

/-!
# The fixed-length detector on the integer and auxiliary labels

The choice of constants depends only on l. The lengths, radix, number of
digits, positions, and scaling integer may all be fixed before the
certificate prime. The conclusion is a pair of nonzero representatives
with simultaneous contact, divisibility, and explicit degree bounds.
-/

@[expose] public section
noncomputable section

namespace Consecutive.Detect

open MvPolynomial OAI.NumberTheory.ABC.Witt
open Consecutive.WittGrid Consecutive.Realize Five Six

/-- Parameters supplied by the Witt packet construction. -/
structure FixedParameters (l m A b C₀ W₀ a : ℕ) : Prop where
  depth : 0 < m
  size : 100 ≤ A
  exponent : 10*b = 9*A
  count : 0 < C₀
  cap : 0 < a
  system : ∀ {k : ℕ}, 51 ≤ k → ∀ hz : a ≤ k,
    ∀ {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] [PerfectRing K p],
      20*k < p → l < p → k*a < p →
      ∀ {n : ℕ}, (a+1)*(k*a)+k ≤ n →
      ∀ (t : Polynomial K), t.natDegree ≤ n →
      ∀ (κ : Bool → W p (m+1) K),
      ∃ S : Indices m, ∃ g L R V,
        FixedSystem b C₀ W₀ (k*a) a n l (0.03*k*A) (1.20*A) hz κ t S g L R V

theorem fixed_parameters {l : ℕ} (hl : 0 < l) :
    ∃ m A b C₀ W₀ a, FixedParameters l m A b C₀ W₀ a := by
  obtain ⟨m,A,b,C₀,W₀,a,hm,hA,hb,hC,ha,h⟩ := fixed_detector hl
  exact ⟨m,A,b,C₀,W₀,a,hm,hA,hb,hC,ha,h⟩

variable {α K : Type} [Field K] [Fintype K] [Fintype α]
  {p m k l n a b A C₀ W₀ B Bx Bθ L J : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]
  {len : Entry L J → ℕ} {x y b₀ : ℕ} {wx ω rs qs : ℝ}
  {δ : α → ℤ} {Z : Set (Slot len → W p (m+1) K)}
  {T : α → Slot len → W p (m+1) K}

/-- Explicit finite-instance conclusion. The auxiliary centers are only
required to satisfy the denominator-cleared equations in the Witt ring
and to have nonzero unit coordinate modulo p. -/
theorem FixedParameters.pair (h : FixedParameters l m A b C₀ W₀ a)
    (hk : 51 ≤ k) (ha : a ≤ k) (hn : (a+1)*(k*a)+k ≤ n)
    (hx : 3*k+1 ≤ x) (hy : 0 < y) (hB : 0 < B)
    (hpk : 20*k < p) (hpl : l < p) (hpa : k*a < p)
    (hp : x+k+n < p) (hpy : y < p) (hpB : B < p) (hpL : L*Bx < p)
    (hL : n+k+a*(k*a)+k*a < (L+1)*Bx)
    (hJ : (a+a)*(len .Y-1) < (J+1)*Bθ)
    (hwx : 0 ≤ wx) (ho : 0 ≤ ω)
    (hr : ∀ i, len (.rem i) * ω ≤ rs) (hq : ∀ i, len (.quo i) * ω ≤ qs)
    (hcard : Fintype.card α < Fintype.card K)
    (hδ : ∀ i, -(k:ℤ) ≤ δ i ∧ δ i ≤ k)
    (hT : ∀ i, decode (T i) = target p m K x y k l b₀ B (δ i))
    (hZ : ∀ i, T i ∈ Z)
    (hu : ∀ u ∈ Z, W.base (u .unit) ≠ 0)
    (he : ∀ u ∈ Z, Encoded k l b n a B Bx Bθ u) :
    let v := rawWeight len wx ω
    let j := denExp m W₀ * ω
    let d := b*dWt v
    let t := leadingCost v n a
    let res := residualCost wx ω ω Bx Bθ a a
    let f := inputCost v (0.03*k*A) (1.20*A)
    let c := contactCost v (0.03*k*A) (1.20*A) k l m W₀
    let m₀ := fixedFactor K (Q len) B n a b
    Deg (slotWeight len wx ω) (d+t) m₀ ∧
    ∃ F G, Pair (slotWeight len wx ω) Z T m₀
      (leftCost j d t (errorCost v k n a) (res+rs) f)
      (rightCost j d t (res+qs) c)
      (leftCost 0 0 0 0 a C₀) (rightCost 0 0 0 a W₀) F G := by
  have hBK : (B:K) ≠ 0 := nonzero_dvd_factorial K (Nat.dvd_factorial hB le_rfl) hpB
  have htn := (scaledT_natDegree (n:=n) hBK (by omega : n < p)).le
  obtain ⟨κ,hκ,hκ'⟩ := exists_scale p m k B K hBK
  obtain ⟨S,g,M,R,V,hs⟩ := h.system hk ha hpk hpl hpa hn _ htn κ
  have hc := code_of_slots hwx ho hr hq
  constructor
  · exact ((lift_deg (K:=K) (hc.coord (five common))).pow b).mul
      (leading_degree a hc.coord hc.v_nonneg htn)
  · apply hc.pair hs hx hy hB (by omega) hp hpy hpB hpL hL hJ hcard hδ
      (b₀ := b₀) _ hZ
    · intro u hz
      obtain ⟨_,_,hu'⟩ := he u hz
      exact hu'.normalized_readAt (hu u hz) hBK hκ hκ'
    · exact fun u hz => encoded_table (he u hz) (by omega) (by omega) hpL
    · intro i
      rw [readAt_Q, hT]

end Consecutive.Detect

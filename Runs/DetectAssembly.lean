module

public import Runs.DetectReps
public import Runs.DetectDecomp

/-!
# Joint degree estimates for the detector

The variables are the final Witt coordinates. The factor d is the
projected common divisor to its prescribed power, and t is the projected
leading product. The table may depend on the center, but the polynomials
encoding its entries are fixed. All degree parameters here include the
factor P.
-/

@[expose] public section

namespace Consecutive.Detect

open MvPolynomial OAI.NumberTheory.ABC.Witt

variable {σ K : Type*} [Field K] {p s : ℕ}

/-- Weighted degree and energy on a Witt polynomial. -/
structure WPBound (p : ℕ) (w : σ → ℝ) (c e : ℝ) (f : WP σ s K) : Prop where
  deg : Deg (scaledWt p w) c f
  en : Deg (energy p) e f

namespace WPBound

variable {w : σ → ℝ} {c d e h : ℝ} {f g : WP σ s K}

theorem mono (hf : WPBound p w c e f) (hc : c ≤ d) (he : e ≤ h) :
    WPBound p w d h f := ⟨hf.deg.mono hc, hf.en.mono he⟩

theorem mul (hf : WPBound p w c e f) (hg : WPBound p w d h g) :
    WPBound p w (c+d) (e+h) (f*g) := ⟨hf.deg.mul hg.deg, hf.en.mul hg.en⟩

theorem pow (hf : WPBound p w c e f) (n : ℕ) : WPBound p w (n*c) (n*e) (f^n) :=
  ⟨hf.deg.pow _, hf.en.pow _⟩

end WPBound

/-- Degree consumed by the smaller representative. -/
def leftCost (j D T v a x : ℝ) : ℝ := j + max (T+x) (max (D+v) (a+x))

/-- Degree consumed by the multiple of d t. -/
def rightCost (j D T b y : ℝ) : ℝ := D+T + max y (max (b+y) j)

variable {α ι κ β : Type*} [Fintype α] [Fintype ι] [Fintype κ] [Fintype β]
  [Fintype K] [Fact p.Prime]

/-- Assemble the two representatives directly from a decomposed family
of multipliers and a congruent table. This works in both normalizations. -/
theorem from_decomposition
    {J d t V : WP σ s K} {f L : ι → WP σ s K} {R : κ → WP σ s K}
    {U r q : β → WP σ s K} (idx : κ → ι)
    {Z : Set (σ → W p s K)} (T : α → σ → W p s K)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hT : ∀ a, T a ∈ Z)
    (hJ : ∀ a, waeval (T a) J ≠ 0) (hm : ∀ a, waeval (T a) (d*t) ≠ 0)
    (hcard : Fintype.card α < Fintype.card K)
    (hreach : ∀ a b i, waeval (T a) (f (idx i)) ≠ 0 → ∃ j, waeval (T b) (f j) ≠ 0)
    (heq : t + V = ∑ i, R i * f (idx i))
    (hjet : ∀ z ∈ Z, ∀ i, Jet z ρ (J * f i) (d * L i))
    (htable : ∀ z ∈ Z, ∀ i, Jet z ρ (d * U i) (r i + t * q i))
    {w : σ → ℝ} {cJ cd ct cV cf cL cr cq δ ef eL e : ℝ}
    (hdecomp : ∀ i, Decomp p w δ e U (R i))
    (bJ : WPBound p w cJ 0 J) (bd : WPBound p w cd 0 d)
    (bt : WPBound p w ct 0 t) (bV : WPBound p w cV 0 V)
    (bf : ∀ i, WPBound p w cf ef (f i)) (bL : ∀ i, WPBound p w cL eL (L i))
    (br : ∀ i, WPBound p w cr 0 (r i)) (bq : ∀ i, WPBound p w cq 0 (q i)) :
    ∃ F G : WP σ s K, (∀ z ∈ Z, Jet z ρ F G) ∧ d*t ∣ G ∧
      (∀ a, waeval (T a) F = waeval (T a) G ∧ waeval (T a) G ≠ 0) ∧
      WPBound p w (leftCost cJ cd ct cV (δ+cr) cf) (leftCost 0 0 0 0 e ef) F ∧
      WPBound p w (rightCost cJ cd ct (δ+cq) cL) (rightCost 0 0 0 e eL) G := by
  choose A H hAH using fun i =>
    (hdecomp i).split htable (fun j => (br j).deg) (fun j => (bq j).deg)
      (fun j => (br j).en) (fun j => (bq j).en)
  obtain ⟨F,G,hZ,hdiv,hh,hform⟩ :=
    representatives idx T hρ hT hJ hm hcard hreach heq hjet (A := A) (H := H)
      (fun z hz i => (hAH i).1 z hz)
  have hc := hform.bounds bJ.deg bd.deg bt.deg bV.deg
    (fun i => (bf i).deg) (fun i => (bL i).deg)
    (fun i => (hAH i).2.1) (fun i => (hAH i).2.2.1)
  have he := hform.bounds bJ.en bd.en bt.en bV.en
    (fun i => (bf i).en) (fun i => (bL i).en)
    (fun i => (hAH i).2.2.2.1) (fun i => (hAH i).2.2.2.2)
  exact ⟨F,G,hZ,hdiv,hh,⟨hc.1,he.1⟩,⟨hc.2,he.2⟩⟩

end Consecutive.Detect

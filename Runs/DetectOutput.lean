module

public import Runs.DetectPull

/-!
# A detector pair from a finite projected division table

Costs and energy bounds are now divided by P. The same scalar table works
for all Witt jets of radius P/2, including the auxiliary centers.
-/

@[expose] public section
noncomputable section

namespace Consecutive.Detect

open MvPolynomial OAI.NumberTheory.ABC.Witt

variable {α ι κ β σ K : Type*} [Field K] {p m : ℕ}

/-- Output of the simultaneous detector on all centers Z and targets T. -/
structure Pair [Fact p.Prime] (w : σ → ℝ) (Z : Set (σ → W p (m+1) K))
    (T : α → σ → W p (m+1) K) (m₀ : MvPolynomial σ K) (ca cb ea eb : ℝ)
    (F G : WP σ (m+1) K) : Prop where
  jet : ∀ z ∈ Z, Jet z ((p:ℝ)^m/2) F G
  dvd : project p m m₀ ∣ G
  hit : ∀ a, waeval (T a) F = waeval (T a) G ∧ waeval (T a) G ≠ 0
  left : WPBound p w (ca*(p:ℝ)^m) (ea*(p:ℝ)^m) F
  right : WPBound p w (cb*(p:ℝ)^m) (eb*(p:ℝ)^m) G

theorem Pair.mono [Fact p.Prime] {w : σ → ℝ} {Z : Set (σ → W p (m+1) K)}
    {T : α → σ → W p (m+1) K} {m₀ : MvPolynomial σ K}
    {ca cb ea eb ca' cb' ea' eb' : ℝ} {F G : WP σ (m+1) K}
    (h : Pair w Z T m₀ ca cb ea eb F G) (ha : ca ≤ ca') (hb : cb ≤ cb')
    (ha' : ea ≤ ea') (hb' : eb ≤ eb') :
    Pair w Z T m₀ ca' cb' ea' eb' F G := by
  have hn := pow_nonneg (Nat.cast_nonneg (α:=ℝ) p) m
  exact ⟨h.jet,h.dvd,h.hit,h.left.mono (mul_le_mul_of_nonneg_right ha hn)
    (mul_le_mul_of_nonneg_right ha' hn), h.right.mono (mul_le_mul_of_nonneg_right hb hn)
    (mul_le_mul_of_nonneg_right hb' hn)⟩

theorem leftCost_mul (j d t v a x P : ℝ) (h : 0 ≤ P) :
    leftCost j d t v a x * P =
      leftCost (j*P) (d*P) (t*P) (v*P) (a*P) (x*P) := by
  simp only [leftCost, add_mul, max_mul_of_nonneg _ _ h]

theorem rightCost_mul (j d t b y P : ℝ) (h : 0 ≤ P) :
    rightCost j d t b y * P =
      rightCost (j*P) (d*P) (t*P) (b*P) (y*P) := by
  simp only [rightCost, add_mul, max_mul_of_nonneg _ _ h]

variable [Fintype α] [Fintype ι] [Fintype κ] [Fintype β] [Fintype K]
  [Fact p.Prime] [CharP K p]

/-- Obtain a pair at the projected bases. The data are a shifted-derivative
identity, a uniform table decomposition, contact on the centers, and ordinary
scalar identities evaluated at the projected bases. -/
theorem projected_pair
    {J d t V : MvPolynomial σ K} {f L : ι → WP σ (m+1) K} {R : κ → WP σ (m+1) K}
    {U r q : β → MvPolynomial σ K} (idx : κ → ι)
    {Z : Set (σ → W p (m+1) K)} (T : α → σ → W p (m+1) K)
    (hT : ∀ a, T a ∈ Z)
    (hJ : ∀ a, eval (point (T a)) J ≠ 0) (hm : ∀ a, eval (point (T a)) (d*t) ≠ 0)
    (hcard : Fintype.card α < Fintype.card K)
    (hreach : ∀ a b i, waeval (T a) (f (idx i)) ≠ 0 → ∃ j, waeval (T b) (f j) ≠ 0)
    (heq : project p m (t+V) = ∑ i, R i * f (idx i))
    (hjet : ∀ z ∈ Z, ∀ i, Jet z ((p:ℝ)^m/2) (project p m J * f i) (project p m d * L i))
    (htable : ∀ z ∈ Z, ∀ i, eval (point z) d * eval (point z) (U i) =
      eval (point z) (r i) + eval (point z) t * eval (point z) (q i))
    {w : σ → ℝ} {cJ cd ct cV cf cL cr cq δ ef eL e : ℝ}
    (hdecomp : ∀ i, Decomp p w (δ*(p:ℝ)^m) (e*(p:ℝ)^m) (fun j => project p m (U j)) (R i))
    (bJ : Deg w cJ J) (bd : Deg w cd d) (bt : Deg w ct t) (bV : Deg w cV V)
    (bf : ∀ i, WPBound p w (cf*(p:ℝ)^m) (ef*(p:ℝ)^m) (f i))
    (bL : ∀ i, WPBound p w (cL*(p:ℝ)^m) (eL*(p:ℝ)^m) (L i))
    (br : ∀ i, Deg w cr (r i)) (bq : ∀ i, Deg w cq (q i)) :
    ∃ F G, Pair w Z T (d*t)
      (leftCost cJ cd ct cV (δ+cr) cf) (rightCost cJ cd ct (δ+cq) cL)
      (leftCost 0 0 0 0 e ef) (rightCost 0 0 0 e eL) F G := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hP : 0 < (p:ℝ)^m := by positivity
  have hρ := half_lt_self hP
  rw [map_add] at heq
  obtain ⟨F,G,hz,hdiv,hh,ba,bb⟩ := from_decomposition idx T (half_pos hP).le hT
    (fun a => by rw [project_eval]; exact hJ a)
    (fun a => by rw [← map_mul, project_eval]; exact hm a)
    hcard hreach heq hjet (r := fun j => project p m (r j)) (q := fun j => project p m (q j))
    (fun z hz i => jet_table z hρ (htable z hz i)) hdecomp
    (project_degree bJ) (project_degree bd) (project_degree bt) (project_degree bV)
    bf bL (fun j => project_degree (br j)) (fun j => project_degree (bq j))
  refine ⟨F,G,hz,?_,hh,?_,?_⟩
  · rw [map_mul]; exact hdiv
  · rw [leftCost_mul _ _ _ _ _ _ _ hP.le, leftCost_mul _ _ _ _ _ _ _ hP.le,
      zero_mul, add_mul]
    exact ba
  · rw [rightCost_mul _ _ _ _ _ _ hP.le, rightCost_mul _ _ _ _ _ _ hP.le,
      zero_mul, add_mul]
    exact bb

end Consecutive.Detect

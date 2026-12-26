module

public import Runs.GammaHermite
public import Runs.GammaMasks
public import Runs.FlatTwo

@[expose] public section

/-! A central shuttle from an integral two-point certificate.
All dimensions and losses are explicit. The polynomial box is independent
of the coefficients of the particular certificate inside the given bounds. -/

noncomputable section

namespace Consecutive.Gamma

open Polynomial NumberField Real Filter OAI.LinearAlgebra OAI.NumberTheory.ABC.Decoder
  OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport
  OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
open OAI.NumberTheory.ABC.Transport (Match Box)
open Consecutive.Flat (TwoPoint mass)

variable {s t N m ν B r A : ℕ} [NeZero s] [NeZero t]
    {L cost loss : ℝ} {R K : Type} [CommRing R] [Field K] [Algebra (𝓞 K) R]
    {P : Family s t} {f : ℤ →+* R} {η b : R} {Q : ℤ[X]}

/-- The actual length of the expanded lists, with a common factor for both sweeps. -/
def length (s : ℕ) (L : ℝ) (N B r m ν : ℕ) :=
  Fintype.card ((Box s L × CoeffBox N B r) × Fin m × Fin ν)

omit [NeZero s] in
theorem length_eq (s : ℕ) (L : ℝ) (N B r m ν : ℕ) :
    length s L N B r m ν =
      Fintype.card (Box s L) * (∏ i : Fin (N+1), width N B r i) * (m*ν) := by
  simp only [length, Fintype.card_prod, Fintype.card_fin, coeffBox_card]

/-- The three numerical tests on the box widths. -/
structure Widths (s : ℕ) (L : ℝ) (N B r m A : ℕ) : Prop where
  scale : 0 ≤ L
  loss_pos : 0 < A
  ratio_pos : 0 < r
  ratio : ratioBound A N m ≤ r
  mask : (A : ℝ) * (s : ℝ)^2 * 2 * (s+2) * maskBound s N B r m ≤ exp L

variable [NeZero m] [NeZero ν]

/-- All matching estimates for the two-sweep diagram, with no matching
hypotheses remaining. The ten boundary terms consist of two initial
matches and four pairs of node matches. -/
theorem shuttle_of_boxes (lines : Lines K P f η N m ν cost loss)
    (w : Widths s L N B r m A) (h0 : X ^ s ∣ Q)
    (hx : (X - C η) ^ s ∣ Q.map f - C b) (hd : Q.natDegree ≤ N) (hB : mass Q ≤ B) :
    Shuttle K P (fun x : Box s L => Unitriangular.map f x.val)
      (fun x : Box s L => central s ((-(s.factorial : R)) ^ (s-1) * b) * Unitriangular.map f x.val)
      (2 * cost) (10 / A + 2 * loss) (length s L N B r m ν) := by
  have hinit (a : CoeffBox N B r) :
      Match (fun x : Box s L => x.val * mask s (poly a) 0) Box.val (1 / (A : ℝ)) :=
    match_mask w.loss_pos w.scale (fun u => (entry_init_bound a w.ratio_pos u).trans
      (Nat.mul_le_mul_left _ (le_max_left _ _))) w.mask
  have hblock (j : Fin m) :
      Match (fun x : Box s L => x.val * block s (j.val : ℤ)) Box.val (1 / (A : ℝ)) :=
    match_mask w.loss_pos w.scale (fun u => (entry_block_bound j.isLt.le (NeZero.pos m) u).trans
      (Nat.mul_le_mul_left _ (le_max_right _ _))) w.mask
  have hoffset (U : ℤ[X]) (hU : U = Q ∨ U = 0) (j : Fin m) :
      Match (fun a : CoeffBox N B r => offset U (j.val : ℤ) (poly a)) poly (1 / (A : ℝ)) := by
    apply match_offset w.loss_pos w.ratio_pos w.ratio j.isLt.le
    · rcases hU with rfl|rfl; exact hd; simp
    · rcases hU with rfl|rfl; exact hB; simp
  have sh := shuttle_of_matches lines h0 hx hd poly_degree hinit hblock hoffset
  exact sh.mono le_rfl (le_of_eq (by ring))

/-- The scaled difference of the algebraic and rational labels. -/
def target (f : ℤ →+* R) (s D : ℕ) (F U : ℤ[X]) (α : R) (y : ℤ) : R :=
  (D : R) * (s.factorial : R) ^ (s-1) *
    ((F.derivative.map f).eval α ^ (2*s) * (U.map f).eval α - f y)

variable {F U : ℤ[X]} {u y : ℤ} {α : R} {D : ℕ}

theorem shuttle_of_flat (lines : Lines K P f (α - f u) N m ν cost loss)
    (w : Widths s L N B r m A) (cert : TwoPoint F U Q u y s D)
    (hα : (F.map f).eval α = 0) (hd : Q.natDegree ≤ N) (hB : mass Q ≤ B) :
    Shuttle K P (fun x : Box s L => Unitriangular.map f x.val)
      (fun x : Box s L => central s (target f s D F U α y) * Unitriangular.map f x.val)
      (2 * cost) (10 / A + 2 * loss) (length s L N B r m ν) := by
  have heq (b : R) : (-(s.factorial : R)) ^ (s-1) * ((-1 : R) ^ (s-1) * D * b) =
      (D : R) * (s.factorial : R) ^ (s-1) * b := by
    calc
      _ = ((-(s.factorial : R)) ^ (s-1) * (-1 : R) ^ (s-1)) * D * b := by ring
      _ = _ := by rw [← mul_pow, neg_mul_neg, mul_one]; ring
  simpa only [heq, target] using
    shuttle_of_boxes lines w cert.zero (cert.endpoint f hα) hd hB

/-- Once q is large enough for the fixed flag and aperture, the conclusion
is uniform in every remaining input, including the degree and the number field. -/
theorem eventually_shuttle (S : Shape s t) {a σ : ℝ} (hs : 2 ≤ s)
    (ha : 0 < a) (ha' : a ≤ 1/4) (hσ : 0 < σ) (hσ' : σ ≤ a / (2 * (s : ℝ)^3)) :
    ∀ᶠ q : ℕ in atTop, ∀ P : Families s t, P.Strong S a q →
      ∀ (K : Type) [Field K] [NumberField K] {R : Type} [CommRing R] [Algebra (𝓞 K) R]
        (f : ℤ →+* R) {F U Q : ℤ[X]} {u y : ℤ} {D : ℕ} {α : R} {H : ℝ},
        TwoPoint F U Q u y s D → (F.map f).eval α = 0 → 0 ≤ H →
        (∃ x z : 𝓞 K, z ≠ 0 ∧
          algebraMap (𝓞 K) R z * (α - f u) = algebraMap (𝓞 K) R x ∧
          ∀ v : InfinitePlace K, v x ≤ exp H ∧ v z ≤ exp H) →
        ∀ {N B r A : ℕ} {L : ℝ}, Q.natDegree ≤ N → mass Q ≤ B →
        let m := Hermite.nodes σ (N+s)
        let ν := Hermite.copies σ q
        Widths s L N B r m A →
        Shuttle K P (fun x : Box s L => Unitriangular.map f x.val)
          (fun x : Box s L => central s (target f s D F U α y) * Unitriangular.map f x.val)
          (2 * (10 * m * ν * (Real.log (2 + m) + H)))
          (10 / A + 2 * (10 * (s : ℝ)^3 * σ / a)) (length s L N B r m ν) := by
  filter_upwards [eventually_lines S hs ha ha' hσ hσ'] with q hq
  intro P hP K _ _ R _ _ f F U Q u y D α H cert hα hH hη N B r A L hd hB m ν w
  have hm : 0 < m := by unfold m Hermite.nodes; positivity
  let : NeZero m := ⟨hm.ne'⟩
  let : NeZero ν := ⟨hq.1.ne'⟩
  exact shuttle_of_flat (hq.2 P hP K f N _ H hH hη) w cert hα hd hB

end Consecutive.Gamma

module

public import Runs.GammaFixedSweep
public import Runs.GammaShuttle

@[expose] public section

/-! The finite integral central transport, with a specified reduction to the identity.
The input and output use the same expanded mask index, including on all
boundary labels. The single index is independent of the algebraic shift. -/

noncomputable section

namespace Consecutive.Gamma

open Polynomial NumberField Real OAI.LinearAlgebra OAI.NumberTheory.ABC.Decoder
  OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport
  OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket Correction
open OAI.NumberTheory.ABC.Transport (Match Box EvenFibers)
open Consecutive.Flat (TwoPoint mass)

variable {s t N m ν B r A q b M ℓ D : ℕ} [NeZero s] [NeZero t]
    {L cost loss a σ H : ℝ} {R K : Type} [CommRing R] [Field K] [Algebra (𝓞 K) R]
    {P : Family s t} {S : Shape s t} {f : ℤ →+* R} {η c : R} {Q : ℤ[X]}

/-- A mask and an integral polynomial, with m nodes and ν Taylor orders per node. -/
abbrev Index (s : ℕ) (L : ℝ) (N B r m ν : ℕ) :=
  (Box s L × CoeffBox N B r) × Fin m × Fin ν

/-- The common projection from the expanded lists onto the mask alphabet. -/
def projection (u : Index s L N B r m ν) : Box s L := u.1.1

omit [NeZero s] in
theorem projection_even :
    EvenFibers (projection : Index s L N B r m ν → Box s L) :=
  EvenFibers.fst.comp EvenFibers.fst

def expanded (s : ℕ) (L : ℝ) (N B r m ν : ℕ) (f : ℤ →+* R) :
    Index s L N B r m ν → G s R :=
  input m ν f Box.val (CoeffBox N B r)

theorem fixed_of_boxes {φ : 𝓞 K →+* ZMod M} (lines : FixedLines φ P f η N m ν cost loss)
    (w : Widths s L N B r m A) (hm : 0 < m) (h0 : X ^ s ∣ Q)
    (hx : (X - C η) ^ s ∣ Q.map f - C c) (hd : Q.natDegree ≤ N) (hB : mass Q ≤ B) :
    FixedRide φ P (expanded s L N B r m ν f)
      (central s ((-(s.factorial : R)) ^ (s-1) * c) * expanded s L N B r m ν f ·)
      (2 * cost) (10 / A + 2 * loss) := by
  have hinit (u : CoeffBox N B r) :
      Match (fun x : Box s L => x.val * mask s (poly u) 0) Box.val (1 / (A : ℝ)) :=
    match_mask w.loss_pos w.scale (fun v => (entry_init_bound u w.ratio_pos v).trans
      (Nat.mul_le_mul_left _ (le_max_left _ _))) w.mask
  have hblock (j : Fin m) :
      Match (fun x : Box s L => x.val * block s (j.val : ℤ)) Box.val (1 / (A : ℝ)) :=
    match_mask w.loss_pos w.scale (fun v => (entry_block_bound j.isLt.le hm v).trans
      (Nat.mul_le_mul_left _ (le_max_right _ _))) w.mask
  have hoffset (U : ℤ[X]) (hU : U = Q ∨ U = 0) (j : Fin m) :
      Match (fun u : CoeffBox N B r => offset U (j.val : ℤ) (poly u)) poly (1 / (A : ℝ)) := by
    apply match_offset w.loss_pos w.ratio_pos w.ratio j.isLt.le
    · rcases hU with rfl|rfl; exact hd; simp
    · rcases hU with rfl|rfl; exact hB; simp
  have trip := fixed_diagram lines h0 hx hd poly_degree hinit
    (fun U hU j => node_match (j := j.val) (hblock j) (hoffset U hU j))
  exact trip.mono le_rfl (le_of_eq (by ring))

theorem nilpotent_of_dvd {z : ZMod (ℓ^b)} (hz : (ℓ : ZMod (ℓ^b)) ∣ z) : z ^ b = 0 := by
  obtain ⟨u, rfl⟩ := hz
  rw [mul_pow, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]

variable [Fact ℓ.Prime] {F U : ℤ[X]} {u y : ℤ} {α : R} {x : 𝓞 K}

/-- Central transport from the two-point certificate with finite numerical
hypotheses and an integral shift. Both matrices have identity reduction. -/
theorem integral_transport (fit : Fits s a σ q (N+s) m ν) (hm : 0 < m) (hν : 0 < ν)
    (str : Families.Strong S P a q) (w : Widths s L N B r m A)
    (φ : 𝓞 K →+* ZMod (ℓ^b)) (hb : 0 < b) (hℓ : m ≤ ℓ)
    (hx : algebraMap (𝓞 K) R x = α - f u) (hφ : (ℓ : ZMod (ℓ^b)) ∣ φ x)
    (hH : 0 ≤ H) (hv : ∀ v : InfinitePlace K, v x ≤ exp H)
    (cert : TwoPoint F U Q u y s D) (hα : (F.map f).eval α = 0)
    (hd : Q.natDegree ≤ N) (hB : mass Q ≤ B) :
    FixedRide φ P (expanded s L N B r m ν f)
      (central s (target f s D F U α y) * expanded s L N B r m ν f ·)
      (2 * layerCost m ν (ℓ^b) H) (10 / A + 2 * layerLoss s ν b a σ) := by
  let : Fact (1 < ℓ^b) := ⟨Nat.one_lt_pow hb.ne' (Fact.out : ℓ.Prime).one_lt⟩
  have lines := fixed_lines fit hν str f (nilpotent_of_dvd hφ) (basis_unit hℓ hb) hH hv
  rw [hx] at lines
  have heq (c : R) : (-(s.factorial : R)) ^ (s-1) * ((-1 : R) ^ (s-1) * D * c) =
      (D : R) * (s.factorial : R) ^ (s-1) * c := by
    calc
      _ = ((-(s.factorial : R)) ^ (s-1) * (-1 : R) ^ (s-1)) * D * c := by ring
      _ = _ := by rw [← mul_pow, neg_mul_neg, mul_one]; ring
  simpa only [heq, target] using
    fixed_of_boxes lines w hm cert.zero (cert.endpoint f hα) hd hB

/-- Standard Hermite dimensions for the integral transport. No limit in q is used. -/
theorem integral_standard (hs : 2 ≤ s) (ha : 0 < a) (ha' : a ≤ 1/4)
    (hσ : 0 < σ) (hσ' : σ ≤ a / (2 * (s : ℝ)^3)) (hq : (s : ℝ)^3 ≤ σ * q)
    (str : Families.Strong S P a q)
    (φ : 𝓞 K →+* ZMod (ℓ^b)) (hb : 0 < b)
    (hx : algebraMap (𝓞 K) R x = α - f u) (hφ : (ℓ : ZMod (ℓ^b)) ∣ φ x)
    (hH : 0 ≤ H) (hv : ∀ v : InfinitePlace K, v x ≤ exp H)
    (cert : TwoPoint F U Q u y s D) (hα : (F.map f).eval α = 0)
    (hd : Q.natDegree ≤ N) (hB : mass Q ≤ B) :
    let m := Hermite.nodes σ (N+s)
    let ν := Hermite.copies σ q
    m ≤ ℓ → Widths s L N B r m A →
    FixedRide φ P (expanded s L N B r m ν f)
      (central s (target f s D F U α y) * expanded s L N B r m ν f ·)
      (2 * layerCost m ν (ℓ^b) H) (10 / A + 2 * layerLoss s ν b a σ) := by
  intro m ν hℓ w
  have hm : 0 < m := by unfold m Hermite.nodes; positivity
  obtain ⟨fit, hν⟩ := fits_standard hs ha ha' hσ hσ' hq (N+s)
  exact integral_transport fit hm hν str w φ hb hℓ hx hφ hH hv cert hα hd hB

/-- Forgetting the specified reduction gives the usual OAI shuttle at the
same cost and repetition count. -/
theorem shuttle_of_fixed [NeZero m] [NeZero ν] {φ : 𝓞 K →+* ZMod M}
    (h : FixedRide φ P (expanded s L N B r m ν f)
      (central s c * expanded s L N B r m ν f ·) cost loss) :
    Shuttle K P (fun x : Box s L => Unitriangular.map f x.val)
      (fun x : Box s L => central s c * Unitriangular.map f x.val)
      cost loss (length s L N B r m ν) :=
  Shuttle.of_ride (projection_even (N := N) (B := B) (r := r) (m := m) (ν := ν))
    projection_even h.ride

end Consecutive.Gamma

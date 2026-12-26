module

public import Runs.TransportSplice
public import OAI.NumberTheory.ABC.Cost.TailSplit
public import OAI.NumberTheory.ABC.Decoder.Group
import OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.RowCost

/-!
# A simultaneous family of transport matrices

The common first matrix and source and destination mask functions are fixed
before the labels are chosen for the rank test. The joint height bounds
come from the row estimates, and the first error has one common kernel.
-/

@[expose] public section
noncomputable section

namespace Consecutive.IntegerProxy.PrimeTransport

open NumberField Filter OAI.LinearAlgebra OAI.NumberTheory.ABC.Decoder Real
open OAI.NumberTheory.Vojta.Unbounded.LinearForms
open HorizontalPacket AlgebraicTransport OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.ABC.Transport (discrepancy)
open OAI.NumberTheory.ABC.Witt (W)

attribute [local instance] s_ne_zero

variable {P : ProbeParameters} {L : ℝ} {T : ℕ} {Q : Families P.s P.s}
    {y : P.I → P.Target × Fin P.σ.n → ℤ}
    {K : Type} [Field K]

namespace Buffered

variable (b : Buffered P L T Q.onInt y)

/-- One second-stage matrix per label and signed channel sum. -/
structure Family (z : P.I → P.Target × Fin P.σ.n → 𝓞 K) where
  leg : P.I → P.Target × Fin P.σ.n → Matrix b.D b.D (𝓞 K)
  good (i j) : b.Ready i (z i j) (leg i j)
  at_star (j) : leg P.star j = castMatrix K (b.close.leg P.star j)

variable {b} {z : P.I → P.Target × Fin P.σ.n → 𝓞 K}

namespace Family

variable (A : b.Family z)

/-- Integer matrices are already a family over any number field. -/
def ofInt [CharZero K] (b : Buffered P L T Q.onInt y) :
    b.Family (fun i j => (y i j : 𝓞 K)) where
  leg i j := castMatrix K (b.close.leg i j)
  good := b.ready_int
  at_star _ := rfl

def total (i : P.I) (j : P.Target × Fin P.σ.n) : Matrix b.D b.D (𝓞 K) :=
  A.leg i j * castMatrix K b.via

theorem via_good [CharZero K] (b : Buffered P L T Q.onInt y) (i : P.I) :
    Good K Q (fun d => castMask K (b.minus d).val) (fun d => castMask K (b.plus d).val)
      (castMatrix K b.via) (allowance P T i) (exp (-P.σ.lam * P.σ.B)) :=
  Good.of_int K (𝓞 K) (b.via_good i)

variable [CharZero K]

theorem total_good (i : P.I) (j : P.Target × Fin P.σ.n) :
    Good K Q (fun d => castMask K (b.minus d).val)
      (fun d => castMask K (b.plus d).val * central P.s (z i j))
      (A.total i j) (2 * allowance P T i)
      (exp (-P.σ.lam * P.σ.B) + error P) := by
  rw [two_mul]
  exact (via_good b i).trans (A.good i j)

theorem det_ne (i : P.I) (j : P.Target × Fin P.σ.n) : (A.total i j).det ≠ 0 :=
  (A.total_good i j).det_ne

theorem row (i : P.I) (j : P.Target × Fin P.σ.n) :
    RowCost K (A.total i j) (2 * allowance P T i) :=
  (A.total_good i j).row

theorem entry (i : P.I) (j : P.Target × Fin P.σ.n) (v : InfinitePlace K) (u w : b.D) :
    v ((A.total i j u w : 𝓞 K) : K) ≤ exp (2 * allowance P T i) :=
  (A.row i j).entry_le v u w

/-- The splitting holds on every finite selection of label-target pairs. -/
theorem split {I : Type} [Finite I] (a : I → P.I) (t : I → P.Target) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (φ : 𝓞 K →+* W p P.s (ZMod p)),
      HasSplit P.σ.lam P.σ.kappa P.σ.B (n := P.σ.n)
        (fun i j => discrepancy
          ((Q p).F ∘ (fun u => Unitriangular.map φ (castMask K (b.minus u).val)))
          ((Q p).F ∘ (fun u => Unitriangular.map φ
            (castMask K (b.plus u).val * central P.s (z (a i) (t i, j)))))
          ((A.total (a i) (t i, j)).map (W.base.comp φ))) := by
  have g (i : I) (j : Fin P.σ.n) := A.good (a i) (t i, j)
  unfold Ready at g
  filter_upwards [(via_good (K := K) b P.star).eventually_leaks,
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      (g i j).eventually_leaks] with p hv hl
  intro inst φ
  have h := hv φ
  have k := fun i j => hl i j φ
  simp only [total, Matrix.map_mul]
  exact FiniteObstruction.split_of_leaks h k

end Family
end Buffered

end Consecutive.IntegerProxy.PrimeTransport

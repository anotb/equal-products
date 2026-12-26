module

public import Runs.ProjEuclidean
public import Runs.ProjForm
public import Runs.ProjMovingPair
public import Runs.ElimGeometry

/-!
# A uniform choice of directions for the two long blocks

The product, translation grid, multiplier bounds, and size of the
ordinary division table are fixed before the certificate field.
-/

@[expose] public section
noncomputable section
namespace Consecutive.Detect

open MvPolynomial OAI.NumberTheory.ABC.Witt Consecutive.WittGrid
open Consecutive.Elim

variable {A k l U : ℕ} {K : Type} [Field K]

/-- Degrees used in the leading product. -/
def lengths (U : ℕ) (ν : Direction A k l) : ℕ := U * ν.length

def movingLeading (A k l U : ℕ) : MvPolynomial Bool ℤ :=
  formProduct (A:=A) (k:=k) (l:=l) (lengths U)

def movingLeadingCost (A k l U : ℕ) (wx wy : ℝ) : ℝ :=
  ∑ ν : Direction A k l, (lengths U ν) * ν.cost wx wy

def coeffX (A U : ℕ) := (2*A+1)*(2*A+1)*U + (2*A*A+2*A) + A

def coeffY (A U : ℕ) := (2*A+1)*(2*A+1)*U + (2*A+1) + A

def charThreshold (A k l : ℕ) := 2*k*l + A*k + A*l + k + l + 1

theorem bounded_grid (k l : ℕ) : bounded k l (@gridShift k l) := by
  intro j
  obtain ⟨h1,h2⟩ := gridShift_bound j
  rw [abs_le, abs_le]
  omega

variable {p m b C₀ W₀ : ℕ} [Fact p.Prime] [CharP K p]
  {dx dy : ℝ} {f : WP Bool (m+1) K} {B : MvPolynomial Bool K}

/-- Exactly one layer of elimination is used. The Gauss error bound
is valid for every admissible pair of weights. -/
theorem leading_system (hf : Packet p b C₀ W₀ (k*A) (l*A) A dx dy (outer k) (outer l) f B)
    (hA : 1 ≤ A) (hk : A < k) (hl : A < l) (hU : 2*A*A+A+1 ≤ U)
    (hchar : charThreshold A k l ≤ p) :
    ∃ V : MvPolynomial Bool K, ∃ S : Indices m, ∃ g H R,
      MovingSystem (p:=p) b C₀ W₀ A dx dy (↑(coeffX A U*k : ℕ)) (↑(coeffY A U*l : ℕ))
        (bounded_grid k l) (liftPoly K (movingLeading A k l U)) V S g H R ∧
      ∀ wx wy δ : ℝ, 0 ≤ wx → 0 ≤ wy → 0 ≤ δ → δ ≤ k*wx → δ ≤ l*wy →
        Deg (fun i : Bool => if i then wy else wx) (movingLeadingCost A k l U wx wy)
          (liftPoly K (movingLeading A k l U)) ∧
        Deg (fun i : Bool => if i then wy else wx) (movingLeadingCost A k l U wx wy - δ) V := by
  have hX := hf.projected.degX
  have hY := hf.projected.degY
  rw [mul_comm] at hX hY
  obtain ⟨P,Q,hP,hD,hQx,hQy,hd⟩ := Consecutive.Elim.general hA hk hl B hf.projected.ne
    hX hY (cast_fin_injective hchar)
  have hn (ν : Direction A k l) : (P ν).natDegree + ν.length ≤ lengths U ν := by
    have hu := Nat.mul_le_mul_right ν.length hU
    rw [add_mul,one_mul] at hu
    exact (Nat.add_le_add_right (hD ν) _).trans hu
  obtain ⟨V,S,R,hV,hS,hR,he⟩ := hf.projected.directions_div (r:=Direction.length)
    (Direction.form K) P (fun ν => tPolynomial K (lengths U ν)) Q gridShift hd
    hQx hQy hP (fun ν => tPolynomial_degree _ _) hn
  have hc (i) : TwoBounds p (↑(coeffX A U*k : ℕ)) (↑(coeffY A U*l : ℕ)) A (R i) := by
    refine (hR i).mono (Nat.cast_le.mpr ?_) (Nat.cast_le.mpr ?_) le_rfl
    · conv_rhs => rw [coeffX, add_mul _ A k, add_mul _ _ k, mul_comm A k]
      exact Nat.add_le_add_right (Nat.add_le_add_right (Direction.degree_sum_X K U) _) _
    · conv_rhs => rw [coeffY, add_mul _ A l, add_mul _ _ l, mul_comm A l]
      exact Nat.add_le_add_right (Nat.add_le_add_right (Direction.degree_sum_Y K U) _) _
  have he' : toBases p m (liftPoly K (movingLeading A k l U) + V) =
      ∑ i, R i * atShift p (gridShift i.1) (invDeriv p i.2.val f) := by
    rw [movingLeading, lift_formProduct]
    exact he
  obtain ⟨g,H,hm⟩ := hf.moving_system (bounded_grid k l) hS hc he'
  refine ⟨V,S,g,H,R,hm,?_⟩
  intro wx wy δ hx hy hd hδx hδy
  rw [movingLeading, lift_formProduct]
  exact hV _ (fun ν => ν.cost wx wy) δ (fun ν => ν.cost_nonneg hx hy)
    (fun ν => ν.form_deg K wx wy) hd (fun ν =>
      (ν.length_cost hx hy hδx (le_max_left _ _) hδy (le_max_right _ _)).1)

end Consecutive.Detect

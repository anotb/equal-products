module

public import Runs.ElimSlots

/-!
# One instance of the moving-pair argument
-/

@[expose] public section
noncomputable section
namespace Consecutive.Elim.Plan
open HighLabels Detect Real Ratio

variable {U γ : ℝ} (P : Plan U γ)

def endpoints (x y : ℕ) (i : Bool) : ℕ := if i then y else x

def widths (k l : ℕ) (i : Bool) : ℕ := if i then l/P.H else k/P.H

def axisCost (x y : ℕ) (M : ℝ) (i : Bool) : ℝ := log (endpoints x y i) / M

def gcdNat (x k y l : ℕ) := Nat.gcd (Ratio.P x k) (Ratio.P y l)

def dNorm (x k y l : ℕ) (M : ℝ) : ℝ := log (gcdNat x k y l) / M

def Δ (x k y l : ℕ) (M : ℝ) : ℝ := P.b * dNorm x k y l M

def τ (x k y l : ℕ) (M : ℝ) : ℝ :=
  movingLeadingCost P.e k l P.N (axisCost x y M false) (axisCost x y M true)

def shared (x k y l : ℕ) : ℤ :=
  (gcdNat x k y l : ℤ)^P.b * Direction.common P.e k l P.N x y (k/P.H) (l/P.H)

def shifted (x k y l : ℕ) (u : Bool → ℤ) : ℤ :=
  MvPolynomial.eval (Direction.point x y + u) (movingLeading P.e k l P.N)

def table (k l : ℕ) := grid P.L P.J k l P.b (k/P.D) (l/P.D) (movingLeading P.e k l P.N)

lemma gcdNat_pos (x k y l : ℕ) : 0 < gcdNat x k y l := Nat.gcd_pos_of_pos_left _ (P_pos ..)

lemma gcdNat_dvd (x k y l : ℕ) (i : Bool) :
    gcdNat x k y l ∣ Ratio.P (endpoints x y i) ((P.table k l).k i) := by
  cases i
  · exact Nat.gcd_dvd_left ..
  · exact Nat.gcd_dvd_right ..

lemma delta_eq (x k y l : ℕ) (M : ℝ) :
    P.Δ x k y l M = Direction.delta x k y l P.b M := by
  simp only [Δ,dNorm,gcdNat,Direction.delta,Direction.divisor,Int.cast_natCast,mul_div_assoc]

lemma mass_eq (x k y l : ℕ) (M : ℝ) :
    P.τ x k y l M = Direction.mass P.e k l P.N x y M := rfl

lemma shifted_eq (x k y l : ℕ) (u : Bool → ℤ) :
    P.shifted x k y l u = Direction.target P.e k l P.N x y u := rfl

/-- Bounds and integer identities before the label family is chosen. -/
structure Frame (P : Plan U γ) (x k y l : ℕ) (M ω E : ℝ) : Prop where
  mass : 0 < M
  digits : 0 < ω
  precise : ω ≤ P.precision
  tilt : 0 ≤ E
  tilt_le : E ≤ M
  tilt_log : log 3 ≤ ω*E
  sizeX : 3*k+1 ≤ x
  sizeY : 3*l+1 ≤ y
  startX : P.k₀ ≤ k
  startY : P.k₀ ≤ l
  lengthX : P.e < k
  lengthY : P.e < l
  tableX : P.D ≤ k
  tableY : P.D ≤ l
  upperX : k * log x ≤ U*M
  upperY : l * log y ≤ U*M
  lowerX : U⁻¹ ≤ k * axisCost x y M false
  lowerY : U⁻¹ ≤ l * axisCost x y M true
  axis : ∀ i, 0 < axisCost x y M i ∧ axisCost x y M i ≤ 1
  residual : P.e * max (axisCost x y M false) (axisCost x y M true) ≤ P.g
  div_low : γ ≤ dNorm x k y l M
  div_high : dNorm x k y l M ≤ U+1
  leading : 0 ≤ P.τ x k y l M ∧ P.τ x k y l M ≤ Direction.cap P.e * (P.N:ℝ) * U
  axes : ∀ u : Bool → ℤ, (∀ i, |u i| ≤ P.widths k l i) → ∀ i,
    |((endpoints x y i : ℤ) + u i : ℝ)| + 1 ≤ exp (axisCost x y M i * (M+E))
  targets : ∀ u : Bool → ℤ, (∀ i, |u i| ≤ P.widths k l i) →
    let T := P.shifted x k y l u
    let W := P.shared x k y l
    W ∣ (gcdNat x k y l : ℤ)^P.b * T ∧ W ≠ 0 ∧ T ≠ 0 ∧
      |(T:ℝ)| ≤ exp ((P.τ x k y l M + ω)*M) ∧
      (P.Δ x k y l M + P.τ x k y l M - P.g)*M ≤ log W

end Consecutive.Elim.Plan

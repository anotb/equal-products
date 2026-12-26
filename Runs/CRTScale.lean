module

public import Runs.CRTComplements

/-!
# Complementary products and the common clearing scale

For each pair take the product of all factors except the two marked
ones. Its inverse numerator clears both quotients.
-/

@[expose] public section
noncomputable section
namespace Consecutive.WittGrid.CRT
open Finset MvPolynomial OAI.NumberTheory.ABC.Witt
open Finsupp (weight)

variable {p s : ℕ} [Fact p.Prime] [NeZero s] {K : Type} [Field K]
open CSym Five
variable (I : Bool → Finset ℤ) (a : Bool → ℤ)

/-- A copy of the depleted product in one coordinate. -/
def depleted (i : Bool) : W p s (WP Five s K) :=
  block ((I i).erase (a i)) (wx (coord i))

/-- Both complementary products. -/
def pairProd : W p s (WP Five s K) :=
  depleted I a false * depleted I a true

/-- Removing the left factor uses the right factor and vice versa. -/
def adjoint (i : Bool) : W p s (WP Five s K) :=
  inverseNumerator (pairProd I a) * depleted I a (!i)

/-- The common scalar parameter of the two cleared Witt equations. -/
def scaleFactor : WP Five s K :=
  W.base (pairProd (p := p) I a) ^ s

def mark (i : Bool) : W p s (WP Five s K) :=
  wx (coord i) + (a i : W p s (WP Five s K))

def defect (i : Bool) : W p s (WP Five s K) :=
  block (I i) (wx (coord i)) - wx common * wx (aux i)

/-- The substitution for the five formal arguments. -/
def arg : CSym → W p s (WP Five s K)
  | divisor => wx common
  | quotient i => adjoint I a i * wx (aux i)
  | remainder i => adjoint I a i * defect I i

def centered (z : Five → W p s K) : Prop :=
  ∀ i, block (I i) (z (coord i)) = z common * z (aux i)

/-- Simultaneous estimates for every weight vector. -/
def sides (v : Five → ℝ) : ℝ :=
  (I false).card * v (coord false) + (I true).card * v (coord true)

def rest (v : Five → ℝ) : ℝ := v common + v (aux false) + v (aux true)

def price (s : ℕ) (v : Five → ℝ) : ℝ := ((s:ℝ) + 2) * sides I v + rest v

omit [NeZero s] in
theorem mark_depleted (ha : ∀ i, a i ∈ I i) (i : Bool) :
    depleted (p := p) (s := s) (K := K) I a i * mark a i =
      block (I i) (wx (coord i)) :=
  prod_erase_mul (I i) (fun j => wx (p := p) (s := s) (R := K) (coord i) +
    (j : W p s (WP Five s K))) (ha i)

theorem adjoint_depleted [CharP K p] (i : Bool) :
    adjoint (p := p) (s := s) (K := K) I a i * depleted I a i =
      W.teich (scaleFactor (p := p) I a) := by
  have he : depleted I a (!i) * depleted I a i =
      pairProd (p := p) (s := s) (K := K) I a := by
    cases i
    · exact mul_comm _ _
    · rfl
  rw [adjoint, mul_assoc, he, inverse_mul, scaleFactor]

theorem arg_identity [CharP K p] (ha : ∀ i, a i ∈ I i) (i : Bool) :
    arg (p := p) (s := s) (K := K) I a divisor * arg I a (quotient i) +
      arg I a (remainder i) = W.teich (scaleFactor (p := p) I a) * mark a i := by
  change wx common * (adjoint I a i * wx (aux i)) + adjoint I a i *
    (block (I i) (wx (coord i)) - wx common * wx (aux i)) = _
  rw [mul_left_comm (wx common), ← mul_add, add_sub_cancel, ← mark_depleted I a ha,
    ← mul_assoc, adjoint_depleted]

theorem arg_vanishing {z : Five → W p s K} (hz : centered I z) (i : Bool) :
    WLow (wt p) 1 (W.map (shift z) (arg (p := p) (s := s) (K := K) I a (remainder i))) := by
  rw [arg, map_mul]
  rw [← zero_add (1 : ℝ)]
  exact (WLow.any (wt_nonneg p)).mul (block_center (I i) i z (hz i))

variable {v : Five → ℝ} (hv : ∀ i, 0 ≤ v i)

include hv
theorem sides_nn : 0 ≤ sides I v :=
  add_nonneg (mul_nonneg (Nat.cast_nonneg _) (hv _)) (mul_nonneg (Nat.cast_nonneg _) (hv _))

theorem rest_nn : 0 ≤ rest v :=
  add_nonneg (add_nonneg (hv _) (hv _)) (hv _)

omit [NeZero s] in
theorem price_nn : 0 ≤ price I s v :=
  add_nonneg (mul_nonneg (by positivity) (sides_nn I hv)) (rest_nn hv)

theorem side_le (i : Bool) : (I i).card * v (coord i) ≤ sides I v := by
  unfold sides
  cases i
  · exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (hv _))
  · exact le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) (hv _))

theorem rest_le (i : Bool) : v common + v (aux i) ≤ rest v := by
  unfold rest
  cases i
  · exact le_add_of_nonneg_right (hv _)
  · exact add_le_add_left (le_add_of_nonneg_right (hv _)) _

omit [NeZero s] in
theorem depleted_degree (i : Bool) :
    WDeg (scaledWt p v) ((I i).card * v (coord i))
      (depleted (p := p) (s := s) (K := K) I a i) :=
  (block_degree WDeg.wx_scaled (hv _) _).mono (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (card_erase_le ..)) (hv _))

omit [NeZero s] in
theorem pairProd_degree :
    WDeg (scaledWt p v) (sides I v) (pairProd (p := p) (s := s) (K := K) I a) :=
  (depleted_degree I a hv false).mul (depleted_degree I a hv true)

theorem scaleFactor_degree :
    Deg (scaledWt p v) (price I s v) (scaleFactor (p := p) (s := s) (K := K) I a) := by
  refine (((pairProd_degree I a hv).slot_zero).pow s).mono ?_
  unfold price
  linarith only [sides_nn I hv, rest_nn hv]

theorem adjoint_degree (i : Bool) :
    WDeg (scaledWt p v) (((s:ℝ)+1)*sides I v)
      (adjoint (p := p) (s := s) (K := K) I a i) := by
  refine ((inverse_degree (pairProd_degree I a hv) (sides_nn I hv)).mul
    (depleted_degree I a hv (!i))).mono ?_
  rw [add_mul, one_mul]
  exact add_le_add_right (side_le I hv _) _

omit [NeZero s] in
theorem defect_degree (i : Bool) :
    WDeg (scaledWt p v) (sides I v + rest v)
      (defect (p := p) (s := s) (K := K) I i) := by
  refine WDeg.sub ((block_degree WDeg.wx_scaled (hv _) _).mono ?_)
    ((WDeg.wx_scaled.mul WDeg.wx_scaled).mono ?_)
  · exact (side_le I hv i).trans (le_add_of_nonneg_right (rest_nn hv))
  · exact (rest_le hv i).trans (le_add_of_nonneg_left (sides_nn I hv))

theorem arg_degree (i : CSym) :
    WDeg (scaledWt p v) (price I s v) (arg (p := p) (s := s) (K := K) I a i) := by
  unfold price
  cases i with
  | divisor =>
    refine WDeg.wx_scaled.mono ?_
    refine le_add_of_nonneg_of_le (mul_nonneg (by positivity) (sides_nn I hv)) ?_
    exact (le_add_of_nonneg_right (hv (aux false))).trans (rest_le hv false)
  | quotient j =>
    refine ((adjoint_degree I a hv j).mul WDeg.wx_scaled).mono ?_
    linarith only [sides_nn I hv, rest_le hv j, hv common]
  | remainder j =>
    refine ((adjoint_degree I a hv j).mul (defect_degree I hv j)).mono ?_
    exact le_of_eq (by ring)

omit hv

variable [CharP K p]

omit [NeZero s] in
theorem depleted_energy (i : Bool) :
    WEnergy (energy p) (depleted (p := p) (s := s) (K := K) I a i) :=
  block_energy WEnergy.wx _

omit [NeZero s] in
theorem pairProd_energy :
    WEnergy (energy p) (pairProd (p := p) (s := s) (K := K) I a) :=
  (depleted_energy I a false).mul (depleted_energy I a true)

theorem scaleFactor_energy :
    Deg (energy p) 0 (scaleFactor (p := p) (s := s) (K := K) I a) := by
  rw [scaleFactor, W.base_apply]
  simpa only [mul_zero] using
    (energy_base (pairProd_energy (p := p) (s := s) (K := K) I a)).pow s

theorem adjoint_energy (i : Bool) :
    WEnergy (energy p) (adjoint (p := p) (s := s) (K := K) I a i) :=
  (inverse_energy (pairProd_energy I a)).mul (depleted_energy I a (!i))

theorem arg_energy (i : CSym) :
    WEnergy (energy p) (arg (p := p) (s := s) (K := K) I a i) := by
  cases i with
  | divisor => exact WEnergy.wx
  | quotient j => exact (adjoint_energy I a j).mul WEnergy.wx
  | remainder j =>
    exact (adjoint_energy I a j).mul
      ((block_energy WEnergy.wx _).sub (WEnergy.wx.mul WEnergy.wx))

/-- Concrete data for the polynomial denominator clearing. -/
def setup (ha : ∀ i, a i ∈ I i) : Setup p s K where
  u := mark a
  scale := scaleFactor (p := p) I a
  r := arg I a
  center := centered I
  budget := price I s
  budget_nonneg _ hv := price_nn I hv
  scale_degree _ hv := scaleFactor_degree I a hv
  scale_energy := scaleFactor_energy I a
  u_degree _ hv i := shifted_degree WDeg.wx_scaled (hv (coord i)) (a i)
  u_energy i := shifted_energy WEnergy.wx (a i)
  r_degree _ hv := arg_degree I a hv
  r_energy := arg_energy I a
  r_divisor := rfl
  identity := arg_identity I a ha
  vanishing _ hz := arg_vanishing I a hz

end Consecutive.WittGrid.CRT

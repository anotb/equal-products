module

public import Runs.GammaMix

@[expose] public section

/-! A congruence correction using only integral matrices.

For each node the rows with order i and i+b ≤ ν are corrected by translating
the available Taylor expansion backwards in the local quotient. The second
mixing is on the input and normalizes the integral basis at zero. The other
rows can be set to the identity at a cost of at most b rows per node. -/

noncomputable section

namespace Consecutive.Gamma.Correction

open OAI.NumberTheory.ABC.Transport.Hermite

variable {m ν b M ℓ : ℕ} {R S : Type} [CommRing R] [CommRing S]

/-- A matrix supported within the blocks corresponding to individual nodes. -/
def NodeLocal (U : Matrix (Slot m ν) (Slot m ν) R) : Prop :=
  ∀ i j : Slot m ν, i.1 ≠ j.1 → U i j = 0

theorem NodeLocal.map {U : Matrix (Slot m ν) (Slot m ν) R} (h : NodeLocal U)
    (f : R →+* S) : NodeLocal (U.map f) := by
  intro i j hij
  rw [Matrix.map_apply, h i j hij, map_zero]

/-- Lift entries in the finite quotient through their least nonnegative residues. -/
def liftMatrix (R : Type) [CommRing R] (U : Matrix (Slot m ν) (Slot m ν) (ZMod M)) :
    Matrix (Slot m ν) (Slot m ν) R :=
  U.map fun z => (z.val : R)

theorem NodeLocal.lift {U : Matrix (Slot m ν) (Slot m ν) (ZMod M)}
    (h : NodeLocal U) (R : Type) [CommRing R] : NodeLocal (liftMatrix R U) := by
  intro i j hij
  simp [liftMatrix, h i j hij]

theorem lift_map [NeZero M] (φ : R →+* ZMod M)
    (U : Matrix (Slot m ν) (Slot m ν) (ZMod M)) :
    (liftMatrix R U).map φ = U := by
  ext i j
  simp [liftMatrix]

/-- Normalizing on the right mixes inputs at the same node. -/
def normalize (R : Type) [CommRing R] (M : ℕ) : Matrix (Slot m ν) (Slot m ν) R :=
  liftMatrix R (matrix (m := m) (ν := ν) (0 : ZMod M))⁻¹

theorem normalize_local (hunit : IsUnit (matrix (m := m) (ν := ν) (0 : ZMod M)).det) :
    NodeLocal (normalize (m := m) (ν := ν) R M) :=
  NodeLocal.lift (inv_off hunit (fun i j h => fundamental_off i j h)) R

/-- The output mixing gives the backwards Taylor shift on all sufficiently low orders. -/
def mixed (φ : R →+* ZMod M) (x : R) : Matrix (Slot m ν) (Slot m ν) R :=
  liftMatrix R (mix (m := m) (ν := ν) (φ x)) *
    matrix (m := m) (ν := ν) x * normalize (m := m) (ν := ν) R M

/-- Replace the last b rows at every node by identity rows. -/
def patch (b : ℕ) (U : Matrix (Slot m ν) (Slot m ν) R) : Matrix (Slot m ν) (Slot m ν) R :=
  Matrix.of fun i j => if i.2.val + b ≤ ν then U i j else (1 : Matrix _ _ R) i j

def corrected (m ν b : ℕ) (φ : R →+* ZMod M) (x : R) : Matrix (Slot m ν) (Slot m ν) R :=
  patch b (mixed φ x)

theorem mixed_low [NeZero M] (φ : R →+* ZMod M) {x : R} (hx : (φ x)^b = 0)
    (hunit : IsUnit (matrix (m := m) (ν := ν) (0 : ZMod M)).det)
    (i j : Slot m ν) (hi : i.2.val + b ≤ ν) :
    ((mixed (m := m) (ν := ν) φ x).map φ) i j = (1 : Matrix _ _ (ZMod M)) i j := by
  rw [mixed, normalize, Matrix.map_mul, Matrix.map_mul, lift_map, lift_map, matrix_map]
  have heq := Matrix.mul_nonsing_inv _ hunit
  conv_rhs => rw [← heq]
  rw [Matrix.mul_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ => congrArg (· * _) (mix_low hx i k hi)

theorem corrected_map [NeZero M] (φ : R →+* ZMod M) {x : R} (hx : (φ x)^b = 0)
    (hunit : IsUnit (matrix (m := m) (ν := ν) (0 : ZMod M)).det) :
    (corrected m ν b φ x).map φ = 1 := by
  ext i j
  rw [corrected, patch, Matrix.map_apply, Matrix.of_apply]
  split
  · exact mixed_low φ hx hunit i j ‹_›
  · simp [Matrix.one_apply, apply_ite φ]

theorem corrected_det [NeZero M] [Nontrivial (ZMod M)] (φ : R →+* ZMod M)
    {x : R} (hx : (φ x)^b = 0)
    (hunit : IsUnit (matrix (m := m) (ν := ν) (0 : ZMod M)).det) :
    (corrected m ν b φ x).det ≠ 0 := by
  intro h
  have he := congrArg φ h
  rw [φ.map_det, map_zero] at he
  change ((corrected m ν b φ x).map φ).det = 0 at he
  rw [corrected_map φ hx hunit, Matrix.det_one] at he
  exact one_ne_zero he

end Consecutive.Gamma.Correction

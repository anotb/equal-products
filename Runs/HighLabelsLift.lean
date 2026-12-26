module

public import Runs.HighLabelsData

/-!
# Local lifts preserving the two products and all division identities
-/

@[expose] public section
noncomputable section
namespace Consecutive.HighLabels

open MvPolynomial WittGrid WittGrid.Five

variable {ι : Type}

def small (N : ℕ) (z : ℤ) : ℤ := ((z : ZMod N).val : ℤ)

variable {N : ℕ}

@[simp] theorem small_cast [NeZero N] (z : ℤ) :
    (small N z : ZMod N) = z := by
  rw [small, Int.cast_natCast, ZMod.natCast_zmod_val]

theorem small_lt [NeZero N] (z : ℤ) : (small N z).natAbs < N := by
  rw [small, Int.natAbs_natCast]
  exact ZMod.val_lt _

/-- A short multiple of the new common divisor with the prescribed
residue, including when zero is itself an admissible representative. -/
def multiple (N : ℕ) (D z : ℤ) : ℤ :=
  small N D * (((z : ZMod N) * (D : ZMod N)⁻¹).val : ℤ)

theorem multiple_dvd (D z : ℤ) : small N D ∣ multiple N D z := dvd_mul_right ..

theorem multiple_cast [NeZero N] {D : ℤ} (hD : IsUnit (D : ZMod N)) (z : ℤ) :
    (multiple N D z : ZMod N) = z := by
  rw [multiple, Int.cast_mul, Int.cast_natCast, small_cast, ZMod.natCast_zmod_val,
    mul_left_comm, ZMod.mul_inv_of_unit _ hD, mul_one]

theorem multiple_lt [NeZero N] (D z : ℤ) : (multiple N D z).natAbs < N^2 := by
  rw [multiple, Int.natAbs_mul, Int.natAbs_natCast, pow_two]
  exact Nat.mul_lt_mul_of_lt_of_lt (small_lt D) (ZMod.val_lt _)

theorem eval_cast_eq {σ : Type} {z z' : σ → ℤ}
    (h : ∀ i, (z' i : ZMod N) = (z i : ZMod N)) (t : MvPolynomial σ ℤ) :
    (eval z' t : ZMod N) = eval z t := by
  rw [← eval_liftPoly, ← eval_liftPoly]
  exact congrArg (fun g => eval g (Detect.liftPoly (ZMod N) t)) (funext h)

namespace Data

variable {a : Data ι} {z z' : Bool → ℤ} {v v' : Entry ι → ℤ}

/-- The non-free slots of a valid label inherit the congruence from the
two integer coordinates, the common divisor and the coarse quotients. -/
theorem Valid.cast_eq (h : a.Valid z v) (h' : a.Valid z' v')
    (hD : IsUnit (v divSlot : ZMod N))
    (hc : (v' divSlot : ZMod N) = v divSlot)
    (hz : ∀ i, (z' i : ZMod N) = z i)
    (hq : ∀ i, (v' (quoSlot i) : ZMod N) = v (quoSlot i)) :
    ∀ i, (v' i : ZMod N) = v i := by
  rintro (_ | i | ⟨i,j⟩)
  · exact hc
  · apply hD.mul_left_cancel
    rw [← hc, ← Int.cast_mul, ← h'.centers, hc, ← Int.cast_mul, ← h.centers,
      ← map_block, ← map_block, hz]
  · cases i
    · have hl : (a.left z' (v' divSlot) j : ZMod N) = a.left z (v divSlot) j := by
        simp only [left, Int.cast_mul, Int.cast_pow, hz, hc]
      rw [h'.table, h.table, Int.cast_add, Int.cast_add, Int.cast_mul, Int.cast_mul,
        hq, eval_cast_eq hz] at hl
      exact add_right_cancel hl
    · exact hq j

def helper (a : Data ι) (N : ℕ) (z : Bool → ℤ) (D : ℤ) : Entry ι → ℤ :=
  a.fill (fun j => multiple N D (z j)) (small N D) (fun i => small N (a.quot z D i))

@[simp] theorem helper_divSlot (a : Data ι) (z : Bool → ℤ) (D : ℤ) :
    a.helper N z D divSlot = small N D := rfl

@[simp] theorem helper_quoSlot (a : Data ι) (z : Bool → ℤ) (D : ℤ) (i : ι) :
    a.helper N z D (quoSlot i) = small N (a.quot z D i) := rfl

theorem helper_valid (a : Data ι) (N : ℕ) (z : Bool → ℤ) (D : ℤ) :
    a.Valid (fun j => multiple N D (z j)) (a.helper N z D) :=
  a.fill_valid _ _ _ (fun _ => block_dvd_of_multiple _ (multiple_dvd _ _))

theorem helper_cast [NeZero N] {D : ℤ} (hD : IsUnit (D : ZMod N))
    (h : a.Valid z (a.target z D)) (e : Entry ι) :
    (a.helper N z D e : ZMod N) = a.target z D e :=
  h.cast_eq (a.helper_valid N z D) hD (small_cast _) (fun _ => multiple_cast hD _)
    (fun _ => small_cast _) e

theorem valid_shift {X : Bool → ℕ} {u : Bool → ℤ} {D : ℕ}
    (h : ∀ i, D ∣ Ratio.P (X i) (a.k i))
    (hu : ∀ i, |u i| ≤ (a.k i : ℤ)) :
    let z := fun i => (X i : ℤ) + u i
    a.Valid z (a.target z D) :=
  a.target_valid _ _ (fun i => block_dvd_of_shift (h i) (hu i))

theorem helper_shift {X : Bool → ℕ} {u : Bool → ℤ} {D ℓ s : ℕ}
    (h : ∀ i, D ∣ Ratio.P (X i) (a.k i)) (hu : ∀ i, |u i| ≤ (a.k i : ℤ))
    (hp : ℓ.Prime) (hd : ¬ ℓ ∣ D) (e : Entry ι) :
    let z := fun i => (X i : ℤ) + u i
    (a.helper (ℓ^s) z D e : ZMod (ℓ^s)) = a.target z D e := by
  have : NeZero (ℓ^s) := ⟨pow_ne_zero _ hp.ne_zero⟩
  apply helper_cast _ (valid_shift h hu)
  rw [Int.cast_natCast, ZMod.isUnit_iff_coprime]
  exact Nat.Coprime.pow_right _ (hp.coprime_iff_not_dvd.mpr hd).symm

end Data

end Consecutive.HighLabels

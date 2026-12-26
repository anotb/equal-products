module

public import Runs.WittTarget
public import Runs.RealizeDigits

/-!
# Integer coordinates for a pair of growing blocks

The pair of input coordinates is kept as signed integers.  The common
divisor, two exact quotients and the division table will each receive a
separate string of digits in a single shared radix.
-/

@[expose] public section
noncomputable section
namespace Consecutive.HighLabels

open MvPolynomial WittGrid WittGrid.Five

variable {ι : Type}

/-- The shape is independent of the certificate prime. -/
structure Data (ι : Type) where
  k : Bool → ℕ
  b : ℕ
  e : ι → Bool → ℕ
  t : MvPolynomial Bool ℤ

abbrev Entry (ι : Type) := Option (Bool ⊕ Bool × ι)
abbrev divSlot : Entry ι := none
abbrev auxSlot (j : Bool) : Entry ι := some (.inl j)
abbrev remSlot (i : ι) : Entry ι := some (.inr (false,i))
abbrev quoSlot (i : ι) : Entry ι := some (.inr (true,i))

/-- Two coordinates, one radix, and one coordinate per digit. -/
abbrev Col (len : Entry ι → ℕ) := Bool ⊕ Option ((e : Entry ι) × Fin (len e))
abbrev axis {len : Entry ι → ℕ} (j : Bool) : Col len := .inl j
abbrev radix {len : Entry ι → ℕ} : Col len := .inr none
abbrev digit {len : Entry ι → ℕ} (e : Entry ι) (i : Fin (len e)) : Col len :=
  .inr (some ⟨e,i⟩)

def pack {len : Entry ι → ℕ} (z : Bool → ℤ) (θ : ℤ)
    (u : (e : Entry ι) → Fin (len e) → ℤ) : Col len → ℤ
  | .inl j => z j
  | .inr none => θ
  | .inr (some ⟨e,i⟩) => u e i

def readPoly (len : Entry ι → ℕ) (e : Entry ι) : MvPolynomial (Col len) ℤ :=
  Detect.digits radix (digit e)

def fivePoly (len : Entry ι → ℕ) : Five → MvPolynomial (Col len) ℤ
  | coord i => X (axis i)
  | common => readPoly len divSlot
  | aux i => readPoly len (auxSlot i)

variable {len : Entry ι → ℕ}

@[simp] theorem eval_readPoly (z : Col len → ℤ) (e : Entry ι) :
    eval z (readPoly len e) = Realize.read (z radix) (fun i => z (digit e i)) := by
  simp [readPoly, Detect.digits, Realize.read]

@[simp] theorem eval_axis (z : Col len → ℤ) (i : Bool) :
    eval z (fivePoly len (coord i)) = z (axis i) := by
  simp [fivePoly]

theorem eval_liftPoly {R : Type} [CommRing R] {σ : Type}
    (z : σ → ℤ) (P : MvPolynomial σ ℤ) :
    eval (fun i => (z i : R)) (Detect.liftPoly R P) = (eval z P : R) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [Detect.liftPoly]
  | add f g hf hg => simp only [Detect.liftPoly, map_add, Int.cast_add] at *; rw [hf,hg]
  | mul_X f i hf => simp only [Detect.liftPoly, map_mul, map_X, eval_X, Int.cast_mul] at *; rw [hf]

theorem map_block {R : Type} [CommRing R] (I : Finset ℤ) (x : ℤ) :
    block I (x : R) = (block I x : ℤ) := by
  simp [WittGrid.block]

namespace Data

def left (a : Data ι) (z : Bool → ℤ) (D : ℤ) (i : ι) : ℤ :=
  D ^ a.b * z false ^ a.e i false * z true ^ a.e i true

/-- Only the Euclidean quotients will be free in a lift. The remainders
are prescribed by the table identity, even for a zero divisor t(z). -/
def fill (a : Data ι) (z : Bool → ℤ) (D : ℤ) (q : ι → ℤ) : Entry ι → ℤ
  | none => D
  | some (.inl j) => block (inner (a.k j)) (z j) / D
  | some (.inr (false,i)) => a.left z D i - eval z a.t * q i
  | some (.inr (true,i)) => q i

def quot (a : Data ι) (z : Bool → ℤ) (D : ℤ) (i : ι) : ℤ :=
  a.left z D i / eval z a.t

def target (a : Data ι) (z : Bool → ℤ) (D : ℤ) : Entry ι → ℤ :=
  a.fill z D (a.quot z D)

structure Valid (a : Data ι) (z : Bool → ℤ) (v : Entry ι → ℤ) : Prop where
  centers : ∀ i, block (inner (a.k i)) (z i) = v divSlot * v (auxSlot i)
  table : ∀ i, a.left z (v divSlot) i = v (remSlot i) + eval z a.t * v (quoSlot i)

variable (a : Data ι) (z : Bool → ℤ) (D : ℤ)

theorem fill_valid (q : ι → ℤ) (h : ∀ i, D ∣ block (inner (a.k i)) (z i)) :
    a.Valid z (a.fill z D q) := by
  constructor
  · intro i
    exact (Int.mul_ediv_cancel' (h i)).symm
  · intro i
    exact (sub_add_cancel _ _).symm

theorem target_valid (h : ∀ i, D ∣ block (inner (a.k i)) (z i)) :
    a.Valid z (a.target z D) := a.fill_valid z D _ h

@[simp] theorem target_divSlot : a.target z D divSlot = D := rfl

@[simp] theorem target_quoSlot (i : ι) :
    a.target z D (quoSlot i) = a.left z D i / eval z a.t := rfl

@[simp] theorem target_remSlot (i : ι) :
    a.target z D (remSlot i) = a.left z D i % eval z a.t := by
  change a.left z D i - eval z a.t * (a.left z D i / eval z a.t) = _
  exact sub_eq_iff_eq_add.mpr (Int.emod_add_mul_ediv _ _).symm

theorem target_rem_bound (i : ι) (ht : eval z a.t ≠ 0) :
    (a.target z D (remSlot i)).natAbs < (eval z a.t).natAbs := by
  rw [target_remSlot]
  have hp := Int.emod_nonneg (a.left z D i) ht
  have hb := Int.emod_lt (a.left z D i) ht
  omega

theorem target_quo_bound (i : ι) :
    (a.target z D (quoSlot i)).natAbs ≤ (a.left z D i).natAbs :=
  Int.natAbs_ediv_le_natAbs _ _

theorem target_aux_bound (i : Bool) :
    (a.target z D (auxSlot i)).natAbs ≤ (block (inner (a.k i)) (z i)).natAbs :=
  Int.natAbs_ediv_le_natAbs _ _

end Data

/-- Every target translate in the box has the same divisor. -/
theorem block_dvd_of_shift {x k D : ℕ} (hd : D ∣ Ratio.P x k)
    {u : ℤ} (hu : |u| ≤ k) :
    (D : ℤ) ∣ block (inner k) ((x:ℤ) + u) := by
  have hc : positive k ⊆ (inner k).image (u + ·) := by
    intro t ht
    simp only [positive, Finset.mem_Icc] at ht
    rw [abs_le] at hu
    exact Finset.mem_image.mpr ⟨t-u, Finset.mem_Icc.mpr (by omega), by omega⟩
  have ht := block_translate (x:ℤ) hc
  rw [Int.cast_id, positive_cast] at ht
  rw [ht]
  exact dvd_mul_of_dvd_left (by exact_mod_cast hd) _

theorem block_dvd_of_multiple {z D : ℤ} (k : ℕ) (hd : D ∣ z) :
    D ∣ block (inner k) z := by
  unfold WittGrid.block
  refine dvd_trans (show D ∣ z + (0 : ℤ) by simpa using hd)
    (Finset.dvd_prod_of_mem (fun i : ℤ => z + (i : ℤ))
      (show (0 : ℤ) ∈ inner k from Finset.mem_Icc.mpr (by omega)))

end Consecutive.HighLabels

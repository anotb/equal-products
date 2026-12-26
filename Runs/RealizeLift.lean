module

public import Runs.RealizeTarget
public import Runs.FibrePack

@[expose] public section

/-!
# Integer and polynomial lifts of the fixed-length entries

All normalized binomial factors use the same clearing integer. The
representatives are chosen at three types of index: the large center,
the leading term and the block row of each table entry.
-/

noncomputable section

namespace Consecutive.Realize

open Polynomial
open Consecutive.WittGrid
open Consecutive.Fibre
open Consecutive.Flat (atRoot)

variable {L J ℓ s d N M : ℕ} {a u : ℤ} {p : Params} {V B : ℝ}

/-- A positive representative, using M in place of zero. -/
def small (M : ℕ) (z : ZMod M) : ℕ := if z.val = 0 then M else z.val

theorem small_pos (hM : 0 < M) (z : ZMod M) : 0 < small M z := by
  unfold small
  split <;> omega

theorem small_le (hM : 0 < M) (z : ZMod M) : small M z ≤ M := by
  have : NeZero M := ⟨hM.ne'⟩
  unfold small
  split
  · exact le_rfl
  · exact z.val_lt.le

theorem small_cast (hM : 0 < M) (z : ZMod M) : (small M z : ZMod M) = z := by
  have : NeZero M := ⟨hM.ne'⟩
  unfold small
  split
  next hz => rw [ZMod.natCast_self, (ZMod.val_eq_zero z).mp hz]
  next => exact ZMod.natCast_zmod_val z

/-- Data for one helper group and one translated target. -/
structure Lift (p : Params) (u a : ℤ) (ℓ s d N L J : ℕ) (B : ℝ) where
  valid : Admissible p
  shift : |u| ≤ (p.k : ℤ)
  prime : ℓ.Prime
  order : 0 < s
  degree : 0 < d
  coprime : ¬ ℓ ∣ p.D
  clearing : p.B₀ = Fibre.clearing d N
  large : ℤ[X]
  lead : ℤ[X]
  rows : Cell L J → ℤ[X]
  large_spec : Representative ℓ (2 * s) d N (4 * p.k + 1) p.x a
    (u - 2 * (p.k : ℤ)) B large
  lead_spec : Representative ℓ (2 * s) d N p.n p.x a (u + 1) B lead
  rows_spec : ∀ i, Representative ℓ (2 * s) d N (i.1.val * p.Bx) p.x a u B (rows i)

theorem exists_lift [Fact ℓ.Prime] {x r t : ℤ} {z : ℤ_[ℓ]}
    (h : LocalData ℓ d N s x a r t z V B)
    (hx : x = p.x) (hp : Admissible p) (hu : |u| ≤ (p.k : ℤ))
    (hD : ¬ ℓ ∣ p.D) (hc : p.B₀ = clearing d N) (hk : 4 * p.k + 1 ≤ N)
    (hn : p.n ≤ N) (hL : L * p.Bx ≤ N) (hv : 3 * (p.k : ℝ) + 1 ≤ V) :
    Nonempty (Lift p u a ℓ s d N L J B) := by
  subst x
  have ht : ‖u‖ ≤ (p.k : ℝ) := by rw [Int.norm_eq_abs]; exact_mod_cast hu
  obtain ⟨C, hC⟩ := h.representatives _ (u - 2 * (p.k : ℤ)) hk (by
    have he := norm_sub_le u (2 * (p.k : ℤ))
    rw [norm_mul, Int.norm_eq_abs 2, Int.norm_eq_abs (p.k : ℤ), Int.cast_natCast,
      abs_of_nonneg (Nat.cast_nonneg _)] at he
    norm_num at he
    linarith)
  obtain ⟨T, hT⟩ := h.representatives _ (u + 1) hn (by
    have he := norm_add_le u 1
    rw [norm_one] at he
    linarith)
  have hA (i : Cell L J) := h.representatives (i.1.val * p.Bx) u
    ((Nat.mul_le_mul_right _ (Nat.le_of_lt_succ i.1.isLt)).trans hL) (by linarith)
  choose rows hr using hA
  exact ⟨hp, hu, h.place.normalized.prime, h.place.normalized.order, h.place.degree_pos,
    hD, hc, C, T, rows, hC, hT, hr⟩


namespace Params

open Consecutive.Ratio (P)

variable (p : Params) (M : ℕ)

def yLift := small M (p.y : ZMod M)
def dLift := small M (p.D : ZMod M)
def radixLift := small M (p.θ : ZMod M)
def quotientLift (u : ℤ) (i : Cell L J) := small M (p.entries u (.quo i) : ZMod M)
def scalar := small M ((centerUnit p.k : ZMod M) * (p.D : ZMod M)⁻¹)
def unitLift := p.scalar M * p.dLift M
def sLift := p.scalar M * P (p.yLift M) p.l

theorem unitLift_pos (hM : 0 < M) : 0 < p.unitLift M :=
  Nat.mul_pos (small_pos hM _) (small_pos hM _)

theorem unitLift_le (hM : 0 < M) : p.unitLift M ≤ M ^ 2 := by
  rw [sq]
  exact Nat.mul_le_mul (small_le hM _) (small_le hM _)

theorem unitLift_cast (hM : 0 < M) (hD : IsUnit (p.D : ZMod M)) :
    (p.unitLift M : ZMod M) = centerUnit p.k := by
  rw [unitLift, scalar, dLift, Nat.cast_mul, small_cast hM, small_cast hM, mul_assoc,
    ZMod.inv_mul_of_unit _ hD, mul_one]

end Params

namespace Lift

variable (h : Lift p u a ℓ s d N L J B)

include h in
theorem modulus_pos : 0 < ℓ ^ (2 * s) := pow_pos h.prime.pos _

include h in
theorem divisor_unit : IsUnit (p.D : ZMod (ℓ ^ (2 * s))) :=
  (ZMod.isUnit_natCast_iff_not_dvd_pow h.prime
    (Nat.mul_pos (by decide : 0 < 2) h.order)).mpr h.coprime

/-- Polynomial input before digit expansion. The table remainder is linear
in its block representative and in the representative of the leading term. -/
def entries (h : Lift p u a ℓ s d N L J B) : Entry L J → ℤ[X]
  | .Y => C (p.yLift (ℓ ^ (2 * s)) : ℤ)
  | .D => C (p.dLift (ℓ ^ (2 * s)) : ℤ)
  | .R => C (p.scalar (ℓ ^ (2 * s)) : ℤ) * h.large
  | .S => C (p.sLift (ℓ ^ (2 * s)) : ℤ)
  | .quo i => C (p.quotientLift (ℓ ^ (2 * s)) u i : ℤ)
  | .rem i =>
      let M := ℓ ^ (2 * s)
      C (↑(p.dLift M ^ p.b * p.radixLift M ^ (i.2.val * p.Bθ)) : ℤ) * h.rows i -
      C (↑(p.yLift M ^ p.m * p.quotientLift M u i) : ℤ) * h.lead

end Lift

end Consecutive.Realize

module

public import Runs.WittUniform
public import Runs.DetectCore
public import Runs.Ratio

/-!
# Integer labels for the normalized determinant

These formulas use the same product P as the arithmetic reduction to
one fixed length. All translated X-values share the same divisor and
the same unit. The first and second quotients are ordinary integers.
-/

@[expose] public section
noncomputable section

namespace Consecutive.WittGrid
open OAI.NumberTheory.ABC.Witt Five Six
open Consecutive.Detect Consecutive.Ratio

variable {R K : Type} [CommRing R] [Field K] {p m k l x y x' b B : ℕ}

theorem positive_cast (R : Type) [CommRing R] (x l : ℕ) :
    block (positive l) (x : R) = (P x l : R) := by
  have h : positive l = (Finset.Icc 1 l).image (Nat.cast : ℕ → ℤ) := by
    ext i
    simp only [positive, Finset.mem_Icc, Finset.mem_image]
    constructor
    · intro hi
      exact ⟨i.toNat, by omega, by omega⟩
    · rintro ⟨i,h,rfl⟩
      omega
  rw [block,h,Finset.prod_image (Nat.cast_injective.injOn), P]
  simp only [Int.cast_natCast, Nat.cast_prod, Nat.cast_add]

theorem inner_image (k : ℕ) :
    (inner k).image ((↑(2*k+1 : ℕ) : ℤ) + ·) = positive (4*k+1) := by
  ext i
  simp only [inner,positive,Finset.mem_Icc,Finset.mem_image]
  constructor
  · rintro ⟨j,h,rfl⟩
    omega
  · intro hi
    exact ⟨i-↑(2*k+1 : ℕ), by omega, by omega⟩

theorem inner_cast (R : Type) [CommRing R] {x' k : ℕ} (h : 2*k+1 ≤ x') :
    block (inner k) (x' : R) = ((4*k+1).factorial : R) * (binom (x'-(2*k+1)) (4*k+1) : R) := by
  have hprod := block_translate (R:=R) ((x'-(2*k+1) : ℕ):R) (inner_image k).ge
  rw [inner_image, Finset.sdiff_self, positive_cast] at hprod
  rw [Int.cast_natCast, ← Nat.cast_add, Nat.sub_add_cancel h] at hprod
  have hP := P_eq_ascFactorial (x'-(2*k+1)) (4*k+1)
  rw [← factorial_mul_binom] at hP
  rw [hprod,hP,Nat.cast_mul]
  simp [block]

def centerDiv (x k b : ℕ) := strip (binom x k) b

def centerUnit (k : ℕ) := (4*k+1).lcmUpto ^ 2

def coordinates (X Y D R S U : ℕ) : Six → ℕ
  | five (coord i) => if i then Y else X
  | five common => D
  | five (aux i) => if i then S else R
  | unit => U

def center (x y k l b B x' : ℕ) : Six → ℕ :=
  coordinates x' y (centerDiv x k b)
    (centerUnit k * (B * binom (x'-(2*k+1)) (4*k+1)) / centerDiv x k b)
    (centerUnit k * P y l / centerDiv x k b) (centerUnit k)

theorem center_X (x y k l b B x' : ℕ) :
    center x y k l b B x' (five (coord false)) = x' := rfl

theorem center_Y (x y k l b B x' : ℕ) :
    center x y k l b B x' (five (coord true)) = y := rfl

theorem center_common (x y k l b B x' : ℕ) :
    center x y k l b B x' (five common) = centerDiv x k b := rfl

theorem center_unit (x y k l b B x' : ℕ) :
    center x y k l b B x' unit = centerUnit k := rfl

theorem center_eqs (h1 : x' ≤ x+k) (h2 : x ≤ x'+k) (h3 : 2*k+1 ≤ x')
    (hd : binom x k ∣ b * P y l) (B : ℕ) :
    centerDiv x k b * center x y k l b B x' (five (aux false)) =
      centerUnit k * (B * binom (x'-(2*k+1)) (4*k+1)) ∧
    centerDiv x k b * center x y k l b B x' (five (aux true)) =
      centerUnit k * P y l := by
  have h := normalized_center_both h1 h2 h3 hd B
  exact ⟨Nat.mul_div_cancel' h.1, Nat.mul_div_cancel' h.2⟩

variable [Fact p.Prime]

/-- The target map before expanding the digits. -/
def target (p m : ℕ) [Fact p.Prime] (K : Type) [Field K]
    (x y k l b B : ℕ) (u : ℤ) (a : Six) : W p (m+1) K :=
  (center x y k l b B ((x:ℤ)+u).toNat a : W p (m+1) K)

theorem target_X {u : ℤ} (hu : -(k:ℤ) ≤ u) (hx : k ≤ x) :
    target p m K x y k l b B u (five (coord false)) = (x : W p (m+1) K) + u := by
  rw [target, center_X, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega : 0 ≤ (x:ℤ)+u),
    Int.cast_add, Int.cast_natCast]

theorem target_Y (u : ℤ) :
    target p m K x y k l b B u (five (coord true)) = y := rfl

theorem target_common (u : ℤ) :
    target p m K x y k l b B u (five common) = centerDiv x k b := rfl

theorem target_unit (u : ℤ) :
    target p m K x y k l b B u unit = centerUnit k := rfl

theorem center_normalized (h1 : x' ≤ x+k) (h2 : x ≤ x'+k) (h3 : 2*k+1 ≤ x')
    (hd : binom x k ∣ b * P y l) (hu : (centerUnit k : K) ≠ 0)
    (κ : Bool → W p (m+1) K)
    (hx : κ false * B = (4*k+1).factorial) (hy : κ true = 1) :
    Normalized (inner k) (positive l) κ
      (fun a => (center x y k l b B x' a : W p (m+1) K)) := by
  obtain ⟨hR,hS⟩ := center_eqs h1 h2 h3 hd B
  refine ⟨?_,?_,?_⟩ <;> dsimp only
  · rw [center_unit,map_natCast]
    exact hu
  · rw [center_unit,center_X,center_common,inner_cast _ h3,mul_left_comm (centerDiv x k b : W p (m+1) K),
      ← Nat.cast_mul (centerDiv x k b),hR,Nat.cast_mul,Nat.cast_mul]
    rw [← hx]
    ring
  · rw [center_unit,center_Y,center_common,positive_cast,hy,one_mul, ← Nat.cast_mul,
      ← Nat.cast_mul,hS]

theorem target_normalized {u : ℤ} (hu : -(k:ℤ) ≤ u ∧ u ≤ k) (hx : 3*k+1 ≤ x)
    (hd : binom x k ∣ b * P y l) (hU : (centerUnit k : K) ≠ 0)
    (κ : Bool → W p (m+1) K)
    (hκ : κ false * B = (4*k+1).factorial) (hκ' : κ true = 1) :
    Normalized (inner k) (positive l) κ (target p m K x y k l b B u) := by
  exact center_normalized (x':=((x:ℤ)+u).toNat) (by omega) (by omega) (by omega)
    hd hU κ hκ hκ'

theorem exists_scale (p m k B : ℕ) (K : Type) [Field K] [Fact p.Prime] [CharP K p]
    (hB : (B : K) ≠ 0) :
    ∃ κ : Bool → W p (m+1) K, κ false * B = (4*k+1).factorial ∧ κ true = 1 := by
  have hunit : IsUnit (B : W p (m+1) K) := by
    rw [W.isUnit_iff,map_natCast]
    exact isUnit_iff_ne_zero.mpr hB
  obtain ⟨a,ha⟩ := isUnit_iff_exists_inv.mp hunit
  exact ⟨fun i => if i then 1 else (4*k+1).factorial * a, by
    change (4*k+1).factorial * a * B = ((4*k+1).factorial : W p (m+1) K)
    rw [mul_assoc,mul_comm a,ha,mul_one],rfl⟩

end Consecutive.WittGrid

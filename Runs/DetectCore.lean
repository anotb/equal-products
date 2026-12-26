module

public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.RingTheory.Binomial

/-!
# Integer cores of all translates

An interval in a signed progression gives an ordinary product. For the
normalization by factorials the common product loses at most two copies
of the lcm of the lengths, even over the full grid of targets. No
coprimality between factors of a product is needed.
-/

@[expose] public section

namespace Consecutive.Detect

open Finset

section Signed

/-- Signed product on (x,x+n]. -/
def raw (x : ℤ) (n : ℕ) : ℤ := ∏ i ∈ range n, (x + 1 + i)

theorem raw_add (x : ℤ) (n m : ℕ) :
    raw x (n + m) = raw x n * raw (x + n) m := by
  rw [raw, prod_range_add, raw, raw]
  congr 1
  exact prod_congr rfl fun i _ => by push_cast; ring

theorem raw_subinterval {x y : ℤ} {j n : ℕ} (hleft : x ≤ y) (hright : y + j ≤ x + n) :
    raw y j ∣ raw x n := by
  let a := (y-x).toNat
  have hx : x + a = y := by dsimp [a]; omega
  have hn : n = a + (j + (n-a-j)) := by omega
  nth_rw 1 [hn]
  rw [raw_add, hx, raw_add]
  exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _

/-- Common factors have indices e+1,…,n−e relative to the unshifted point. -/
def core (x : ℤ) (n e : ℕ) : ℤ := raw (x + e) (n - 2*e)

theorem core_dvd (x : ℤ) {n e : ℕ} (he : 2*e ≤ n) {u : ℤ} (hu : |u| ≤ e) :
    core x n e ∣ raw (x+u) n := by
  rw [abs_le] at hu
  exact raw_subinterval (by omega) (by omega)

theorem core_prod_dvd {ι : Type*} (s : Finset ι) (x : ι → ℤ) (n e : ι → ℕ)
    (he : ∀ i ∈ s, 2*e i ≤ n i) (u : ι → ℤ) (hu : ∀ i ∈ s, |u i| ≤ e i) :
    (∏ i ∈ s, core (x i) (n i) (e i)) ∣ ∏ i ∈ s, raw (x i + u i) (n i) :=
  prod_dvd_prod_of_dvd _ _ (fun i hi => core_dvd _ (he i hi) (hu i hi))

end Signed

section Normalized

/-- Product on (x,x+n] normalized by n!. -/
def binom (x n : ℕ) : ℕ := (x+n).choose n

@[simp] theorem binom_pos (x n : ℕ) : 0 < binom x n := Nat.choose_pos (by omega)

theorem factorial_mul_binom (x n : ℕ) :
    n.factorial * binom x n = (x+1).ascFactorial n :=
  (Nat.ascFactorial_eq_factorial_mul_choose ..).symm

theorem binom_eq_multichoose (R : Type*) [CommRing R] [BinomialRing R] (x n : ℕ) :
    (binom x n : R) = Ring.multichoose ((x : R)+1) n := by
  rw [Ring.multichoose_eq, add_right_comm, add_sub_cancel_right, ← Nat.cast_add,
    Ring.choose_natCast, binom]

theorem binom_concat (x a b : ℕ) :
    binom x (a+b) * (a+b).choose b = binom x a * binom (x+a) b := by
  rw [binom, Nat.choose_mul (show b ≤ a+b by omega)]
  rw [Nat.add_sub_cancel, ← add_assoc, Nat.add_sub_cancel, binom, binom, mul_comm]

private theorem choose_dvd {i j n : ℕ} (hi : i ≤ j) (hj : j ≤ n) :
    j.choose i ∣ n.lcmUpto := by
  apply (Nat.factorization_prime_le_iff_dvd (Nat.choose_pos hi).ne'
    (Nat.lcmUpto_ne_zero n)).mp
  intro p hp
  rw [Nat.factorization_lcmUpto n hp]
  exact Nat.factorization_choose_le_log.trans (Nat.log_mono_right hj)

/-- Any middle interval costs at most two binomial splitting factors. -/
theorem binom_subinterval {x y j n : ℕ} (hleft : x ≤ y) (hright : y + j ≤ x + n) :
    binom y j ∣ n.lcmUpto ^ 2 * binom x n := by
  let a := y-x
  let b := n-a-j
  have ha : x+a = y := Nat.add_sub_of_le hleft
  have hn : a+(j+b) = n := by dsimp [a,b]; omega
  have hsplit : binom y j ∣ binom x n * (n.choose (j+b) * (j+b).choose b) := by
    rw [← hn, ← mul_assoc, binom_concat, ha, mul_assoc, binom_concat]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  rw [mul_comm, sq]
  exact hsplit.trans (mul_dvd_mul_left _ (mul_dvd_mul
    (choose_dvd (by omega) le_rfl) (choose_dvd (by omega) (by omega))))

/-- Numerator of a ratio after removing its gcd. -/
def strip (a b : ℕ) : ℕ := a / a.gcd b

theorem strip_mul (a b : ℕ) : strip a b * a.gcd b = a :=
  Nat.div_mul_cancel (Nat.gcd_dvd_left a b)

theorem strip_pos {a : ℕ} (ha : 0 < a) (b : ℕ) : 0 < strip a b :=
  Nat.pos_of_ne_zero fun h => by simpa [h, ha.ne] using strip_mul a b

theorem strip_dvd (a b : ℕ) : strip a b ∣ a := ⟨_, (strip_mul a b).symm⟩

theorem strip_dvd_of_dvd_mul {a b c : ℕ} (ha : 0 < a) (h : a ∣ b * c) :
    strip a b ∣ c := by
  have hg := Nat.gcd_pos_of_pos_left b ha
  apply (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_left
  apply Nat.dvd_of_mul_dvd_mul_left hg
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left ..), ← mul_assoc,
    Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)]
  exact h

/-- Common integer numerator in the factorial-normalized case. -/
def binomCore (x n h : ℕ) : ℕ := strip (binom (x+h) (n-2*h)) (n.lcmUpto ^ 2)

@[simp] theorem binomCore_pos (x n h : ℕ) : 0 < binomCore x n h :=
  strip_pos (binom_pos ..) _

theorem binomCore_dvd {x X n h : ℕ} (hh : 2*h ≤ n) (hX : X ≤ x+h) (hx : x ≤ X+h) :
    binomCore x n h ∣ binom X n :=
  strip_dvd_of_dvd_mul (binom_pos ..) (binom_subinterval hX (by omega))

/-- The common divisor of m₀, including both raw powers and the scalar
clearing factor on the normalized binomial. -/
theorem binomCore_target {x X n h : ℕ} (hh : 2*h ≤ n) (hX : X ≤ x+h) (hx : x ≤ X+h)
    (d y m B : ℕ) :
    d * (binomCore x n h * y^m) ∣ d * (B * binom X n * y^m) :=
  mul_dvd_mul_left _ (mul_dvd_mul_right (dvd_mul_of_dvd_right (binomCore_dvd hh hX hx) _) _)

/-- The normalized original product divides the shared multiple at
every center with |X−x| ≤ k. -/
theorem normalized_center {x X k : ℕ} (hX : X ≤ x+k) (hx : x ≤ X+k) (hx' : 2*k+1 ≤ X) :
    binom x k ∣ (4*k+1).lcmUpto ^ 2 * binom (X-(2*k+1)) (4*k+1) :=
  binom_subinterval (by omega) (by omega)

theorem normalized_center_both {x X k b z : ℕ} (hX : X ≤ x+k) (hx : x ≤ X+k)
    (hx' : 2*k+1 ≤ X) (h : binom x k ∣ b*z) (B : ℕ) :
    let D := strip (binom x k) b
    let L := (4*k+1).lcmUpto ^ 2
    D ∣ L * (B * binom (X-(2*k+1)) (4*k+1)) ∧ D ∣ L*z := by
  dsimp
  rw [mul_left_comm]
  exact ⟨dvd_mul_of_dvd_right ((strip_dvd ..).trans (normalized_center hX hx hx')) _,
    dvd_mul_of_dvd_right (strip_dvd_of_dvd_mul (binom_pos ..) h) _⟩

end Normalized

end Consecutive.Detect

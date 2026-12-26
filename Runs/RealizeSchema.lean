module

public import Runs.RealizeDigits
public import Runs.WittTarget
public import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# The fixed-length raw coordinates

There are three ordinary coordinates X, Bc and the radix. Each of Y, D,
R, S and every table quotient and remainder has its own digit string.
The same finite type and integer decoding polynomials are used over all rings.
-/

@[expose] public section
noncomputable section

namespace Consecutive.Realize

open Consecutive.WittGrid

abbrev Cell (L J : ℕ) := Fin (L + 1) × Fin (J + 1)

/-- The entries encoded by separate strings of digits. -/
inductive Entry (L J : ℕ)
  | Y | D | R | S
  | rem (i : Cell L J)
  | quo (i : Cell L J)
  deriving DecidableEq, Fintype

variable {L J : ℕ}

/-- The underlying variables before the homogeneous coordinate is adjoined. -/
inductive Slot (len : Entry L J → ℕ)
  | x | unit | radix
  | digit (e : Entry L J) (i : Fin (len e))
  deriving DecidableEq, Fintype

variable {len : Entry L J → ℕ} {R S : Type} [CommRing R] [CommRing S]

/-- The six center variables from the three ordinary slots and the four
distinguished entries. -/
def six (x u : R) (v : Entry L J → R) : Six → R
  | .five (.coord false) => x
  | .five (.coord true) => v .Y
  | .five .common => v .D
  | .five (.aux false) => v .R
  | .five (.aux true) => v .S
  | .unit => u

/-- The decoded value of a single string. -/
def unpack (z : Slot len → R) (e : Entry L J) :=
  read (z .radix) (fun i => z (.digit e i))

def decode (z : Slot len → R) : Six → R := six (z .x) (z .unit) (unpack z)

section Polynomials

open MvPolynomial

def digitPoly (len : Entry L J → ℕ) (e : Entry L J) : MvPolynomial (Slot len) ℤ :=
  Detect.digits .radix (.digit e)

def Q (len : Entry L J → ℕ) : Six → MvPolynomial (Slot len) ℤ :=
  six (X .x) (X .unit) (digitPoly len)

theorem eval_digitPoly (z : Slot len → R) (e : Entry L J) :
    eval₂ (Int.castRingHom R) z (digitPoly len e) = unpack z e :=
  eval_digits z _ _

theorem eval_Q (z : Slot len → R) (j : Six) :
    eval₂ (Int.castRingHom R) z (Q len j) = decode z j := by
  cases j with
  | unit => exact eval₂_X _ _ _
  | five j =>
    cases j with
    | coord i =>
      cases i
      · exact eval₂_X _ _ _
      · exact eval_digitPoly z .Y
    | common => exact eval_digitPoly z .D
    | aux i =>
      cases i
      · exact eval_digitPoly z .R
      · exact eval_digitPoly z .S

end Polynomials

/-- The precise scalar identities on each label. All factorial denominators
are cleared, so they specialize even to rings of positive characteristic. -/
structure Equations (k l b n m B₀ Bx Bθ : ℕ) (w : Six → R) (θ : R)
    (r q : Cell L J → R) (tx : R) (A : Cell L J → R) : Prop where
  centerX : w .unit * B₀ * block (WittGrid.inner k) (w (.five (.coord false))) =
    w (.five .common) * ((4*k+1).factorial * w (.five (.aux false)))
  centerY : w .unit * block (positive l) (w (.five (.coord true))) =
    w (.five .common) * w (.five (.aux true))
  tX : n.factorial * tx =
    B₀ * (ascPochhammer R n).eval (w (.five (.coord false)) + 1)
  blockX : ∀ i : Cell L J, (i.1.val * Bx).factorial * A i =
    (if i.1.val * Bx = 0 then 1 else (B₀ : R)) *
      (ascPochhammer R (i.1.val * Bx)).eval (w (.five (.coord false)))
  table : ∀ i : Cell L J, w (.five .common) ^ b * A i * θ ^ (i.2.val * Bθ) =
    r i + (tx * w (.five (.coord true)) ^ m) * q i

end Consecutive.Realize

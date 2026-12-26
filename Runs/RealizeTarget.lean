module

public import Runs.RealizeMap
public import Runs.ProjBinom

/-!
# Simultaneous integer targets

All translates use a single divisor, radix and center unit. The division
table is the Euclidean division of the scaled blocks by t₀.
-/

@[expose] public section
noncomputable section

namespace Consecutive.Realize

open Consecutive.WittGrid
open Consecutive.Detect
open Consecutive.Ratio (P)

/-- Common parameters of one finite instance. The divisor uses b₀ and
the detector power is b. The factor B₀ clears the helper binomials. -/
structure Params where
  x : ℕ
  y : ℕ
  k : ℕ
  l : ℕ
  b₀ : ℕ
  B₀ : ℕ
  b : ℕ
  n : ℕ
  m : ℕ
  Bx : ℕ
  Bθ : ℕ
  θ : ℕ

/-- Arithmetic hypotheses on the instance. -/
structure Admissible (p : Params) : Prop where
  large : 3 * p.k + 1 ≤ p.x
  divides : binom p.x p.k ∣ p.b₀ * P p.y p.l
  y : 0 < p.y
  n : 0 < p.n
  clearing : 0 < p.B₀
  radix : 0 < p.θ

variable {L J : ℕ} {len : Entry L J → ℕ} {p : Params} {u : ℤ}

namespace Params

variable (p : Params)

def X₀ (u : ℤ) := ((p.x : ℤ) + u).toNat

def D := centerDiv p.x p.k p.b₀

def centers (u : ℤ) := center p.x p.y p.k p.l p.b₀ p.B₀ (p.X₀ u)

def tx (u : ℤ) := p.B₀ * binom (p.X₀ u) p.n

def t₀ (u : ℤ) := p.tx u * p.y ^ p.m

def part (u : ℤ) (i : Cell L J) :=
  if i.1.val * p.Bx = 0 then 1 else p.B₀ * binom (p.X₀ u - 1) (i.1.val * p.Bx)

def dividend (u : ℤ) (i : Cell L J) :=
  p.D ^ p.b * binomEntry p.B₀ p.Bx p.Bθ (p.X₀ u) p.θ i

def entries (u : ℤ) : Entry L J → ℕ
  | .Y => p.y
  | .D => p.D
  | .R => p.centers u (.five (.aux false))
  | .S => p.centers u (.five (.aux true))
  | .rem i => p.dividend u i % p.t₀ u
  | .quo i => p.dividend u i / p.t₀ u

theorem D_pos : 0 < p.D := strip_pos (binom_pos _ _) _

theorem table (u : ℤ) (i : Cell L J) :
    p.D ^ p.b * p.part u i * p.θ ^ (i.2.val * p.Bθ) =
      p.entries u (.rem i) + p.t₀ u * p.entries u (.quo i) := by
  rw [entries, entries, Nat.mod_add_div, mul_assoc]
  rfl

end Params

namespace Admissible

theorem offset_bounds (h : Admissible p) (hu : |u| ≤ (p.k : ℤ)) :
    p.X₀ u ≤ p.x + p.k ∧ p.x ≤ p.X₀ u + p.k ∧
    2 * p.k + 1 ≤ p.X₀ u ∧ (p.X₀ u : ℤ) = p.x + u := by
  have hl := h.large
  rw [abs_le] at hu
  unfold Params.X₀
  omega

theorem t₀_pos (h : Admissible p) (u : ℤ) : 0 < p.t₀ u :=
  Nat.mul_pos (Nat.mul_pos h.clearing (binom_pos _ _)) (Nat.pow_pos h.y)

theorem rem_lt (h : Admissible p) (u : ℤ) (i : Cell L J) :
    p.entries u (.rem i) < p.t₀ u := Nat.mod_lt _ (h.t₀_pos u)

theorem center (h : Admissible p) (hu : |u| ≤ (p.k : ℤ)) :
    p.D * p.entries u (.R (L := L) (J := J)) =
      centerUnit p.k * (p.B₀ * binom (p.X₀ u - (2*p.k+1)) (4*p.k+1)) ∧
    p.D * p.entries u (.S (L := L) (J := J)) = centerUnit p.k * P p.y p.l := by
  obtain ⟨h₁, h₂, h₃, _⟩ := h.offset_bounds hu
  exact center_eqs h₁ h₂ h₃ h.divides _


theorem int_normal (n B x : ℕ) :
    (n.factorial : ℤ) * ↑(B * binom x n) =
      (B : ℤ) * (ascPochhammer ℤ n).eval ((x : ℤ) + 1) := by
  rw [← Nat.cast_add_one, ascPochhammer_nat_eq_natCast_ascFactorial, ← factorial_mul_binom,
    Nat.cast_mul, Nat.cast_mul, mul_left_comm]

theorem equations (h : Admissible p) (hu : |u| ≤ (p.k : ℤ)) :
    Equations p.k p.l p.b p.n p.m p.B₀ p.Bx p.Bθ
      (fun j => (p.centers u j : ℤ)) (p.θ : ℤ)
      (fun i : Cell L J => ↑(p.entries u (.rem i))) (fun i => ↑(p.entries u (.quo i)))
      (p.tx u : ℤ) (fun i => ↑(p.part u i)) := by
  obtain ⟨h₁, h₂, h₃, _⟩ := h.offset_bounds hu
  obtain ⟨hR, hS⟩ := center_eqs h₁ h₂ h₃ h.divides p.B₀
  constructor
  · unfold Params.centers
    rw [center_unit, center_X, center_common, inner_cast ℤ h₃,
      mul_left_comm (↑(centerDiv p.x p.k p.b₀) : ℤ), ← Nat.cast_mul (centerDiv p.x p.k p.b₀),
      hR, Nat.cast_mul, Nat.cast_mul]
    ring
  · unfold Params.centers
    rw [center_unit, center_Y, center_common, positive_cast, ← Nat.cast_mul, ← Nat.cast_mul, hS]
  · exact int_normal _ _ _
  · intro i
    unfold Params.centers Params.part
    rw [center_X]
    by_cases hz : i.1.val * p.Bx = 0
    · simp [hz]
    rw [ite_eq_right hz, ite_eq_right hz, int_normal,
      ← Nat.cast_add_one, Nat.sub_add_cancel (by omega : 1 ≤ p.X₀ u)]
  · intro i
    have ht := congrArg (Nat.cast : ℕ → ℤ) (p.table u i)
    rw [Params.t₀] at ht
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add] at ht
    exact ht

end Admissible


/-- The digit realization of one target. The arithmetic values are fixed
even though the digit strings can be chosen independently. -/
structure Target (p : Params) (u : ℤ) (z : Slot len → ℤ) : Prop where
  x : z .x = p.X₀ u
  unit : z .unit = centerUnit p.k
  radix : z .radix = p.θ
  values : ∀ e, unpack z e = p.entries u e
  small : ∀ e i, (z (.digit e i)).natAbs < p.θ

theorem exists_target (hθ : 0 < p.θ) (hs : ∀ e, p.entries u e < p.θ ^ len e) :
    ∃ z : Slot len → ℤ, Target p u z := by
  have hd (e : Entry L J) : ∃ w : Fin (len e) → ℤ, read (p.θ : ℤ) w = (p.entries u e : ℤ) ∧
      ∀ i, (w i).natAbs < p.θ := by
    apply exists_digits hθ
    rw [Int.natAbs_natCast]
    exact hs e
  choose w hw hb using hd
  exact ⟨pack (p.X₀ u : ℤ) (centerUnit p.k : ℤ) p.θ w, rfl, rfl, rfl, hw, hb⟩

namespace Target

variable {z : Slot len → ℤ}

theorem decode_eq (h : Target p u z) :
    decode z = fun i => (p.centers u i : ℤ) := by
  rw [decode, h.x, h.unit, funext h.values]
  funext i
  cases i with
  | unit => rfl
  | five i =>
    cases i with
    | coord j => cases j <;> rfl
    | common => rfl
    | aux j => cases j <;> rfl

theorem encoded (h : Target p u z) (hp : Admissible p) (hu : |u| ≤ (p.k : ℤ)) :
    Encoded p.k p.l p.b p.n p.m p.B₀ p.Bx p.Bθ z := by
  unfold Encoded
  rw [h.decode_eq, h.radix, funext h.values]
  exact ⟨_, _, hp.equations hu⟩

theorem x_eq (h : Target p u z) (hp : Admissible p) (hu : |u| ≤ (p.k : ℤ)) :
    z .x = p.x + u :=
  h.x.trans (hp.offset_bounds hu).2.2.2

theorem unit_pos (h : Target p u z) : 0 < z .unit := by
  rw [h.unit]
  exact_mod_cast Nat.pow_pos (Nat.lcmUpto_pos (4 * p.k + 1)) (n := 2)

theorem unit_ne_zero (h : Target p u z) {K : Type} [Field K] {q : ℕ} [CharP K q]
    (hq : centerUnit p.k < q) : (z .unit : K) ≠ 0 := by
  rw [h.unit, Int.cast_natCast, Ne, CharP.cast_eq_zero_iff]
  exact fun hd => hq.not_ge (Nat.le_of_dvd (Nat.pow_pos (Nat.lcmUpto_pos _)) hd)

end Target

end Consecutive.Realize

module

public import Runs.FlatPrime

@[expose] public section

/-!
# Uniform degree and coefficient bounds

When the equation and the two translates fit a common bound B, the mass of
the flattening polynomial is at most B^C (1 + mass A), where C depends only
on the jet order. No power larger than one is taken of the input mass.
-/

noncomputable section

open Polynomial

namespace Consecutive.Flat

/-- Coefficient of the input degree in the final degree bound. -/
def degreeCost (s : ℕ) := 1 + (s + 1) * (2 * s)

/-- Exponent for all first-point corrections together. -/
def firstCost (s : ℕ) := (5 * (2 * s) + degreeCost s + 1) * (s + 1)

/-- Exponent including the translate, proxy and small scale. -/
def totalCost (s : ℕ) := (10 * s + 1) + (degreeCost s + firstCost s + 2 * s)

theorem degreeBound_le {F : ℤ[X]} {a d : ℕ} (s : ℕ)
    (hF : F.natDegree ≤ d) (ha : a ≤ d) : degreeBound F s a ≤ degreeCost s * d := by
  unfold degreeCost degreeBound stepDegree
  rw [add_mul 1, one_mul, mul_assoc (s + 1)]
  exact Nat.add_le_add ha (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hF))

theorem twoDegree_le {F : ℤ[X]} {a d : ℕ} (s : ℕ)
    (hd : 1 ≤ d) (hF : F.natDegree ≤ d) (ha : a ≤ d) :
    twoDegree F s a ≤ degreeCost s * d := by
  refine max_le (degreeBound_le s hF ha) ?_
  calc
    _ ≤ s * d + s * d := Nat.add_le_add (Nat.mul_le_mul_left _ hF) (Nat.le_mul_of_pos_right s hd)
    _ = 2 * s * d := by rw [mul_assoc, two_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ ((Nat.le_mul_of_pos_left _ (Nat.succ_pos s)).trans
      (Nat.le_add_left _ _))

section PowerBounds

variable {B x y a b d : ℕ}

private theorem prod_le (hx : x ≤ B ^ a) (hy : y ≤ B ^ b) : x * y ≤ B ^ (a + b) := by
  rw [pow_add]
  exact Nat.mul_le_mul hx hy

private theorem power_le (hx : x ≤ B ^ a) (n : ℕ) : x ^ n ≤ B ^ (a * n) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left hx n

private theorem sum_le (hB : 2 ≤ B) (hx : x ≤ B ^ a) (hy : y ≤ B ^ a) :
    x + y ≤ B ^ (a + 1) := by
  rw [pow_succ']
  exact (Nat.add_le_add hx hy).trans ((two_mul _).symm.le.trans (Nat.mul_le_mul_right _ hB))

private theorem succ_le (hB : 2 ≤ B) (hx : x ≤ B ^ a) : 1 + x ≤ B ^ (a + 1) :=
  sum_le hB (show 0 < B ^ a from pow_pos (by omega) _) hx

private theorem power_le_of_degree (hx : 0 < x) (hd : b ≤ a * d) (h : x ^ d ≤ B) :
    x ^ b ≤ B ^ a := by
  refine (Nat.pow_le_pow_right hx hd).trans ?_
  rw [Nat.mul_comm, pow_mul]
  exact Nat.pow_le_pow_left h a

private theorem scale_le {s : ℕ} (hB : 2 ≤ B) (hx : x ≤ B ^ 2) :
    x ^ (2 * s - 1) + x ^ s * (1 + 2 * x) ^ (2 * s - 1) ≤ B ^ (10 * s + 1) := by
  have hB' : 0 < B := by omega
  have h₂ : 2 ≤ B ^ 1 := by rwa [pow_one]
  have hx' : 1 + 2 * x ≤ B ^ 4 := succ_le hB (prod_le h₂ hx)
  apply sum_le hB
  · exact (power_le hx _).trans (Nat.pow_le_pow_right hB' (by omega))
  · exact (prod_le (power_le hx _) (power_le hx' _)).trans
      (Nat.pow_le_pow_right hB' (by omega))

end PowerBounds

theorem firstCost_le {F : ℤ[X]} {d a B s : ℕ} (hF : F.natDegree ≤ d) (ha : a ≤ d)
    (hB : 2 ≤ B) (hs : s + 1 ≤ B) (h₂ : 2 ^ d ≤ B) (hM : mass F ≤ B) :
    (1 + blockCost F s (degreeBound F s a)) ^ (s + 1) ≤ B ^ firstCost s := by
  have hpow : 2 ^ F.natDegree ≤ B ^ 1 := by
    rw [pow_one]
    exact (Nat.pow_le_pow_right (by decide) hF).trans h₂
  have hx : mass F ≤ B ^ 1 := by rwa [pow_one]
  have hf : factorMass F ≤ B ^ 4 := succ_le hB (prod_le hpow (prod_le hpow hx))
  have hs' : s + 1 ≤ B ^ 1 := by rwa [pow_one]
  have hbase : (s + 1) * factorMass F ≤ B ^ 5 := prod_le hs' hf
  have hdeg := power_le_of_degree (by decide) (degreeBound_le s hF ha) h₂
  exact power_le (succ_le hB (prod_le (power_le hbase (2 * s)) hdeg)) (s + 1)

/-- A single bound fits all inputs of degree ≤ d. The coefficient of
log(1 + mass A) in the associated logarithmic estimate is exactly one. -/
theorem twoMass_le {F A : ℤ[X]} {r t y : ℤ} {d B s : ℕ}
    (hF : F.natDegree ≤ d) (hA : A.natDegree ≤ d)
    (hB : 2 ≤ B) (hs : s + 1 ≤ B) (h₂ : 2 ^ d ≤ B) (hM : mass F ≤ B)
    (hr : (1 + r.natAbs) ^ d ≤ B)
    (ht : t.natAbs ≤ B ^ (2 * s)) (hy : y.natAbs ≤ B ^ (2 * s)) :
    twoMass F r y s A.natDegree (t.natAbs * mass A) ≤ B ^ totalCost s * (1 + mass A) := by
  have hr' : (1 + r.natAbs) ^ F.natDegree ≤ B ^ 1 := by
    rw [pow_one]
    exact (Nat.pow_le_pow_right (by omega) hF).trans hr
  have hshift : shiftMass F r ≤ B ^ 2 :=
    prod_le hr' (show mass F ≤ B ^ 1 by rwa [pow_one])
  have hscale := scale_le (s := s) hB hshift
  have hblock := firstCost_le hF hA hB hs h₂ hM
  have hrD := power_le_of_degree (by omega) (degreeBound_le s hF hA) hr
  have hcoef := prod_le (prod_le hrD hblock) ht
  have hy' : y.natAbs ≤ B ^ (degreeCost s + firstCost s + 2 * s) :=
    hy.trans (Nat.pow_le_pow_right (by omega) (by omega))
  unfold totalCost
  rw [pow_add, mul_assoc]
  apply Nat.mul_le_mul hscale
  unfold massBound
  rw [← mul_assoc, ← mul_assoc,
    mul_add, mul_one, add_comm _ y.natAbs]
  exact Nat.add_le_add hy' (Nat.mul_le_mul_right _ hcoef)


/-- Exponent for the multiplier including the factorial scale. -/
def multiplierCost (s : ℕ) := 2 * (2 * s - 1) + s * (s - 1)

section Group

variable {F : ℤ[X]} {ℓ s d k : ℕ} {α : ZMod (ℓ ^ (2 * s))} {r t : ℤ}

private theorem center_bound (h : Normalized F ℓ s α r t) (hd : 1 ≤ d) (hk : 2 ≤ k) :
    ℓ ≤ ℓ ^ (k * d) ∧ (1 + r.natAbs) ^ d ≤ ℓ ^ (k * d) := by
  have hp : 1 ≤ k * d := Nat.mul_pos (by omega) hd
  have he : (ℓ : ℤ) ^ 2 = (↑(ℓ ^ 2) : ℤ) := by rw [Nat.cast_pow]
  obtain ⟨h₀, h₁⟩ := h.center
  rw [he] at h₁
  constructor
  · exact (pow_one ℓ).symm.le.trans (Nat.pow_le_pow_right h.prime.pos hp)
  · have hr : 1 + r.natAbs ≤ ℓ ^ 2 := by omega
    rw [pow_mul]
    exact Nat.pow_le_pow_left (hr.trans (Nat.pow_le_pow_right h.prime.pos hk)) _

/-- Uniform archimedean cost of the projective multiplier. -/
theorem Normalized.multiplier_le (h : Normalized F ℓ s α r t)
    (hd : 1 ≤ d) (hk : 2 ≤ k) (hF : F.natDegree ≤ d) (hM : mass F ≤ ℓ ^ (k * d)) :
    multiplier F r ℓ s ≤ ℓ ^ (k * d * multiplierCost s) := by
  obtain ⟨hℓ, hr⟩ := center_bound h hd hk
  have hb : (1 + r.natAbs) ^ F.natDegree ≤ ℓ ^ (k * d) :=
    (Nat.pow_le_pow_right (by omega) hF).trans hr
  have hshift : shiftMass F r ≤ (ℓ ^ (k * d)) ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul hb hM
  have hc := (Nat.factorial_le_pow s).trans (Nat.pow_le_pow_left (h.large.le.trans hℓ) s)
  rw [pow_mul]
  exact prod_le (h.denominator_le.trans (power_le hshift _)) (power_le hc _)

/-- One common coefficient and degree estimate for every raw label A. -/
theorem Normalized.flatten_bound (h : Normalized F ℓ s α r t)
    (hd : 1 ≤ d) (hk : 2 ≤ k) (hF : F.natDegree ≤ d) (hM : mass F ≤ ℓ ^ (k * d))
    {A : ℤ[X]} (hA : A.natDegree ≤ d) :
    ∃ (y : ℤ) (G : ℤ[X]),
      0 ≤ y ∧ y < (ℓ : ℤ) ^ (2 * s) ∧
      atRoot F.derivative α ^ (2 * s) * atRoot (C t * A) α = (y : ZMod (ℓ ^ (2 * s))) ∧
      (multiplier F r ℓ s : ZMod (ℓ ^ (2 * s))) * y = atRoot A α ∧
      TwoPoint F (C t * A) G r y s (denominator F r ℓ s) ∧
      G.natDegree ≤ degreeCost s * d ∧
      mass G ≤ ℓ ^ (k * d * totalCost s) * (1 + mass A) := by
  obtain ⟨y, G, hy, hy', hz, hz', hG, hGd, hGM⟩ := h.flatten A
  refine ⟨y, G, hy, hy', hz, hz', hG, hGd.trans (twoDegree_le s hd hF hA), hGM.trans ?_⟩
  obtain ⟨hℓ, hr⟩ := center_bound h hd hk
  have hB : 2 ≤ ℓ ^ (k * d) := h.prime.two_le.trans hℓ
  have h₂ : 2 ^ d ≤ ℓ ^ (k * d) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (h.prime.two_le.trans ((pow_one ℓ).symm.le.trans
      (Nat.pow_le_pow_right h.prime.pos (by omega)))) _
  have he : (ℓ : ℤ) ^ (2 * s) = (↑(ℓ ^ (2 * s)) : ℤ) := by rw [Nat.cast_pow]
  obtain ⟨ht, ht'⟩ := h.scale
  rw [he] at ht' hy'
  have htB := Nat.pow_le_pow_left hℓ (2 * s)
  rw [pow_mul]
  exact twoMass_le hF hA hB (h.large.trans_le hℓ) h₂ hM hr
    ((show t.natAbs ≤ ℓ ^ (2 * s) by omega).trans htB)
    ((show y.natAbs ≤ ℓ ^ (2 * s) by omega).trans htB)

end Group

end Consecutive.Flat

module

public import Runs.RealizeLift

@[expose] public section

/-!
# Exact helper equations at every root of the fibre

The residue choice at one prime is independent of these identities. Working
with the numerator after monic division avoids any division at the other
primes.
-/

noncomputable section

namespace Consecutive.Realize

open Polynomial
open Consecutive.WittGrid
open Consecutive.Fibre
open Consecutive.Flat (atRoot)

variable {L J ℓ s d N : ℕ} {a u : ℤ} {p : Params} {B : ℝ} {R : Type} [CommRing R]

def specialize (α : R) : ℤ[X] →+* R := eval₂RingHom (Int.castRingHom R) α

theorem specialize_eq (α : R) (Q : ℤ[X]) : specialize α Q = atRoot Q α := by
  rw [atRoot, eval_map]
  rfl

theorem specialize_nat (α : R) (n : ℕ) : specialize α (C (n : ℤ)) = n := by
  rw [specialize, coe_eval₂RingHom, eval₂_C, map_natCast]

theorem specialize_shift (α : R) (x : ℤ) : specialize α (X + C x) = α + x := by
  rw [specialize, coe_eval₂RingHom, eval₂_add, eval₂_X, eval₂_C]
  rfl

theorem specialize_rep {m : ℕ} {v : ℤ} {Q : ℤ[X]} {α : R}
    (hd : 0 < d) (hQ : Representative ℓ (2*s) d N m p.x a v B Q)
    (hα : atRoot (fibrePolynomial ℤ d a) α = 0) :
    (m.factorial : R) * specialize α Q =
      (normalizingFactor d N m : R) * (ascPochhammer R m).eval (α + (v : R)) := by
  have hn := Polynomial.dvd_modByMonic_sub (numerator d N m v) (fibrePolynomial ℤ d a)
  rw [numerator_modByMonic hd hQ.remainder] at hn
  have he := map_dvd (specialize α) hn
  rw [specialize_eq α (fibrePolynomial ℤ d a), hα, zero_dvd_iff, map_sub, sub_eq_zero,
    map_mul, specialize_nat, numerator, map_mul, specialize_nat] at he
  rw [he, rising, specialize, coe_eval₂RingHom, eval₂_comp, eval₂_add,
    eval₂_X, eval₂_C, ← eval_map, ascPochhammer_map]
  rfl

theorem rising_product (α : R) (n : ℕ) :
    (ascPochhammer R n).eval α = ∏ i ∈ Finset.range n, (α + i) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.prod_range_succ, ascPochhammer_succ_eval, ih]

theorem inner_rising (α : R) (k : ℕ) :
    block (WittGrid.inner k) α = (ascPochhammer R (4*k+1)).eval (α - 2 * k) := by
  let f (j : ℕ) := (j : ℤ) - 2 * k
  have hf : Function.Injective f := fun i j he => by unfold f at he; omega
  have he : WittGrid.inner k = (Finset.range (4*k+1)).image f := by
    ext j
    simp only [WittGrid.inner, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · intro h
      exact ⟨(j + 2 * k).toNat, by omega, by unfold f; omega⟩
    · rintro ⟨i, hi, rfl⟩
      unfold f
      omega
  rw [block, he, Finset.prod_image hf.injOn, rising_product]
  apply Finset.prod_congr rfl
  intro i _
  unfold f
  push_cast
  ring


/-- All scalar identities use the same specialization. The coefficients
of the exact equations are integral in every characteristic. -/
theorem Lift.equations (h : Lift p u a ℓ s d N L J B) {α : R}
    (hα : atRoot (fibrePolynomial ℤ d a) α = 0) :
    Equations p.k p.l p.b p.n p.m p.B₀ p.Bx p.Bθ
      (six (α + u) (p.unitLift (ℓ ^ (2*s)) : R) (specialize α ∘ h.entries))
      (p.radixLift (ℓ ^ (2*s)) : R)
      (fun i => specialize α (h.entries (.rem i))) (fun i => specialize α (h.entries (.quo i)))
      (specialize α h.lead) (fun i => specialize α (h.rows i)) := by
  let M := ℓ ^ (2 * s)
  constructor
  · have hc := specialize_rep (p := p) h.degree h.large_spec hα
    rw [normalizingFactor, ite_eq_right (by omega : 4*p.k+1 ≠ 0), ← h.clearing,
      Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat, ← add_sub_assoc] at hc
    change (p.unitLift M : R) * p.B₀ * block (WittGrid.inner p.k) (α + u) =
      specialize α (h.entries .D) * ((4*p.k+1).factorial * specialize α (h.entries .R))
    rw [inner_rising, mul_assoc, ← hc, entries, specialize_nat, entries, map_mul, specialize_nat,
      Params.unitLift, Nat.cast_mul]
    ring
  · change (p.unitLift M : R) * block (positive p.l) (specialize α (h.entries .Y)) =
      specialize α (h.entries .D) * specialize α (h.entries .S)
    rw [entries, specialize_nat, positive_cast, entries, specialize_nat, entries, specialize_nat,
      Params.unitLift, Params.sLift, Nat.cast_mul, Nat.cast_mul]
    unfold M
    ring
  · have ht := specialize_rep (p := p) h.degree h.lead_spec hα
    rw [normalizingFactor, ite_eq_right h.valid.n.ne', ← h.clearing,
      Int.cast_add, Int.cast_one, ← add_assoc] at ht
    exact ht
  · intro i
    have hr := specialize_rep (p := p) h.degree (h.rows_spec i) hα
    rw [normalizingFactor, ← h.clearing, apply_ite (Nat.cast : ℕ → R), Nat.cast_one] at hr
    exact hr
  · intro i
    change specialize α (h.entries .D) ^ p.b * specialize α (h.rows i) *
        (p.radixLift M : R) ^ (i.2.val * p.Bθ) =
      specialize α (h.entries (.rem i)) +
        (specialize α h.lead * specialize α (h.entries .Y) ^ p.m) *
          specialize α (h.entries (.quo i))
    simp only [entries]
    rw [map_sub, map_mul, map_mul]
    simp only [specialize_nat]
    unfold M
    simp only [Nat.cast_mul, Nat.cast_pow]
    ring

end Consecutive.Realize

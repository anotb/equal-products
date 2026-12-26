module

public import Runs.WittPrice
public import Runs.WittJetRing

/-!
# Comparing the numerator with the local inverse

Reduction modulo the jet ideal turns the local polynomial into an
exact inverse. Teichmüller multiplication is diagonal in the slots.
Its order on a monomial equals s times the quotient weight.
-/

@[expose] public section
noncomputable section

namespace Consecutive.WittGrid.Clearing

open MvPolynomial OAI.NumberTheory.ABC.Witt
open Five Six

variable {p s m b C : ℕ} [Fact p.Prime] [NeZero s]
  {R K : Type} [CommRing R] [Field K] [CharP K p]

theorem adj_image (q : WP Six s K →+* R) (A : W p s (WP Six s K))
    (hA : W.map q (wx unit) * W.map q A = 1) :
    W.map q (adj (wx unit)) =
      W.teich (q (X (unit,0)) ^ s) * W.map q A := by
  have h := congrArg (W.map q) (adj_mul (wx (p:=p) (s:=s) (R:=K) unit))
  rw [map_mul, base_wx, map_pow, W.map_teich, ← map_pow] at h
  rw [← h, mul_assoc, hA, mul_one]

theorem slot_image (q : WP Six s K →+* R) (A : W p s (WP Six s K))
    (hA : W.map q (wx unit) * W.map q A = 1)
    (κ : Bool → W p s K) (i : Five × Fin s) :
    q ((replace κ (adj (wx unit)) i.1).slot i.2) =
      (q (X (unit,0)) ^ s)^fee p i * q ((replace κ A i.1).slot i.2) := by
  rcases i with ⟨i,j⟩
  cases i with
  | coord _ | common => simp [replace,fee]
  | aux i =>
    simp only [replace,fee, ← W.slot_map, map_mul, adj_image q A hA,
      mul_assoc, W.slot_teich_mul]

theorem monomial_image (q : WP Six s K →+* R) (A : W p s (WP Six s K))
    (hA : W.map q (wx unit) * W.map q A = 1)
    (κ : Bool → W p s K) (e : Five × Fin s →₀ ℕ) (c : K) :
    q (waeval (replace κ (adj (wx unit))) (monomial e c)) =
      q (X (unit,0)) ^ (s * cost p e) * q (waeval (replace κ A) (monomial e c)) := by
  rw [waeval_monomial, waeval_monomial, map_mul, map_mul]
  simp only [Finsupp.prod, map_prod, map_pow, slot_image q A hA, mul_pow,
    Finset.prod_mul_distrib]
  have hpow : (∏ i ∈ e.support, ((q (X (unit,0)) ^ s)^fee p i) ^ e i) =
      q (X (unit,0)) ^ (s * cost p e) := by
    rw [pow_mul]
    simp only [cost, Finsupp.weight_apply, Finsupp.sum, Finset.prod_pow_eq_pow_sum,
      smul_eq_mul, ← pow_mul, mul_comm]
    rw [Finset.mul_sum]
    simp only [mul_assoc]
  rw [hpow, mul_left_comm]

variable {H T : Finset ℤ} {lx ly : ℝ} {g : WP Bool (m+1) K} {L : WP Five (m+1) K}

theorem numerator_image (h : Centered (p:=p) b C lx ly H T g L)
    (q : WP Six (m+1) K →+* R) (A : W p (m+1) (WP Six (m+1) K))
    (hA : W.map q (wx unit) * W.map q A = 1) (κ : Bool → W p (m+1) K) :
    q (numerator C κ L) = q (X (unit,0) ^ (denExp m C * p^m) *
      waeval (replace κ A) L) := by
  rw [numerator, map_sum, map_mul]
  conv_rhs =>
    rhs
    rw [L.as_sum, map_sum, map_sum]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [map_mul, monomial_image q A hA, map_pow, map_pow,
    ← mul_assoc, ← pow_add, Nat.sub_add_cancel (affordable h e he)]

end Consecutive.WittGrid.Clearing

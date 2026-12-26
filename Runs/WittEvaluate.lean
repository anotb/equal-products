module

public import Runs.WittBinomial

/-!
# Target values at the certificate prime

One threshold suffices simultaneously for every target in the full
interval of subscripts. It avoids the core, the common unit, and all
normalizing factorials.
-/

@[expose] public section
noncomputable section

namespace Consecutive.WittGrid
open MvPolynomial OAI.NumberTheory.ABC.Witt Consecutive.Elim
open Five Six Consecutive.Detect Consecutive.Ratio
open scoped Polynomial

variable {p m k l x y b a n B : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]

theorem nonzero_dvd_factorial (K : Type) [Field K] [CharP K p]
    {j d : ℕ} (hd : d ∣ j.factorial) (hp : j < p) : (d : K) ≠ 0 := by
  intro h
  obtain ⟨c,hc⟩ := hd
  apply factorial_nonzero K hp
  rw [hc,Nat.cast_mul,h,zero_mul]

theorem binom_ne (K : Type) [Field K] [CharP K p] (hp : x+n < p) : (binom x n : K) ≠ 0 :=
  nonzero_dvd_factorial K ((Chebyshev.choose_dvd_lcmUpto (by omega : n ≤ x+n)).trans
    (Nat.lcmUpto_dvd_factorial _)) hp

theorem div_ne (K : Type) [Field K] [CharP K p] (b : ℕ) (hp : x+k < p) :
    (centerDiv x k b : K) ≠ 0 :=
  nonzero_dvd_factorial K ((strip_dvd ..).trans
    ((Chebyshev.choose_dvd_lcmUpto (by omega : k ≤ x+k)).trans (Nat.lcmUpto_dvd_factorial _))) hp

theorem unit_ne (K : Type) [Field K] [CharP K p] (hp : 4*k+1 < p) : (centerUnit k : K) ≠ 0 := by
  rw [centerUnit,Nat.cast_pow]
  exact pow_ne_zero _ (nonzero_dvd_factorial K (Nat.lcmUpto_dvd_factorial _) hp)

theorem target_base_pow (k m l x y b B : ℕ) (u : ℤ) (j : Six) :
    waeval (target p m K x y k l b B u) (X (j,0) ^ (p^m) : WP Six (m+1) K) =
      (center x y k l b B ((x:ℤ)+u).toNat j : K) := by
  rw [map_pow,waeval_X,← W.base_apply,target,map_natCast]
  exact map_natCast (iterateFrobenius K p m) _

theorem target_power (k m l x y b B : ℕ) (u : ℤ) (j : Six) (a : ℕ) :
    waeval (target p m K x y k l b B u) (X (j,0) ^ (a*p^m) : WP Six (m+1) K) =
      (center x y k l b B ((x:ℤ)+u).toNat j : K)^a := by
  rw [mul_comm a,pow_mul,map_pow,target_base_pow]

theorem target_var (k m l x y b B : ℕ) (u : ℤ) (j : Bool) :
    waeval (target p m K x y k l b B u) (onSix p (toBases p m (X j : MvPolynomial Bool K))) =
      (center x y k l b B ((x:ℤ)+u).toNat (five (coord j)) : K) := by
  rw [toBases_X,map_pow,onSix,waeval_X,slot_wx,target_base_pow]

theorem target_poly (k m l x y b B : ℕ) (u : ℤ) (t : K[X]) :
    waeval (target p m K x y k l b B u) (onSix p (toBases p m (atX t))) =
      t.eval (((x:ℤ)+u).toNat : K) := by
  rw [atX,← Polynomial.aeval_algHom_apply,← Polynomial.aeval_algHom_apply,
    ← Polynomial.aeval_algHom_apply,target_var,center_X,Polynomial.coe_aeval_eq_eval]

theorem target_leading (k m l x y b B a : ℕ) (u : ℤ) (hn : n < p) (hn' : 0 < n) :
    waeval (target p m K x y k l b B u)
      (onSix p (toBases p m (atX (scaledT K B n) * X true ^ a))) =
      B * (binom ((x:ℤ)+u).toNat n : K) * (y : K)^a := by
  rw [map_mul,map_mul,map_mul,target_poly,scaledT_eval K _ _ hn hn',
    map_pow,map_pow,map_pow,target_var,center_Y]

/-- Nonvanishing of the unit power J and the product d t₀. -/
theorem target_nonvanishing {u : ℤ} (hu : u ≤ k) (hx : 3*k+1 ≤ x) (hy : 0 < y)
    (hB : 0 < B) (hn : 0 < n) (hp : x+k+n < p) (hpy : y < p) (hpB : B < p)
    (l m b a w d : ℕ) :
    waeval (target p m K x y k l b B u)
      (X (unit,0) ^ (w*p^m) : WP Six (m+1) K) ≠ 0 ∧
    waeval (target p m K x y k l b B u)
      (X (five common,0) ^ (d*p^m) *
       onSix p (toBases p m (atX (scaledT K B n) * X true ^ a))) ≠ 0 := by
  have huv : (centerUnit k : K) ≠ 0 := unit_ne K (by omega : 4*k+1 < p)
  have hd : (centerDiv x k b : K) ≠ 0 := div_ne K b (by omega : x+k < p)
  have ht : (binom ((x:ℤ)+u).toNat n : K) ≠ 0 :=
    binom_ne K (by omega : ((x:ℤ)+u).toNat + n < p)
  have hB' : (B : K) ≠ 0 := nonzero_dvd_factorial K (Nat.dvd_factorial hB le_rfl) hpB
  have hy' : (y : K) ≠ 0 := nonzero_dvd_factorial K (Nat.dvd_factorial hy le_rfl) hpy
  rw [target_power,center_unit,map_mul,target_power,center_common,
    target_leading _ _ _ _ _ _ _ _ _ (by omega : n < p) hn]
  exact ⟨pow_ne_zero _ huv, mul_ne_zero (pow_ne_zero _ hd)
    (mul_ne_zero (mul_ne_zero hB' ht) (pow_ne_zero _ hy'))⟩

end Consecutive.WittGrid

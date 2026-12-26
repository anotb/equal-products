module

public import Runs.RatioFrequency

/-! # Polynomial endpoints from the reciprocal exponential sum estimate

Only a one-sided prime divisor is needed. In particular, a prime
dividing an entry to a higher power poses no exception. -/

@[expose] public section

namespace Consecutive.Ratio

open Filter Finset Real Consecutive.Endpoint

variable {a b p k x y l : ℕ}

theorem lower_block_hit (hp : 0 < p) (hpk : p ≤ 16*k)
    (hx : 15/16 < Int.fract ((x:ℝ)/p)) : p ∣ P x k := by
  rw [Int.fract_div_natCast_eq_div_natCast_mod] at hx
  have h₁ := (div_lt_div_iff₀ (by norm_num : (0:ℝ) < 16) (Nat.cast_pos.mpr hp)).mp hx
  have hx' : 15*p < (x % p)*16 := by exact_mod_cast h₁
  have hr := Nat.mod_lt x hp
  have hmem : p - x%p ∈ Icc 1 k := mem_Icc.mpr ⟨by omega,by omega⟩
  have hd : p ∣ x + (p - x%p) := by
    rw [Nat.dvd_iff_mod_eq_zero, ← Nat.mod_add_mod, Nat.add_sub_of_le hr.le,Nat.mod_self]
  exact hd.trans (dvd_prod_of_mem (fun i => x + i) hmem)

theorem upper_block_miss (hp : p.Prime) (hkp : 4*k < p) (hlk : l ≤ k)
    (hy : Int.fract ((y:ℝ)/p) < 3/4) : ¬ p ∣ P y l := by
  rw [Int.fract_div_natCast_eq_div_natCast_mod] at hy
  have h₁ := (div_lt_div_iff₀ (Nat.cast_pos.mpr hp.pos) (by norm_num : (0:ℝ) < 4)).mp hy
  have hy' : (y % p)*4 < 3*p := by exact_mod_cast h₁
  intro hd
  rw [P,hp.prime.dvd_finsetProd_iff] at hd
  obtain ⟨j,hj,h⟩ := hd
  obtain ⟨hj₁,hj₂⟩ := mem_Icc.mp hj
  rw [Nat.dvd_iff_mod_eq_zero, ← Nat.mod_add_mod, Nat.mod_eq_of_lt
    (show y%p+j < p by omega)] at h
  omega

theorem eventually_no_low (law : MangoldtLaw) (ha : 0 < a) (hb : 0 < b)
    (C : ℝ) (hC : 0 < C) :
    ∀ᶠ k : ℕ in atTop, ∀ x y l : ℕ, 0 < l → l ≤ k → x+k ≤ y →
      log ↑(y+l) ≤ C*log k → a * P x k ≠ b * P y l := by
  filter_upwards [Circle.eventually_prime_hit law ha hb C hC, eventually_ge_atTop b]
    with k hk hkb
  intro x y l hl hlk hxy hlo heq
  obtain ⟨p,hp,hx,hy⟩ := hk x y l hl hlk hxy hlo heq
  obtain ⟨hi,hprime⟩ := mem_filter.mp hp
  obtain ⟨hkp,hpk⟩ := mem_Ioc.mp hi
  have hd : p ∣ b * P y l := heq ▸ dvd_mul_of_dvd_right (lower_block_hit hprime.pos hpk hx) _
  have hb' := (hprime.dvd_mul.mp hd).resolve_right (upper_block_miss hprime hkp hlk hy)
  have := Nat.le_of_dvd hb hb'
  omega

end Consecutive.Ratio

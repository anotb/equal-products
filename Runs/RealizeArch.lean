module

public import Runs.RealizePlaces

@[expose] public section

/-!
# A coefficient-sized bound for the value at every conjugate

For the nonmoving slots use the representative values directly. The radix
and digit correction then cost only O(log ℓ), with no factor d.
-/

noncomputable section

namespace Consecutive.Realize

open Polynomial Real
open Consecutive.Flat (atRoot mass)
open Consecutive.Fibre (fibrePolynomial Representative coeffNorm)

variable {L J ℓ s d N M E T : ℕ} {a u : ℤ} {p : Params} {B : ℝ}
  {len : Entry L J → ℕ} {z : Slot len → ℤ} {β : ℂ}

theorem value_bound_of_log {x : ℝ} (hx : 0 ≤ x) (h : log⁺ x ≤ B) :
    x ≤ exp B := by
  rw [Real.posLog_eq_log_max_one hx] at h
  have he := Real.exp_le_exp.mpr h
  rw [Real.exp_log (by positivity)] at he
  exact (le_max_right _ _).trans he

theorem value_rep {m : ℕ} {v : ℤ} {Q : ℤ[X]}
    (hQ : Representative ℓ (2*s) d N m p.x a v B Q)
    (hβ : atRoot (fibrePolynomial ℤ d a) β = 0) :
    ‖specialize β Q‖ ≤ (↑⌈exp B⌉₊ : ℝ) := by
  rw [atRoot, eval_map, Fibre.eval₂_fibrePolynomial, sub_eq_zero] at hβ
  have he := (hQ.conjugates β hβ).2
  rw [aeval_def, algebraMap_int_eq] at he
  exact (value_bound_of_log (norm_nonneg _) he).trans (Nat.le_ceil _)

theorem value_constant {Q : ℤ[X]} (hq : Q.natDegree ≤ 0) :
    ‖specialize β Q‖ = (mass Q : ℝ) := by
  rw [eq_C_of_natDegree_le_zero hq, Flat.mass_C, specialize, coe_eval₂RingHom, eval₂_C]
  change ‖((Q.coeff 0 : ℤ) : ℂ)‖ = _
  rw [Complex.norm_intCast, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]

private theorem value_scalar {Q : ℤ[X]} {n i : ℕ} (hn : n ≤ M ^ i)
    (hQ : ‖specialize β Q‖ ≤ (E : ℝ)) :
    ‖specialize β (C (n : ℤ) * Q)‖ ≤ (↑(M ^ i * E) : ℝ) := by
  rw [map_mul, specialize_nat, norm_mul, Complex.norm_natCast, Nat.cast_mul]
  exact mul_le_mul (by exact_mod_cast hn) hQ (norm_nonneg _) (by positivity)

private theorem lift_cost {x : ℝ} {i j : ℕ} (hM : 0 < M) (h : i ≤ j)
    (hx : x ≤ (↑(M ^ i * E) : ℝ)) : x ≤ (↑(M ^ j * E) : ℝ) :=
  hx.trans (Nat.cast_le.mpr (cost_mono hM h))

private theorem value_add {x y : ℂ} {i : ℕ} (hM : 2 ≤ M)
    (hx : ‖x‖ ≤ (↑(M ^ i * E) : ℝ)) (hy : ‖y‖ ≤ (↑(M ^ i * E) : ℝ)) :
    ‖x + y‖ ≤ (↑(M ^ (i + 1) * E) : ℝ) := by
  refine (norm_add_le _ _).trans ((add_le_add hx hy).trans ?_)
  rw [← Nat.cast_add]
  exact Nat.cast_le.mpr (cost_add hM le_rfl le_rfl)

private theorem value_sub {x y : ℂ} {i : ℕ} (hM : 2 ≤ M)
    (hx : ‖x‖ ≤ (↑(M ^ i * E) : ℝ)) (hy : ‖y‖ ≤ (↑(M ^ i * E) : ℝ)) :
    ‖x - y‖ ≤ (↑(M ^ (i + 1) * E) : ℝ) := by
  rw [sub_eq_add_neg]
  exact value_add hM hx (by rw [norm_neg]; exact hy)


theorem floor_le_ceil (B : ℝ) : ⌊exp B⌋₊ ≤ ⌈exp B⌉₊ :=
  Nat.cast_le (α := ℝ) |>.mp ((Nat.floor_le (Real.exp_pos _).le).trans (Nat.le_ceil _))

namespace Lift

variable (h : Lift p u a ℓ s d N L J B)

theorem rem_value (hβ : atRoot (fibrePolynomial ℤ d a) β = 0) (i : Cell L J) :
    ‖specialize β (h.entries (.rem i))‖ ≤
      (↑((ℓ ^ (2*s)) ^ (p.b + J * p.Bθ + p.m + 2) * ⌈exp B⌉₊) : ℝ) := by
  let M := ℓ ^ (2*s)
  have hM : 2 ≤ M := h.prime.two_le.trans h.prime_le_modulus
  have hA : p.dLift M ^ p.b * p.radixLift M ^ (i.2.val * p.Bθ) ≤ M ^ (p.b + J * p.Bθ) := by
    rw [pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (small_le h.modulus_pos _) _)
      ((Nat.pow_le_pow_left (small_le h.modulus_pos _) _).trans
        (Nat.pow_le_pow_right h.modulus_pos (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ i.2.isLt))))
  have hT : p.yLift M ^ p.m * p.quotientLift M u i ≤ M ^ (p.m + 1) := by
    rw [pow_succ]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (small_le h.modulus_pos _) _) (small_le h.modulus_pos _)
  rw [entries, map_sub]
  refine value_sub hM ?_ ?_
  · exact lift_cost h.modulus_pos (by omega)
      (value_scalar hA (value_rep (p := p) (h.rows_spec i) hβ))
  · exact lift_cost h.modulus_pos (by omega)
      (value_scalar hT (value_rep (p := p) h.lead_spec hβ))

theorem entry_value (hl : p.l ≤ ℓ) (hβ : atRoot (fibrePolynomial ℤ d a) β = 0)
    (e : Entry L J) :
    ‖specialize β (h.entries e)‖ ≤ (↑((ℓ ^ (2*s)) ^ entryCost p J * ⌈exp B⌉₊) : ℝ) := by
  have hconst (j : Entry L J) (hj : (h.entries j).natDegree ≤ 0) :
      ‖specialize β (h.entries j)‖ ≤ (↑((ℓ ^ (2*s)) ^ entryCost p J * ⌈exp B⌉₊) : ℝ) := by
    rw [value_constant hj]
    exact Nat.cast_le.mpr ((h.entry_mass hl j).trans (Nat.mul_le_mul_left _ (floor_le_ceil B)))
  cases e with
  | Y | D | S | quo => exact hconst _ (by rw [entries, natDegree_C])
  | R =>
    rw [entries]
    exact value_scalar ((small_le h.modulus_pos _).trans ((pow_one _).symm.le.trans
      (Nat.pow_le_pow_right h.modulus_pos (by unfold entryCost; omega))))
      (value_rep (p := p) h.large_spec hβ)
  | rem i =>
    exact lift_cost h.modulus_pos (Nat.le_add_left _ _) (h.rem_value hβ i)


theorem digit_value (hl : p.l ≤ ℓ) (hlen : ∀ e, len e ≤ T)
    (hβ : atRoot (fibrePolynomial ℤ d a) β = 0)
    (e : Entry L J) (i : Fin (len e)) :
    ‖specialize β (h.digits z e i)‖ ≤
      (↑((ℓ ^ (2*s)) ^ stringCost p J T * ⌈exp B⌉₊) : ℝ) := by
  let M := ℓ ^ (2*s)
  let E := ⌈exp B⌉₊
  let c := entryCost p J + 2 * T
  let W := read (C (p.radixLift M : ℤ)) (initial M z e)
  have hp := h.modulus_pos
  have hM : 2 ≤ M := h.prime.two_le.trans h.prime_le_modulus
  have hE : 0 < E := (one_le_floor h.height_nonneg).trans (floor_le_ceil B)
  have hw (j : Fin (len e)) : mass (initial M z e j) ≤ M := by
    rw [initial, mass_C_nat]
    exact small_le hp _
  have hθ : mass (C (p.radixLift M : ℤ)) ≤ M := by
    rw [mass_C_nat]
    exact small_le hp _
  have hread : ‖specialize β W‖ ≤ (↑(M ^ c * E) : ℝ) := by
    have hw₀ : W.natDegree ≤ 0 := by unfold W; rw [initial_read, natDegree_C]
    rw [value_constant hw₀]
    apply Nat.cast_le.mpr
    refine (read_mass hM hθ hw).trans ?_
    apply (Nat.pow_le_pow_right hp (show 2 * len e ≤ c by have := hlen e; unfold c; omega)).trans
    exact Nat.le_mul_of_pos_right _ hE
  have he : ‖specialize β (h.entries e)‖ ≤ (↑(M ^ c * E) : ℝ) :=
    lift_cost hp (Nat.le_add_right _ _) (h.entry_value hl hβ e)
  rw [digits, correct, map_add]
  refine value_add hM ?_ ?_
  · rw [value_constant (by rw [initial, natDegree_C])]
    exact Nat.cast_le.mpr ((hw i).trans (cost_constant hp hE (Nat.succ_pos _)))
  split
  · rw [map_sub]
    exact value_sub hM he hread
  · rw [map_zero, norm_zero]
    positivity

theorem value_le (hl : p.l ≤ ℓ) (hlen : ∀ e, len e ≤ T)
    (hβ : atRoot (fibrePolynomial ℤ d a) β = 0)
    {j : Slot len} (hj : j ≠ .x) :
    ‖h.values z β j‖ ≤ (↑(ℓ ^ labelCost p s J T * ⌈exp B⌉₊) : ℝ) := by
  have hp := h.modulus_pos
  have hE := (one_le_floor h.height_nonneg).trans (floor_le_ceil B)
  have hc : 2 ≤ stringCost p J T := by unfold stringCost; omega
  rw [labelCost, pow_mul, values, ← specialize_eq]
  cases j with
  | x => exact (hj rfl).elim
  | unit =>
    rw [label, pack, specialize_nat, Complex.norm_natCast]
    exact Nat.cast_le.mpr ((p.unitLift_le _ hp).trans
      ((Nat.pow_le_pow_right hp hc).trans (Nat.le_mul_of_pos_right _ hE)))
  | radix =>
    rw [label, pack, specialize_nat, Complex.norm_natCast]
    exact Nat.cast_le.mpr ((small_le hp _).trans (cost_constant hp hE (by omega)))
  | digit e i => exact h.digit_value hl hlen hβ e i


/-- Every nonmoving coordinate has expansion cost bounded by the
representative budget and a fixed multiple of log ℓ. -/
theorem hcoord (hl : p.l ≤ ℓ) (hlen : ∀ e, len e ≤ T)
    (hβ : atRoot (fibrePolynomial ℤ d a) β = 0)
    (j : Slot len) (hj : j ≠ .x) :
    ‖h.values z β j‖ + 1 ≤ exp (B + ((labelCost p s J T : ℝ) + 2) * log (ℓ : ℝ)) := by
  let k := labelCost p s J T
  have hp : (2 : ℝ) ≤ ℓ := by exact_mod_cast h.prime.two_le
  have he : 1 ≤ exp B := Real.one_le_exp h.height_nonneg
  have hpow : 1 ≤ (ℓ : ℝ) ^ k := one_le_pow₀ (by linarith)
  have h3 : (3 : ℝ) ≤ (ℓ : ℝ) ^ 2 := by nlinarith
  have hx := h.value_le (z := z) hl hlen hβ hj
  rw [Nat.cast_mul, Nat.cast_pow] at hx
  rw [Real.exp_add, add_mul, Real.exp_add, Real.exp_nat_mul,
    Real.exp_log (by linarith : 0 < (ℓ : ℝ)), ← Nat.cast_ofNat (n := 2), Real.exp_nat_mul,
    Real.exp_log (by linarith : 0 < (ℓ : ℝ))]
  calc
    _ ≤ (ℓ : ℝ) ^ k * ((⌈exp B⌉₊ : ℝ) + 1) := by
      rw [mul_add, mul_one]
      exact add_le_add hx hpow
    _ ≤ (ℓ : ℝ) ^ k * (exp B * 3) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith [Nat.ceil_lt_add_one (Real.exp_pos B).le]
    _ = exp B * ((ℓ : ℝ) ^ k * 3) := by ring
    _ ≤ _ := by gcongr

end Lift

end Consecutive.Realize

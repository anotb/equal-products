module

public import Runs.FibreData
public import Runs.FibreExclusions
public import Runs.FlatPlace

@[expose] public section

/-!
# The complete local data for the algebraic fibres

For every permitted prime there is a single separable equation and
simple local root for the whole family of shifted binomials. All
representatives satisfy the same global coefficient and local residue
bounds, and arbitrary products satisfy the common jet clearing.
-/

namespace Consecutive.Fibre

open Polynomial Filter Real Finset

/-- One choice of local point, its normalization, and all its binomial
representatives with a common shift allowance `V` and height bound `B`. -/
structure LocalData (ℓ d N s : ℕ) [Fact ℓ.Prime] (x a r t : ℤ) (z : ℤ_[ℓ])
    (V B : ℝ) : Prop where
  place : Flat.Place ℓ d s x a r t z
  index_lt : N < ℓ
  clearing_coprime : ℓ.Coprime (clearing d N)
  lcm_coprime : ℓ.Coprime N.lcmUpto
  representatives : ∀ (m : ℕ) (v : ℤ), m ≤ N → ‖v‖ ≤ V →
    ∃ P : ℤ[X], Representative ℓ (2 * s) d N m x a v B P

namespace LocalData

variable {ℓ d N s : ℕ} [hℓ : Fact ℓ.Prime] {x a r t : ℤ} {z : ℤ_[ℓ]} {V B : ℝ}

theorem eval_divisible (h : Flat.Place ℓ d s x a r t z) :
    (ℓ : ℤ) ^ (2 * s) ∣ (fibrePolynomial ℤ d a).eval x := by
  have hres := h.residue
  rw [ZMod.intCast_eq_intCast_iff, Nat.cast_pow] at hres
  rw [Flat.eval_fibre_int]
  exact dvd_mul_of_dvd_right hres.dvd _

/-- The local point is fixed for all the representative polynomials. -/
theorem congruence (h : LocalData ℓ d N s x a r t z V B)
    {m : ℕ} {v : ℤ} {P : ℤ[X]} (hr : Representative ℓ (2 * s) d N m x a v B P) :
    PadicInt.toZModPow (2 * s) (Flat.atRoot P z) =
      ((normalized d N (x + v) m : ℤ) : ZMod (ℓ ^ (2 * s))) := by
  rw [Flat.map_atRoot, h.place.reduction, Flat.atRoot_int,
    ZMod.intCast_eq_intCast_iff, Nat.cast_pow]
  exact hr.residue

/-- Products of arbitrary length and arbitrary shifts require just one
factor `lcm(1,…,N)^J` at all orders up to `J`. -/
theorem product_jets (h : LocalData ℓ d N s x a r t z V B) {R : Type*}
    [CommRing R] [BinomialRing R] [BinomialRing R[X]] {α : R}
    (hroot : (ascPochhammer R d).eval (α + 1) = (d.factorial : R) * (a : R))
    {ι : Type*} (I : Finset ι) (m : ι → ℕ) (v : ι → ℤ) (hm : ∀ i ∈ I, m i ≤ N)
    {j J : ℕ} (hj : j ≤ J) :
    (N.lcmUpto : R) ^ J *
        (∏ i ∈ I, normalized d N (C (α + v i) + X) (m i)).coeff j ∈
      Algebra.adjoin ℤ ({α} : Set R) := by
  apply Subalgebra.mem_toSubring.mp
  apply jetSubring_coeff_mem _ hj
  apply Subring.prod_mem
  intro i hi
  apply normalized_mem_jetSubring h.place.degree_pos _ _ (hm i hi)
  · exact Algebra.subset_adjoin (Set.mem_singleton α)
  · rw [multichoose_of_root hroot]
    exact intCast_mem _ _

end LocalData

/-- The exact data and parameter ranges for each dyadic set selected
below, including the common lower bound on the logarithm of its primes. -/
structure SimulationSet (S : Finset ℕ) (χ A H V B : ℝ) (x D d N s : ℕ) : Prop where
  nonempty : S.Nonempty
  weight : ∀ T : ℝ, H ≤ T →
    exp (500 * χ) * T * H ≤ simOrders χ T * (S.card : ℝ) * log (A * H)
  clearing_bound : log (clearing d N : ℝ) ≤ B
  primes : ∀ ℓ ∈ S, ℓ.Prime ∧ A * H < ℓ ∧ (ℓ : ℝ) ≤ 2 * A * H ∧
    (¬ℓ ∣ D) ∧ (¬ℓ ∣ x) ∧ ¬ (ℓ : ℤ) ∣ (rising (1 : ℤ) d).derivative.eval (x : ℤ)
  local_data : ∀ ℓ ∈ S, ∀ [Fact ℓ.Prime], ∃ (a r t : ℤ) (z : ℤ_[ℓ]),
    LocalData ℓ d N s x a r t z V B

/-- The scale and threshold come before the endpoint `x` and the integer
divisor `D`. The threshold works uniformly even when `log x / log k`
is unbounded. -/
theorem simulation_sets {ε δ : ℝ} {U s : ℕ} (χ C₁ : ℝ) (hU : 0 < U) (hs : 0 < s)
    (hε : 0 < ε) (hε' : ε < 1 / 2) (hδ : 0 < δ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ k : ℕ in atTop, ∀ (x D : ℕ) (H : ℝ),
      k ≤ x → 0 < D → D ≤ (x + k) ^ k → k * log x ≤ H →
      let d := fibreDegree ε k
      SimulationSet (simPrimes ⌊A * H⌋₊ (excluded D x d)) χ A H (C₁ * k)
        ((U * ε + δ) * H) x D d (U * k) s := by
  obtain ⟨A, hA, hsel⟩ := simulation_prime_selection χ 6
  obtain ⟨H₀, hsel⟩ := eventually_atTop.1 hsel
  refine ⟨A, hA, ?_⟩
  filter_upwards [eventually_ge_atTop 2, eventually_log_clearing_le hU hε hε' hδ,
    eventually_size_controls U (max H₀ (max (2 * A) s)),
    eventually_representatives (C₁ := C₁) s hU hε hε' hδ hA] with k hk hc hu hr
  intro x D H hx hD hD' hH d
  obtain ⟨hd, hdk, _⟩ := fibreDegree_bounds hε.le (by linarith) (show 1 ≤ k by omega)
  obtain ⟨hkH, hNH, hmax⟩ := hu x H hx hH
  obtain ⟨hH₀, hmax⟩ := max_le_iff.mp hmax
  obtain ⟨hAH, hsH⟩ := max_le_iff.mp hmax
  have hH₁ : 0 ≤ H := by linarith
  have hX := excluded_pos hD (show 0 < x by omega) hd
  have hlog : log (excluded D x d) ≤ 6 * H := by
    apply (log_excluded_le hk hx hd hdk hD hD').trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hH (by norm_num)
  obtain ⟨hne, hpr, hw⟩ := hsel H hH₀ (excluded D x d) hX hlog
  refine ⟨hne, hw, ?_, ?_, ?_⟩
  · apply hc.trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hkH (by positivity)
  · intro ℓ hℓ
    obtain ⟨hp, h₁, h₂, h₃⟩ := hpr ℓ hℓ
    exact ⟨hp, h₁, h₂, not_dvd_excluded h₃⟩
  · intro ℓ hℓ inst
    obtain ⟨hp, h₁, h₂, h₃⟩ := hpr ℓ hℓ
    have hHℓ := (le_mul_of_one_le_left hH₁ hA).trans_lt h₁
    have hNℓ : U * k < ℓ := by exact_mod_cast hNH.trans_lt hHℓ
    have hsℓ : s < ℓ := by exact_mod_cast hsH.trans_lt hHℓ
    have hdℓ := (hdk.trans (Nat.le_mul_of_pos_left k hU)).trans_lt hNℓ
    have hder := (not_dvd_excluded h₃).2.2
    obtain ⟨a, r, t, z, hz⟩ := Flat.exists_place hd hdℓ hs hsℓ hder
    refine ⟨a, r, t, z, hz, hNℓ, coprime_clearing hp hNℓ _, ?_, ?_⟩
    · exact hp.coprime_iff_not_dvd.mpr (fun h =>
        hNℓ.not_ge (hp.dvd_factorial.mp (h.trans (Nat.lcmUpto_dvd_factorial _))))
    · exact hr H x a ℓ hAH hkH hp hNℓ h₂ hz.parameter.1 hz.parameter.2
        (LocalData.eval_divisible hz)

end Consecutive.Fibre

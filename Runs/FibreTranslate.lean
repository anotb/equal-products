module

public import Runs.FibreForms
public import Runs.FibreJets

/-!
# Integral translated factors for ordinary probes

The same multivariate argument covers integer target labels and
algebraic auxiliary labels. Only the distinguished coordinate needs
integrality of normalized binomial values. All remaining coordinates
may be arbitrary elements of the coefficient ring.
-/

@[expose] public section

namespace Consecutive.Fibre

open MvPolynomial Finset

variable {σ A K : Type*} [CommRing A] [Field K] [CharZero K]

theorem binomialPoly_comp (K : Type*) [Field K] [CharZero K] (B n : ℕ)
    (x : Polynomial K) :
    (binomialPoly K B n).comp x =
      (basisFactor B n : Polynomial K) * Ring.multichoose x n := by
  have h : (n.factorial : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  apply mul_left_cancel₀ (Polynomial.C_ne_zero.mpr h)
  rw [binomialPoly, Polynomial.mul_comp, Polynomial.C_comp, ← mul_assoc, ← map_mul,
    mul_div_cancel₀ _ h, Polynomial.C_eq_natCast, Polynomial.C_eq_natCast,
    mul_left_comm (n.factorial : Polynomial K), factorial_mul_multichoose,
    ascPochhammer_eval₂ (Polynomial.C : K →+* Polynomial K)]
  rfl

variable {f : A →+* K} {L N B : ℕ} {q : σ} {z : σ → K}

omit [CharZero K] in
theorem liftUniv_mem_integralJets {p : Polynomial K} (q : σ)
    (hp : p ∈ jetSubring f.range L) : liftUniv q p ∈ integralJets σ f L := by
  rw [liftUniv_eq_sum]
  apply Subring.sum_mem
  intro i _
  apply monomial_mem_integralJets
  rw [Finsupp.degree_single]
  exact mem_jetSubring_iff.mp hp i

omit [CharZero K] in
theorem translate_monomial_mem (hz : ∀ i, z i ∈ f.range) (m : σ →₀ ℕ) (L : ℕ) :
    MvPolynomial.translate z (monomial m 1) ∈ integralJets σ f L := by
  rw [monic_monomial_eq, Finsupp.prod, map_prod]
  apply Subring.prod_mem
  intro i _
  rw [map_pow, translate_X]
  exact Subring.pow_mem _ (Subring.add_mem _ (C_mem_integralJets (hz i) L)
    (X_mem_integralJets _ _ _)) _

omit [CharZero K] in
theorem translate_integerPoly_mem (hz : ∀ i, z i ∈ f.range) (P : MvPolynomial σ ℤ) (L : ℕ) :
    MvPolynomial.translate z (MvPolynomial.map (Int.castRingHom K) P) ∈ integralJets σ f L := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [map_C, translate_C, Int.coe_castRingHom]
    exact C_mem_integralJets (intCast_mem _ _) L
  | add p r hp hr =>
    rw [map_add, map_add]
    exact Subring.add_mem _ hp hr
  | mul_X p i hp =>
    rw [map_mul, map_X, map_mul, translate_X]
    exact Subring.mul_mem _ hp (Subring.add_mem _ (C_mem_integralJets (hz i) L)
      (X_mem_integralJets _ _ _))

/-- The two arithmetic hypotheses that enter a translated probe. -/
structure JetLabel (f : A →+* K) (q : σ) (B N : ℕ) (z : σ → K) : Prop where
  entries : ∀ i, z i ∈ f.range
  binomials : ∀ n ≤ N, ∀ v : ℤ,
    (B : K) * Ring.multichoose (z q + v) n ∈ f.range

theorem integer_jetLabel (K : Type*) [Field K] [CharZero K]
    (q : σ) (B N : ℕ) (x : σ → ℤ) :
    JetLabel (Int.castRingHom K) q B N (fun i => (x i : K)) := by
  refine ⟨fun i => intCast_mem _ _, ?_⟩
  intro n _ v
  refine ⟨(B : ℤ) * Ring.multichoose (x q + v) n, ?_⟩
  rw [map_mul, map_natCast, Ring.map_multichoose, map_add, Int.coe_castRingHom]

theorem fibre_jetLabel {α : K} {a : ℤ} {d : ℕ}
    (hd : 0 < d) (hroot : (ascPochhammer K d).eval (α + 1) = (d.factorial : K) * (a : K))
    (u : ℤ) (hzq : z q = α + u)
    (hz : ∀ i, z i ∈ Algebra.adjoin ℤ ({α} : Set K)) (N : ℕ) :
    JetLabel (Algebra.adjoin ℤ ({α} : Set K)).toSubring.subtype q (clearing d N) N z := by
  constructor
  · intro i
    rw [Subring.range_subtype]
    exact hz i
  · intro n hn v
    rw [Subring.range_subtype, hzq, add_assoc, ← Int.cast_add]
    exact clearing_mul_multichoose_mem_adjoin hd hroot hn (u + v)

namespace JetLabel

theorem shifted (h : JetLabel f q B N z) {n : ℕ} (hn : n ≤ N) (v : ℤ) :
    MvPolynomial.translate z (shiftedFactor K q B n v) ∈ integralJets σ f N.lcmUpto := by
  rw [translate_shiftedFactor, binomialPoly_comp]
  apply liftUniv_mem_integralJets
  by_cases hn₀ : n = 0
  · subst n
    simp [basisFactor]
  rw [basisFactor, ite_eq_right hn₀]
  apply add_multichoose_mem
  · intro i hi
    have h₁ := C_mem_jetSubring (h.binomials i (hi.trans hn) v) N.lcmUpto
    rw [map_mul, map_natCast, Ring.map_multichoose] at h₁
    exact h₁
  · exact fun _ hi => multichoose_X_mem_jetSubring _ (hi.trans hn)

theorem tag_mem (h : JetLabel f q B N z) {T a : ℕ} (hT : 0 < T) (ha : a < N * T) :
    MvPolynomial.translate z (tag K q B T a) ∈ integralJets σ f N.lcmUpto := by
  have he := (Nat.div_lt_iff_lt_mul hT).mpr ha
  rw [tag_eq, map_mul, map_pow, map_pow]
  exact Subring.mul_mem _ (Subring.pow_mem _ (h.shifted he.le _) _)
    (Subring.pow_mem _ (h.shifted (Nat.succ_le_of_lt he) _) _)

theorem multiplier_mem (h : JetLabel f q B N z) {n : ℕ} (hn : n ≤ N)
    (b m : ℕ) (D Y : MvPolynomial σ ℤ) :
    MvPolynomial.translate z (multiplier K q B n b m D Y) ∈ integralJets σ f N.lcmUpto := by
  rw [multiplier, map_mul, map_pow, map_mul, map_pow]
  exact Subring.mul_mem _
    (Subring.pow_mem _ (translate_integerPoly_mem h.entries D _) _)
    (Subring.mul_mem _ (h.shifted hn 1)
      (Subring.pow_mem _ (translate_integerPoly_mem h.entries Y _) _))


theorem freeProduct_mem (h : JetLabel f q B N z) {T a c : ℕ} {i : σ →₀ ℕ}
    (hT : 0 < T) (hi : i q < N * T) (ha : a < N * T) (hc : c < N * T) :
    MvPolynomial.translate z (freeProduct K q B T i a c) ∈ integralJets σ f N.lcmUpto := by
  rw [freeProduct, basisMonomial_eq, map_mul, map_mul, map_mul]
  exact Subring.mul_mem _
    (Subring.mul_mem _ (h.tag_mem hT hi) (translate_monomial_mem h.entries _ _))
    (Subring.mul_mem _ (h.tag_mem hT ha) (h.tag_mem hT hc))

theorem probeEntry_mem (h : JetLabel f q B N z) {T J a c : ℕ} {i u : σ →₀ ℕ}
    (hT : 0 < T) (hi : i q < N * T) (ha : a < N * T) (hc : c < N * T)
    (hu : u.degree ≤ J) {P : MvPolynomial σ K}
    (hP : MvPolynomial.translate z P ∈ integralJets σ f N.lcmUpto) :
    probeEntry q B N T J z u P i a c ∈ f.range := by
  rw [probeEntry, map_mul]
  exact integralJets_coeff (Subring.mul_mem _ hP (h.freeProduct_mem hT hi ha hc)) hu

/-- The full second-block entry has `T−3J` powers of the common divisor
in the integer ring, including both evaluation registers. -/
theorem probeEntry_dvd (h : JetLabel f q B N z) (hf : Function.Injective f)
    {T J a c : ℕ} {i u : σ →₀ ℕ}
    (hT : 0 < T) (hi : i q < N * T) (ha : a < N * T) (hc : c < N * T)
    (hu : u.degree ≤ J) {P : MvPolynomial σ K}
    (hP : MvPolynomial.translate z P ∈ integralJets σ f N.lcmUpto)
    {M y : A} (hy : f y = MvPolynomial.eval z P) (hM : M ∣ y) :
    ∃ r : A, M ^ (T - 3 * J) ∣ r ∧
      f r = probeEntry q B N T J z u (P ^ (T - 2 * J)) i a c := by
  rw [probeEntry, map_mul, map_pow, show T - 3 * J = T - 2 * J - J by omega]
  exact integralJets_dvd hf hP (h.freeProduct_mem hT hi ha hc)
    (hy.trans (constantCoeff_translate _ _).symm) hM _ hu

end JetLabel

end Consecutive.Fibre

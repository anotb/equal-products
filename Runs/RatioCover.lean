module

public import Runs.RatioPair
public import Runs.RatioPolynomial

/-! # Passing the logarithmic deficit through the polynomial map -/

@[expose] public section

namespace Consecutive.Ratio.Cover

open Polynomial Finset Real UniqueFactorizationMonoid

variable {S T : Finset ℕ} {m t M a b n : ℕ}

def extra (m t M a b n : ℕ) : ℕ :=
  (n-m)^(a-1) * (n-M)^(b-1) * (n-t)

theorem eval_rootsPoly_eq (h : ∀ i ∈ S, i < n) :
    (rootsPoly S).eval (n : ℤ) = (shifted S n : ℤ) := by
  simp only [rootsPoly, shifted, eval_prod, eval_sub, eval_X, eval_C, Nat.cast_prod]
  exact prod_congr rfl fun i hi => (Int.natCast_sub (h i hi).le).symm

theorem eval_extraPoly_eq (hm : m < n) (ht : t < n) (hM : M < n) :
    (extraPoly m t M a b).eval (n : ℤ) = (extra m t M a b n : ℤ) := by
  simp only [extraPoly, extra, eval_mul, eval_pow, eval_sub, eval_X, eval_C,
    Nat.cast_mul, Nat.cast_pow, Int.natCast_sub hm.le, Int.natCast_sub ht.le,
    Int.natCast_sub hM.le]

theorem value_dvd (hm : m ∈ S) (ht : t ∈ S) (hM : M ∈ S) (h₁ : m < t) (h₂ : t < M)
    (ha : a = 2*(t-m)) (hb : b = 2*(M-t)) (hT : T = S.image (imagePoint m M a b))
    (hn : ∀ i ∈ S, i < n) (hf : ∀ i ∈ T, i < imagePoint m M a b n) :
    shifted S n * extra m t M a b n ∣ shifted T (imagePoint m M a b n) := by
  have h := eval_dvd (x := (n : ℤ)) (poly_dvd hm ht hM h₁ h₂ ha hb hT)
  have hv := cast_imagePoint (m := m) (M := M) (show Even a from ⟨t-m, by omega⟩)
    (show Even b from ⟨M-t, by omega⟩) n
  rw [eval_mul, eval_rootsPoly_eq hn, eval_extraPoly_eq (hn m hm) (hn t ht) (hn M hM),
    eval_comp, ← hv, eval_rootsPoly_eq hf, ← Nat.cast_mul] at h
  exact_mod_cast h

theorem radical_extra_dvd (hm : m ∈ S) (ht : t ∈ S) (hM : M ∈ S) (h₁ : m < t)
    (h₂ : t < M) : radical (extra m t M a b n) ∣ shifted S n := by
  have hM' : M ∈ S.erase m := mem_erase.mpr ⟨by omega, hM⟩
  have ht' : t ∈ (S.erase m).erase M := mem_erase.mpr ⟨h₂.ne, mem_erase.mpr ⟨h₁.ne', ht⟩⟩
  have h : (n-m) * (n-M) * (n-t) ∣ shifted S n := by
    rw [shifted, ← mul_prod_erase _ _ hm, ← mul_prod_erase _ _ hM', mul_assoc]
    exact mul_dvd_mul_left _ (mul_dvd_mul_left _ (dvd_prod_of_mem _ ht'))
  refine dvd_trans ?_ h
  unfold extra
  refine radical_mul_dvd.trans (mul_dvd_mul ?_ radical_dvd_self)
  exact radical_mul_dvd.trans (mul_dvd_mul (radical_pow_dvd.trans radical_dvd_self)
    (radical_pow_dvd.trans radical_dvd_self))

theorem extra_pos (h₁ : m < t) (h₂ : t < M) (hn : M < n) : 0 < extra m t M a b n :=
  Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))) (by omega)

theorem log_extra_ge (h₁ : m < t) (h₂ : t < M) (hn : M < n) (ha : 0 < a) (hb : 0 < b) :
    ((a : ℝ)+b-1) * log ↑(n-M) ≤ log (extra m t M a b n) := by
  rw [extra, log_nat_mul (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))) (by omega),
    log_nat_mul (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega)), log_nat_pow, log_nat_pow]
  have hm := log_mono_nat (show n-M ≤ n-m by omega)
  have ht := log_mono_nat (show n-M ≤ n-t by omega)
  have he : ((a : ℝ)+b-1) = ((a-1 : ℕ) : ℝ) + ((b-1 : ℕ) : ℝ) + 1 := by
    rw [Nat.cast_sub ha, Nat.cast_sub hb, Nat.cast_one]
    ring
  rw [he, add_mul, add_mul, one_mul]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)) le_rfl) ht

theorem defect_transfer (hm : m ∈ S) (ht : t ∈ S) (hM : M ∈ S) (h₁ : m < t) (h₂ : t < M)
    (ha : a = 2*(t-m)) (hb : b = 2*(M-t)) (hT : T = S.image (imagePoint m M a b))
    (hn : ∀ i ∈ S, i < n) (hf : ∀ i ∈ T, i < imagePoint m M a b n) :
    defect (shifted S n) + ((a : ℝ)+b-1) * log ↑(n-M) ≤
      defect (shifted T (imagePoint m M a b n)) := by
  have h := defect_mono (value_dvd hm ht hM h₁ h₂ ha hb hT hn hf) (shifted_pos hf)
  rw [defect_extra (shifted_pos hn) (extra_pos h₁ h₂ (hn M hM))
    (radical_extra_dvd hm ht hM h₁ h₂)] at h
  exact (add_le_add le_rfl (log_extra_ge h₁ h₂ (hn M hM) (by omega) (by omega))).trans h

end Consecutive.Ratio.Cover

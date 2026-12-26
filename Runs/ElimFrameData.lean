module

public import Runs.ElimScale
public import Runs.ProjMovingSystem

/-!
# Quantitative data for the moving detector

The auxiliary scale C compares the two block weights with M. It is
chosen independently of the direction bound and the grid widths.
-/

@[expose] public section
namespace Consecutive.Elim.Direction
open Real Filter Consecutive.Ratio Consecutive.Detect

variable {x k y l A U H b : ℕ} {M C γ c g : ℝ}

noncomputable def divisor (x k y l : ℕ) : ℤ := Nat.gcd (P x k) (P y l)

noncomputable def delta (x k y l b : ℕ) (M : ℝ) : ℝ := b * log (divisor x k y l) / M

lemma divisor_pos (x k y l : ℕ) : 0 < divisor x k y l := by
  unfold divisor
  exact_mod_cast Nat.gcd_pos_of_pos_left (P y l) (P_pos x k)

lemma delta_eq (x k y l b : ℕ) (hM : 0 < M) :
    b * log (divisor x k y l) = delta x k y l b M * M :=
  (div_mul_cancel₀ _ hM.ne').symm

lemma divisor_upper (y l : ℕ) (hk : 0 < k) (hkx : k ≤ x)
    (hX : k * log x ≤ C * M) (he : k * log 2 ≤ M) :
    log (divisor x k y l) ≤ (C+1)*M := by
  have e := log_add_le_max x k hk
  rw [max_eq_left (log_mono_nat hkx)] at e
  have hd := log_mono_nat (Nat.le_of_dvd (P_pos x k) (Nat.gcd_dvd_left _ (P y l)))
  rw [divisor,Int.cast_natCast]
  apply (hd.trans (log_P_le x k)).trans
  apply (mul_le_mul_of_nonneg_left e (Nat.cast_nonneg k)).trans
  rw [mul_add,add_mul,one_mul]
  exact add_le_add hX he

lemma delta_range (b : ℕ) (hM : 0 < M)
    (hlo : γ*M ≤ log (divisor x k y l)) (hhi : log (divisor x k y l) ≤ (C+1)*M) :
    b*γ ≤ delta x k y l b M ∧ delta x k y l b M ≤ b*(C+1) := by
  unfold delta
  rw [le_div_iff₀ hM,div_le_iff₀ hM,mul_assoc,mul_assoc]
  exact ⟨mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg _),
    mul_le_mul_of_nonneg_left hhi (Nat.cast_nonneg _)⟩

lemma weight_range (hM : 0 < M) (hC : 0 < C)
    (hlo : M ≤ C*(k*log x)) (hhi : k*log x ≤ C*M) :
    C⁻¹ ≤ k*(log x/M) ∧ k*(log x/M) ≤ C := by
  rw [← mul_div_assoc,le_div_iff₀ hM,div_le_iff₀ hM,inv_mul_le_iff₀ hC]
  exact ⟨hlo,hhi⟩

end Consecutive.Elim.Direction

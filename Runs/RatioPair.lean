module

public import Runs.RatioLog
public import OAI.NumberTheory.ABC.Main

/-! # The radical deficit and the two-point case

The only upstream Diophantine input used here is ordinary abc for
positive natural number triples. Dividing a translated pair by its gcd
costs at most the logarithm of the distance of the two shifts. -/

@[expose] public section

namespace Consecutive.Ratio

open Finset Real UniqueFactorizationMonoid

variable {u v n : ℕ}

/-- The logarithmic contribution of all prime powers beyond the first. -/
noncomputable def defect (n : ℕ) : ℝ := log n - log ↑(radical n : ℕ)

theorem defect_nonneg (n : ℕ) : 0 ≤ defect n := sub_nonneg.mpr (log_radical_le n)
theorem defect_le (n : ℕ) : defect n ≤ log n := sub_le_self _ (log_nat_nonneg _)

theorem log_radical_mul_le (u v : ℕ) :
    log ↑(radical (u * v) : ℕ) ≤ log ↑(radical u : ℕ) + log ↑(radical v : ℕ) := by
  rw [← log_nat_mul (Nat.radical_pos _) (Nat.radical_pos _)]
  exact log_mono_nat (Nat.le_of_dvd (Nat.mul_pos (Nat.radical_pos _) (Nat.radical_pos _))
    radical_mul_dvd)

theorem defect_mul_ge (hu : 0 < u) (hv : 0 < v) :
    defect u + defect v ≤ defect (u * v) := by
  unfold defect
  rw [log_nat_mul hu hv]
  linarith [log_radical_mul_le u v]

theorem defect_mono (h : u ∣ v) (hv : 0 < v) : defect u ≤ defect v := by
  obtain ⟨w, rfl⟩ := h
  have hu : 0 < u := Nat.pos_of_ne_zero (left_ne_zero_of_mul hv.ne')
  have hw : 0 < w := Nat.pos_of_ne_zero (right_ne_zero_of_mul hv.ne')
  exact (le_add_of_nonneg_right (defect_nonneg w)).trans (defect_mul_ge hu hw)

theorem defect_extra (hu : 0 < u) (hv : 0 < v) (h : radical v ∣ u) :
    defect (u * v) = defect u + log v := by
  have huv : radical (u * v) = radical u := by
    rw [Nat.radical_eq_prod_primeFactors, Nat.radical_eq_prod_primeFactors,
      Nat.primeFactors_mul hu.ne' hv.ne']
    have hs : v.primeFactors ⊆ u.primeFactors := (Nat.radical_dvd_iff hu.ne').mp h
    rw [union_eq_left.mpr hs]
  unfold defect
  rw [huv, log_nat_mul hu hv]
  ring

private theorem pairwise_nat {a b : ℕ} (h : a.Coprime b) :
    ({a,b,a+b} : Set ℕ).Pairwise Nat.Coprime := by
  have h₁ := Nat.coprime_self_add_right.mpr h
  have h₂ := Nat.coprime_add_self_right.mpr h.symm
  intro i hi j hj hij
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi hj
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
    first | exact False.elim (hij rfl) | assumption | exact h.symm | exact h₁.symm | exact h₂.symm

private theorem abc_log {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b →
      log ↑(a+b) ≤ C + (1+δ) * log ↑(radical (a*b*(a+b)) : ℕ) := by
  obtain ⟨K, hK⟩ := OAI.NumberTheory.ABC.abc.variants.lt_constant_mul δ hδ
  refine ⟨log K, ?_⟩
  intro a b ha hb h
  have h₁ := hK a b (a+b) ha hb (by omega) (pairwise_nat h) rfl
  rw [OAI.NumberTheory.ABC.radical, show (a*b*(a+b)).primeFactors.prod id =
      radical (a*b*(a+b)) from (Nat.radical_eq_prod_primeFactors).symm] at h₁
  have hc : (0 : ℝ) < ↑(a+b : ℕ) := by positivity
  have hr : (0 : ℝ) < ↑(radical (a*b*(a+b)) : ℕ) := by positivity
  have hp := Real.rpow_pos_of_pos hr (1+δ)
  have hk := pos_of_mul_pos_left (hc.trans h₁) hp.le
  have h₂ := log_le_log hc h₁.le
  rwa [log_mul hk.ne' hp.ne', log_rpow hr] at h₂

/-- abc for a fixed, positive gap. The gcd divides the gap. -/
theorem abc_gap (d : ℕ) (hd : 0 < d) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ u : ℕ, 0 < u →
      log ↑(u+d) ≤ C + (1+δ) * log ↑(radical (u*(u+d)) : ℕ) := by
  obtain ⟨B, hB⟩ := abc_log hδ
  refine ⟨log d + B + (1+δ) * log d, ?_⟩
  intro u hu
  let g := u.gcd d
  let a := u / g
  let b := d / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hu
  have ha : 0 < a := Nat.div_gcd_pos_of_pos_left _ hu
  have hb : 0 < b := Nat.div_gcd_pos_of_pos_right _ hd
  have h₁ := hB a b ha hb (Nat.coprime_div_gcd_div_gcd hg)
  have ea : g * a = u := Nat.mul_div_cancel' (Nat.gcd_dvd_left u d)
  have eb : g * b = d := Nat.mul_div_cancel' (Nat.gcd_dvd_right u d)
  have ec : g * (a+b) = u+d := by rw [mul_add, ea, eb]
  have e : a*b*(a+b) ∣ d * (u*(u+d)) := by
    rw [mul_comm a, mul_assoc b]
    exact mul_dvd_mul (eb ▸ dvd_mul_left _ _)
      (mul_dvd_mul (ea ▸ dvd_mul_left _ _) (ec ▸ dvd_mul_left _ _))
  have h₂ : log ↑(radical (a*b*(a+b)) : ℕ) ≤ log d + log ↑(radical (u*(u+d)) : ℕ) :=
    calc
      _ ≤ log ↑(radical (d*(u*(u+d))) : ℕ) :=
        log_mono_nat (Nat.le_of_dvd (Nat.radical_pos _) (radical_dvd_radical e (by positivity)))
      _ ≤ _ := (log_radical_mul_le _ _).trans (add_le_add (log_radical_le d) le_rfl)
  have h₃ : log g ≤ log d := log_mono_nat (Nat.le_of_dvd hd (Nat.gcd_dvd_right _ _))
  have h₄ : log ↑(u+d) = log g + log ↑(a+b) := by
    rw [← ec, log_nat_mul hg (by omega)]
  linarith [mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 1+δ by linarith)]

/-- Product with the shifts subtracted. We use this orientation to have
nonnegative integer critical values in the inductive construction. -/
def shifted (S : Finset ℕ) (n : ℕ) : ℕ := ∏ s ∈ S, (n - s)

theorem shifted_pos {S : Finset ℕ} (h : ∀ s ∈ S, s < n) : 0 < shifted S n :=
  prod_pos fun s hs => Nat.sub_pos_of_lt (h s hs)

theorem defect_pair (m M : ℕ) (hmM : m < M) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ n : ℕ, M < n →
      defect (shifted {m,M} n) ≤ (1+ε) * log n + C := by
  obtain ⟨C, hC⟩ := abc_gap (M-m) (by omega) (ε/2) (by positivity)
  refine ⟨C, ?_⟩
  intro n hn
  have h := hC (n-M) (by omega)
  rw [show n - M + (M - m) = n - m by omega] at h
  have h₁ := log_mono_nat (Nat.sub_le n m)
  have h₂ := log_mono_nat (Nat.sub_le n M)
  have h₃ := log_radical_le ((n-M)*(n-m))
  rw [log_nat_mul (by omega) (by omega)] at h₃
  rw [shifted, prod_pair hmM.ne, mul_comm, defect, log_nat_mul (by omega) (by omega)]
  linarith [mul_le_mul_of_nonneg_left
    (show log ↑(radical ((n-M)*(n-m)) : ℕ) ≤ 2 * log n by linarith) hε.le]

end Consecutive.Ratio

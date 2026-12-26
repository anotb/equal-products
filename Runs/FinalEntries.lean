module

public import Runs.FinalRegime

/-! # The size of all entries at the target labels -/

@[expose] public section
noncomputable section

namespace Consecutive.Final.Fixed

open Ratio Real Filter Realize Detect WittGrid

variable {p : Params} {N T L J : ℕ} {ω g M : ℝ} {u : ℤ}

namespace Regime

variable (h : Regime p N ω g M)
include h

theorem log_numerator {v j : ℕ} (hv : v ≤ p.x+p.k) (hj : j ≤ T*p.k) :
    log (binom v j) ≤ T*(1+log ↑(T+2))*M := by
  have h₁ : v+j ≤ (T+2)*p.x := by
    have h₂ := Nat.mul_le_mul_left T h.xge
    rw [Nat.add_mul]
    have := h.xge
    omega
  have hlog := log_mono_nat h₁
  rw [log_nat_mul (by omega) (by have := h.adm.large; omega)] at hlog
  have h₃ : (j : ℝ) ≤ T*(p.k : ℝ) := by exact_mod_cast hj
  have h₅ := mul_le_mul_of_nonneg_left h.m_ge (mul_nonneg (Nat.cast_nonneg T)
    (log_nat_nonneg (T+2)))
  have h₇ := congrArg (fun r : ℝ => T*r) h.mass
  have h₉ : log (binom v j) ≤ j * log ↑(v+j) := by
    rw [log_binom]
    linarith only [log_P_le v j, log_nat_nonneg j.factorial]
  exact h₉.trans ((mul_le_mul h₃ hlog (log_nat_nonneg _) (by positivity)).trans
    (by linarith only [h₅,h₇]))

theorem log_R (hu : |u| ≤ (p.k : ℤ)) :
    log (p.centers u (.five (.aux false))) ≤ 100*M := by
  have hk : 4*p.k+1 ≤ 5*p.k := by have := h.kpos; omega
  have hv : p.X₀ u - (2*p.k+1) ≤ p.x+p.k :=
    (Nat.sub_le _ _).trans (h.adm.offset_bounds hu).1
  have hl := h.log_numerator hv hk
  have hlog : log ↑(5+2:ℕ) < 4 := by
    have h₁ := log_mono_nat (show 5+2 ≤ 2^3 by decide)
    rw [log_nat_pow, Nat.cast_ofNat,Nat.cast_ofNat] at h₁
    linarith only [h₁, log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  have hunit : 0 < centerUnit p.k := Nat.pow_pos (Nat.lcmUpto_pos (4*p.k+1)) (n:=2)
  change log ↑(centerUnit p.k * (p.B₀ * binom (p.X₀ u - (2*p.k+1)) (4*p.k+1)) / p.D) ≤ _
  refine (log_mono_nat (Nat.div_le_self _ _)).trans ?_
  rw [log_nat_mul hunit (Nat.mul_pos h.adm.clearing (binom_pos _ _)),
    log_nat_mul h.adm.clearing (binom_pos _ _)]
  norm_num only [Nat.cast_ofNat] at hl hlog
  linarith only [hl,h.log_unit,h.logB,h.m_pos,mul_le_mul_of_nonneg_right hlog.le h.m_pos.le]

theorem log_S (u : ℤ) :
    log (p.centers u (.five (.aux true))) ≤ (70+2*p.l)*M := by
  change log ↑(centerUnit p.k * P p.y p.l / p.D) ≤ _
  refine (log_mono_nat (Nat.div_le_self _ _)).trans ?_
  have hu : 0 < centerUnit p.k := Nat.pow_pos (Nat.lcmUpto_pos _) (n:=2)
  rw [log_nat_mul hu (P_pos _ _)]
  have h₁ := log_add_le_max p.y p.l h.lpos
  rw [max_eq_left (log_mono_nat h.ylarge)] at h₁
  have h₂ : log ↑(p.y + p.l) ≤ 2*M := by
    have hk : (1:ℝ) ≤ p.k := Nat.one_le_cast.mpr h.kpos
    linarith only [h₁, h.logY, h.m_ge, hk, log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  linarith only [h.log_unit, log_P_le p.y p.l,
    mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg p.l)]


theorem log_quotient (hu : |u| ≤ (p.k : ℤ)) (i : Cell L J) :
    log (p.entries u (.quo i)) ≤ entryAllowance L J p.l p.b * M := by
  have hi : i.1.val*p.Bx ≤ L*p.k := Nat.mul_le_mul (Nat.le_of_lt_succ i.1.isLt) h.bx_le
  have hv : p.X₀ u - 1 ≤ p.x+p.k := (Nat.sub_le _ _).trans (h.adm.offset_bounds hu).1
  have hp : p.part u i ≤ p.B₀ * binom (p.X₀ u - 1) (i.1.val*p.Bx) := by
    unfold Params.part
    split_ifs
    · exact Nat.mul_pos h.adm.clearing (binom_pos _ _)
    · exact le_rfl
  have h₁ : p.entries u (.quo i) ≤ p.D^p.b *
      (p.B₀ * binom (p.X₀ u - 1) (i.1.val*p.Bx) * p.θ^(i.2.val*p.Bθ)) := by
    refine (Nat.div_le_self (p.dividend u i) _).trans ?_
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hp)
  have h₂ : (i.2.val * p.Bθ : ℕ) * log p.θ ≤ 2*J*M := by
    have ht : p.Bθ * ω ≤ 1 := by linarith only [h.bt_cost,h.gsmall]
    have ht' := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg i.2.val)
    have hu' : (i.2.val : ℝ) ≤ J := Nat.cast_le.mpr (Nat.le_of_lt_succ i.2.isLt)
    rw [Nat.cast_mul]
    linarith only [mul_le_mul_of_nonneg_left h.radixUpper (show 0 ≤ (i.2.val : ℝ)*p.Bθ by positivity),
      mul_le_mul_of_nonneg_right ht' h.m_pos.le,
      mul_le_mul_of_nonneg_right hu' h.m_pos.le]
  refine (log_mono_nat h₁).trans ?_
  have hB := Nat.mul_pos h.adm.clearing (binom_pos (p.X₀ u - 1) (i.1.val*p.Bx))
  have ht := Nat.pow_pos h.adm.radix (n:=i.2.val*p.Bθ)
  rw [log_nat_mul (Nat.pow_pos p.D_pos) (Nat.mul_pos hB ht),
    log_nat_mul hB ht,log_nat_mul h.adm.clearing (binom_pos _ _),log_nat_pow,log_nat_pow]
  unfold entryAllowance
  linarith only [h.log_numerator hv hi,h₂,mul_le_mul_of_nonneg_left h.logD (Nat.cast_nonneg p.b),
    h.logB,h.m_pos,mul_nonneg (Nat.cast_nonneg p.l) h.m_pos.le]

theorem log_remainder (hu : |u| ≤ (p.k : ℤ)) (i : Cell L J) :
    log (p.entries u (.rem i)) ≤ (lead p M+ω)*M := by
  have hX := (h.adm.offset_bounds hu).1
  have hn : p.k ≤ p.n := h.degree.symm ▸ Nat.le_mul_of_pos_left _ h.positive
  have hr := log_mono_nat (h.adm.rem_lt u i).le
  have ht : log (p.t₀ u) ≤ (lead p M+ω)*M := by
    have hs := log_binom_target_upper h.kpos h.xge hn h.degree.le
      (show p.X₀ u ≤ p.x+p.n by omega)
    rw [Params.t₀, Params.tx,log_nat_mul (Nat.mul_pos h.adm.clearing (binom_pos _ _))
      (Nat.pow_pos h.adm.y),log_nat_mul h.adm.clearing (binom_pos _ _),
      log_nat_pow,add_mul,h.lead_mass]
    linarith only [hs,h.clearing,h.targetError,mul_pos h.ωpos h.m_pos]
  exact hr.trans ht

theorem fits (hu : |u| ≤ (p.k : ℤ)) (e : Entry L J) :
    p.entries u e < p.θ ^ lengths ω (yWeight p M) (dWeight p M)
      (lead p M) (entryAllowance L J p.l p.b) e := by
  cases e with
  | Y =>
    apply within_digits h.m_pos h.ωpos h.adm.radix h.radixLower
    change log p.y ≤ _
    rw [add_mul,h.y_mass]
    exact le_add_of_nonneg_right (mul_nonneg h.ωpos.le h.m_pos.le)
  | D =>
    apply within_digits h.m_pos h.ωpos h.adm.radix h.radixLower
    change log p.D ≤ _
    rw [add_mul,h.d_mass]
    exact le_add_of_nonneg_right (mul_nonneg h.ωpos.le h.m_pos.le)
  | R =>
    apply within_digits h.m_pos h.ωpos h.adm.radix h.radixLower
    exact (h.log_R hu).trans (mul_le_mul_of_nonneg_right
      ((allowance_big _ _ _ _).trans (le_add_of_nonneg_right h.ωpos.le)) h.m_pos.le)
  | S =>
    apply within_digits h.m_pos h.ωpos h.adm.radix h.radixLower
    refine (h.log_S u).trans (mul_le_mul_of_nonneg_right ?_ h.m_pos.le)
    linarith only [allowance_100 L J p.l p.b,h.ωpos, Nat.cast_nonneg (α:=ℝ) p.b,
      Nat.cast_nonneg (α:=ℝ) J]
  | rem i =>
    exact within_digits h.m_pos h.ωpos h.adm.radix h.radixLower (h.log_remainder hu i)
  | quo i =>
    exact within_digits h.m_pos h.ωpos h.adm.radix h.radixLower
      ((h.log_quotient hu i).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right h.ωpos.le) h.m_pos.le))

end Regime

end Consecutive.Final.Fixed

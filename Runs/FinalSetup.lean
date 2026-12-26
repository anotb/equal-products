module

public import Runs.FinalEntries

/-! # Constructing the complete finite fixed detector setup -/

@[expose] public section
noncomputable section

namespace Consecutive.Final.Fixed

open Ratio Real Filter Realize Detect WittGrid

def code (p : Params) (ω M : ℝ) (L J : ℕ) : Entry L J → ℕ :=
  lengths ω (yWeight p M) (dWeight p M) (lead p M) (entryAllowance L J p.l p.b)

def allowance (p : Params) (L J : ℕ) := entryAllowance L J p.l p.b + 3

variable {p : Params} {N L J m A C W : ℕ} {ω g M : ℝ}

namespace Regime

variable (h : Regime p N ω g M)
include h

theorem code_y (L J : ℕ) :
    code p ω M L J .Y * ω ≤ yWeight p M + 3*ω :=
  digitsFor_upper h.ωpos h.y_nonneg

theorem code_d (L J : ℕ) :
    code p ω M L J .D * ω ≤ dWeight p M + 3*ω :=
  digitsFor_upper h.ωpos h.d_nonneg

theorem code_r (i : Cell L J) :
    code p ω M L J (.rem i) * ω ≤ residual p M ω :=
  digitsFor_upper h.ωpos h.lead_nonneg

theorem allowance_code (L J : ℕ) :
    digitsFor ω (entryAllowance L J p.l p.b) * ω ≤ allowance p L J := by
  have hu := allowance_big L J p.l p.b
  refine (digitsFor_upper h.ωpos (le_trans (by norm_num : (0 : ℝ) ≤ 100) hu)).trans ?_
  unfold allowance
  linarith only [h.wsmall]

theorem code_q (i : Cell L J) :
    code p ω M L J (.quo i) * ω ≤ allowance p L J := h.allowance_code L J

theorem budget (L J : ℕ) (hp : FixedParameters p.l m A p.b C W p.m)
    (hω : 6*((denExp m W : ℝ)+p.b+p.m+1)*ω ≤ g) :
    FixedBudget A p.b p.k p.l p.n N p.m m W p.Bx p.Bθ
      (rawWeight (code p ω M L J) (xWeight p M) ω) (xWeight p M) ω (yWeight p M) ω
      (gain p M) g (residual p M ω) (allowance p L J) (allowance p L J) := by
  have hr : 100 ≤ allowance p L J := (allowance_big L J p.l p.b).trans
    (le_add_of_nonneg_right (by norm_num))
  refine ⟨hp.size,h.kpos,h.degree.symm ▸ Nat.le_mul_of_pos_left _ h.positive,h.degree.le,
    hp.cap,h.gpos,h.gsmall,hω,rfl,h.xsmall,le_rfl,le_rfl,h.xlower,h.x_upper,
    h.ylower,by linarith only [h.yupper,h.ωpos],h.code_y L J,
    (h.code_y L J).trans h.yupper,?_,?_,?_,le_rfl,h.bx_cost,h.bt_cost,
    rawWeight_nonneg _ h.x_nonneg h.ωpos.le,by linarith only [hr],?_,
    h.allowance_code L J,h.allowance_code L J,le_rfl⟩
  · change p.b * (code p ω M L J .D * ω) ≤ _
    unfold gain
    linarith only [mul_le_mul_of_nonneg_left (h.code_d L J) (Nat.cast_nonneg p.b)]
  · have he : 10 * (p.b : ℝ) = 9 * (A : ℝ) := by exact_mod_cast hp.exponent
    unfold gain
    linarith only [he,mul_le_mul_of_nonneg_left h.dlower (Nat.cast_nonneg p.b),
      Nat.cast_nonneg (α:=ℝ) A]
  · unfold gain
    linarith only [mul_le_mul_of_nonneg_left h.dupper (Nat.cast_nonneg p.b)]
  · change code p ω M L J .D * ω ≤ _
    linarith only [h.code_d L J,h.dupper,h.wsmall,hr]

theorem setup (hp : FixedParameters p.l m A p.b C W p.m)
    (hω : 6*((denExp m W : ℝ)+p.b+p.m+1)*ω ≤ g)
    (hk : 51 ≤ p.k) (hz : p.m ≤ p.k) (hN : N = leadingScale p.m) :
    let L := firstCount g N p.m
    let J := secondCount g p.m
    FixedSetup p m A C W N (code p ω M L J)
      (xWeight p M) (yWeight p M) ω (gain p M) g (residual p M ω)
      (allowance p L J) (allowance p L J) := by
  intro L J
  refine ⟨hp,h.adm,hk,hz,?_,?_,?_,fun _ => h.code_r _,fun _ => h.code_q _,h.budget L J hp hω⟩
  · rw [leading_eq,h.degree,hN]
  · rw [h.degree,h.xwidth]
    exact first_coverage h.gpos h.first N p.m
  · rw [h.twidth]
    apply second_coverage h.gpos h.ωpos h.small
    linarith only [h.code_y L J,h.yupper]

theorem targets (L J : ℕ) :
    ∃ T : ℤ → Slot (code p ω M L J) → ℤ, ∀ u, |u| ≤ (p.k : ℤ) → Target p u (T u) := by
  have hsel (u : ℤ) : ∃ z : Slot (code p ω M L J) → ℤ,
      |u| ≤ (p.k : ℤ) → Target p u z := by
    by_cases hu : |u| ≤ (p.k : ℤ)
    · obtain ⟨z,hz⟩ := exists_target (p:=p) (u:=u) (len:=code p ω M L J) h.adm.radix
        (h.fits hu)
      exact ⟨z,fun _ => hz⟩
    · exact ⟨fun _ => 0,fun hh => (hu hh).elim⟩
  choose T hT using hsel
  exact ⟨T,hT⟩

end Regime

end Consecutive.Final.Fixed

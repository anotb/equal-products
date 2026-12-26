module

public import Runs.HighLabelsEntries

/-!
# Target labels with a priori lengths in terms of the real height bounds
-/

@[expose] public section
noncomputable section
namespace Consecutive.HighLabels

open MvPolynomial WittGrid WittGrid.Five

variable {ι : Type}

open Real

variable {Λ : Type} {a : Data ι} {X : Bool → ℕ} {u : Λ → Bool → ℤ} {D : ℕ}
  {ω M U g : ℝ} {R : Entry ι → ℝ}

theorem exists_family_at_scale (hω : 0 < ω) (hM : 0 < M) (hR : ∀ e, 0 ≤ R e)
    (hD : ∀ i, D ∣ Ratio.P (X i) (a.k i)) (hd : log D ≤ R divSlot * M)
    (hk : ∀ i, 0 < a.k i)
    (hx : ∀ i, 3*a.k i+1 ≤ X i)
    (hu : ∀ l i, |u l i| ≤ a.k i)
    (hU : ∀ i, (a.k i:ℝ)*log (X i) ≤ U*M)
    (ha : ∀ i, 10*U ≤ R (auxSlot i))
    (hq : ∀ i, a.b * (R divSlot * M) +
      a.e i false * (2*log (X false)) + a.e i true * (2*log (X true)) ≤ R (quoSlot i)*M)
    (ht : ∀ l, eval (node X u l) a.t ≠ 0)
    (hr : ∀ l i, |(eval (node X u l) a.t:ℝ)| ≤ exp ((R (remSlot i)+ω)*M)) :
    ∃ x, Family a (fun e => length ω (R e)) D X u (base ω M) x := by
  refine exists_family (fun _ => length_pos ..) (base_pos ..) hD hu (fun l e => ?_)
  apply room hω hM (hR e)
  let R' : Entry ι → ℝ
    | some (.inr (false,i)) => R (remSlot i)+ω
    | e => R e
  have hb : ∀ e, R' e ≤ R e+ω := by
    rintro (_|i|⟨i,j⟩)
    · exact le_add_of_nonneg_right hω.le
    · exact le_add_of_nonneg_right hω.le
    cases i
    · exact le_rfl
    · exact le_add_of_nonneg_right hω.le
  refine (raw_target_bound (X:=X) (R:=R') (a:=a) hM.le hd hk hx (hu l) hU ha hq (ht l)
    (hr l) e).trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (hb e) hM.le))

variable {L J k l b B B' : ℕ} {t : MvPolynomial Bool ℤ}

theorem powers_budget {d c : ℝ} (hm : 0 ≤ M) (hg : 0 ≤ g)
    (hx : B * log (X false) ≤ g*M) (hy : B' * log (X true) ≤ g*M)
    (h : b*d + 2*((L:ℝ)+J)*g ≤ c) (i : Index L J) :
    b * (d*M) + (exponent L J B B' i false:ℝ) * (2*log (X false)) +
      (exponent L J B B' i true:ℝ) * (2*log (X true)) ≤ c*M := by
  have hi : (i.1.val:ℝ) ≤ L := Nat.cast_le.mpr (Nat.le_of_lt_succ i.1.isLt)
  have hj : (i.2.val:ℝ) ≤ J := Nat.cast_le.mpr (Nat.le_of_lt_succ i.2.isLt)
  have ha := (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg i.1.val)).trans
    (mul_le_mul_of_nonneg_right hi (mul_nonneg hg hm))
  have hb := (mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg i.2.val)).trans
    (mul_le_mul_of_nonneg_right hj (mul_nonneg hg hm))
  simp only [exponent, Bool.false_eq_true, ↓reduceIte, Nat.cast_mul]
  linarith only [ha,hb,mul_le_mul_of_nonneg_right h hm]

theorem exists_grid_family {R : Entry (Index L J) → ℝ}
    (hω : 0 < ω) (hM : 0 < M) (hR : ∀ e, 0 ≤ R e)
    (hD : ∀ i, D ∣ Ratio.P (X i) ((grid L J k l b B B' t).k i))
    (hd : log D ≤ R divSlot*M)
    (hk : ∀ i, 0 < (grid L J k l b B B' t).k i)
    (hx : ∀ i, 3*(grid L J k l b B B' t).k i+1 ≤ X i)
    (hu : ∀ r i, |u r i| ≤ (grid L J k l b B B' t).k i)
    (hU : ∀ i, ((grid L J k l b B B' t).k i:ℝ)*log (X i) ≤ U*M)
    (ha : ∀ i, 10*U ≤ R (auxSlot i))
    (hg : 0 ≤ g) (hx' : B * log (X false) ≤ g*M) (hy' : B' * log (X true) ≤ g*M)
    (hq : ∀ i, b*R divSlot + 2*((L:ℝ)+J)*g ≤ R (quoSlot i))
    (ht : ∀ r, eval (node X u r) t ≠ 0)
    (hr : ∀ r i, |(eval (node X u r) t:ℝ)| ≤ exp ((R (remSlot i)+ω)*M)) :
    ∃ x, Family (grid L J k l b B B' t) (fun e => length ω (R e)) D X u (base ω M) x :=
  exists_family_at_scale hω hM hR hD hd hk hx hu hU ha
    (fun i => powers_budget hM.le hg hx' hy' (hq i) i) ht hr

end Consecutive.HighLabels

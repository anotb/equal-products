module

public import Runs.WittBoxes
public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount.Substitution
import all OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount.Substitution
import OAI.NumberTheory.Vojta.Geometry.WittTransition.Filtration

/-!
# The low base-exponent test

For each translation, truncate the translated polynomial at total base
exponent 200 B. The high part needs no tests at all. On the low part we
test atypical rows before and after sharing the common factor.
-/

@[expose] public section
noncomputable section

namespace Consecutive.WittGrid

open MvPolynomial OAI.NumberTheory.ABC.Witt
open OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
open OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
open Finsupp (weight)

variable {p m B : ℕ} {K : Type} [Field K]

def small (B : ℕ) (e : Exps Bool (m+1)) : Prop :=
  e (false,0) + e (true,0) < 200 * B

def regular (p B : ℕ) (e : Exps Bool (m+1)) : Prop :=
  ∀ i : Bool, |rowWt p i (above e) - 100 * B| ≤ B

variable [Fact p.Prime] {f : WP Bool (m+1) K}

/-- Translation by constants does not increase shifted energy. -/
theorem shift_en [CharP K p] {d : ℝ} (hf : Deg (en p) d f) (z : Bool → W p (m+1) K) :
    Deg (en p) d (shift z f) := by
  refine F_waeval hf fun i => F.add ?_ (F_wx i)
  intro h
  rw [W.slot_map, zero_add]
  exact Deg.C (mul_nonneg (allowance.nonneg _) (by positivity))

def shared (p : ℕ) [Fact p.Prime] :
    WP Bool (m+1) K →ₐ[K] WP Bool (m+1) K :=
  share p false (fun _ => 1)

theorem shared_high (hf : OnSupp (fun e => ¬small B e) f) :
    Low (baseWt false) (200*B) (shared p f) := by
  let base : Bool × Fin (m+1) → ℝ := fun a => if a.2 = 0 then 1 else 0
  have h : Low base (200*B) f := by
    intro e he
    have h' : 200 * B ≤ e (false,0) + e (true,0) := le_of_not_gt (hf e he)
    simp [base, Finsupp.weight_apply, Finsupp.sum_fintype, Fintype.sum_prod_type]
    rw [add_comm]
    exact_mod_cast h'
  unfold shared share
  refine h.waeval fun i j => ?_
  by_cases hj : j = 0
  · subst j
    rw [show base (i,0) = 1 by simp [base], ← W.base_apply]
    rw [map_mul, pow_one, base_wx]
    apply Low.mul_right
    · exact Low.X (by simp [baseWt])
    · intro a
      unfold baseWt
      split <;> simp
  · rw [show base (i,j) = 0 by simp [base,hj]]
    exact Low.any (fun a => by unfold baseWt; split <;> simp)

/-- The multiplier W enters only the second row in (H, HW). -/
theorem shared_y {d : ℝ} (hf : Deg (row p true) d f) :
    Deg (row p true) d (shared p f) := by
  let v : Bool → ℝ := fun i => if i = true then 1 else 0
  unfold shared share
  unfold row at *
  refine hf.waeval_scaled fun i => ?_
  change WDeg (scaledWt p v) (v i)
    (wx (p:=p) (s:=m+1) (R:=K) false ^ 1 * (if i = false then 1 else wx i))
  rw [pow_one, ← zero_add (v i)]
  apply WDeg.mul
  · exact WDeg.wx_scaled (v := v) (i:=false)
  · cases i
    · exact WDeg.one
    · exact WDeg.wx_scaled (v := v) (i:=true)

omit [Fact p.Prime] in
/-- Typical positive parts below the cutoff have bounded W-degree. -/
theorem small_y (hf : OnSupp (small B) f) (hr : OnSupp (regular p B) f) :
    Deg (row p true) (301*B) f := by
  intro e he
  rw [row_weight]
  have hh : (e (false,0) : ℝ) + e (true,0) < 200 * (B:ℝ) := by
    exact_mod_cast (hf _ he : e (false,0) + e (true,0) < 200 * B)
  linarith only [hh, (abs_le.mp (hr e he true)).2, Nat.cast_nonneg (α:=ℝ) (e (false,0))]

/-- The H-weight after sharing is at least the sum of both lower bounds. -/
theorem shared_row (hr : OnSupp (regular p B) f) :
    Low (row p false) (198*B) (shared p f) := by
  refine low_share false ?_
  intro e he
  rw [scaledWt_above]
  simp
  linarith only [(abs_le.mp (hr e he true)).1, (abs_le.mp (hr e he false)).1,
    Nat.cast_nonneg (α:=ℝ) (e (false,0)), Nat.cast_nonneg (α:=ℝ) (e (true,0))]

/-- The same finite coefficient test is used before and after sharing. -/
def test (p B : ℕ) [Fact p.Prime] (z : Bool → W p (m+1) K) :
    Bool → WP Bool (m+1) K →ₗ[K] WP Bool (m+1) K
  | false => (shift z).toLinearMap
  | true => (shared p).toLinearMap.comp ((keep (small B)).comp (shift z).toLinearMap)

/-- Coefficients in a box of atypical positive parts control the two-stage test.
No condition is imposed on the far tails of the translated polynomial. -/
theorem low_of_tests [CharP K p] (hB : 0 < B)
    {cut : ℝ} {V : Finset (Exps Bool (m+1))}
    (hV : ∀ e : Exps Bool (m+1), weight (en p) e ≤ cut →
      e (false,0) < 400*B → e (true,0) < 400*B → e ∈ V ∨ regular p B e)
    (z : Bool → W p (m+1) K) (hf : Deg (en p) cut f)
    (hkill : ∀ i : Bool, ∀ e ∈ V, (test p B z i f).coeff e = 0) :
    Low (baseWt false) (97*B) (shared p (shift z f)) := by
  let F := shift z f
  let L := keep (small B) F
  have hFen : Deg (en p) cut F := shift_en hf z
  have hLen : Deg (en p) cut L := OnSupp.keep hFen _
  have hsmall : OnSupp (small B) L := onSupp_keep _ _
  have hreg : OnSupp (regular p B) L := by
    intro e he
    have hc := hsmall _ he
    unfold small at hc
    apply (hV e (hLen _ he) (by omega) (by omega)).resolve_left
    exact fun h => mem_support_iff.mp (mem_support_keep.mp he).1 (hkill false e h)
  have hLo : Low (baseWt false) (97*B) (shared p L) := by
    have hy := shared_y (small_y hsmall hreg)
    have hrow := shared_row hreg
    have hen : Deg (en p) cut (shared p L) := en_share false _ hLen
    intro e he
    have hx : 198 * (B:ℝ) ≤ weight (row p false) e := hrow e he
    rw [row_weight] at hx
    have hw : (e (true,0) : ℝ) < 400 * B := by
      have h0 := nsmul_le_weight
        (scaledWt_nonneg (σ:=Bool) (s:=m+1) p
          (v:=fun j => if j = true then 1 else 0) (fun _ => by split <;> simp)) e (true,0)
      simp only [scaledWt, ↓reduceIte, wt, Fin.val_zero, pow_zero,
        nsmul_eq_mul, mul_one] at h0
      have hpos : (0 : ℝ) < B := Nat.cast_pos.mpr hB
      exact h0.trans_lt ((hy _ he).trans_lt (by linarith))
    simp [baseWt, Finsupp.weight_apply, Finsupp.sum_fintype]
    by_contra! h
    have hd : (e (false,0) : ℝ) < 400 * B := by linarith
    have hr := (hV e (hen _ he) (by exact_mod_cast hd) (by exact_mod_cast hw)).resolve_left
      (fun h' => mem_support_iff.mp he (hkill true e h'))
    linarith only [hx, h, (abs_le.mp (hr false)).2]
  have hHi := shared_high (p:=p) (onSupp_sub_keep (small B) F)
  have hsum := (hHi.mono (show (97:ℝ)*B ≤ 200*B by gcongr; norm_num)).add hLo
  simpa only [L, F, map_sub, sub_add_cancel] using hsum

end Consecutive.WittGrid

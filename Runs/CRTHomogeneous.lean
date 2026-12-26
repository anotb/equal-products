module

public import Runs.WittLocal
public import Runs.CRTAssemble

/-!
# Homogeneous parts of the local polynomial

The common-denominator substitution is multiplication of both Witt
vectors by the same Teichmüller element. Splitting by total weight
keeps the jet cancellation intact and allows this factor to be cleared
without introducing rational functions.
-/

@[expose] public section
noncomputable section
namespace Consecutive.WittGrid.CRT
open Finset MvPolynomial OAI.NumberTheory.ABC.Witt
open Finsupp (weight)

variable {p s : ℕ} [Fact p.Prime] [NeZero s] {K : Type} [Field K]

/-- CSymbols for the divisor, the two quotients and the two remainders. -/
inductive CSym
  | divisor
  | quotient (i : Bool)
  | remainder (i : Bool)
  deriving DecidableEq
open CSym

/-- Cost used for the local low-weight condition. -/
def charge (p : ℕ) : CSym × Fin s → ℝ
  | (divisor, j) => if j.val = 0 then 1 else 0
  | (quotient _, _) => 0
  | (remainder _, j) => ((s:ℝ) + 2) * (p:ℝ) ^ j.val

/-- Grading by total weight in the four quotient and remainder vectors. -/
def balance (p : ℕ) : CSym × Fin s → ℝ :=
  scaledWt p (fun i => match i with
    | divisor => 0
    | _ => 1)

/-- The weight in the two remainders alone. -/
def remWeight (p : ℕ) : CSym × Fin s → ℝ :=
  scaledWt p (fun i => match i with
    | remainder _ => 1
    | _ => 0)

/-- Image of the local polynomial before clearing complementary factors. -/
def raw (p : ℕ) [Fact p.Prime] : WP Bool s K →ₐ[K] WP CSym s K :=
  waeval (p := p) fun j => wx divisor * wx (quotient j) + wx (remainder j)

omit [NeZero s] [Fact p.Prime] in
theorem charge_nonneg (x : CSym × Fin s) : 0 ≤ charge p x := by
  rcases x with ⟨_|i|i, j⟩ <;> simp [charge] <;> positivity

theorem charge_base : Low (charge p) 1 (W.base (wx (p := p) (s := s) (R := K) divisor)) :=
  by rw [base_wx]; exact Low.X (by simp [charge])

omit [NeZero s] [Fact p.Prime] in
theorem charge_remainder (i : Bool) :
    WLow (charge p) ((s:ℝ) + 2) (wx (p := p) (s := s) (R := K) (remainder i)) :=
  fun _ => Low.X le_rfl

theorem raw_low [CharP K p] {b : ℕ} {z : Bool → W p s K} {f : WP Bool s K}
    (hl : Local p b z f) {a : Bool × Fin s →₀ ℕ}
    (ha : weight (wt p) a ≤ 4 * s * (p:ℝ)^(s-1)) :
    Low (charge p) ((b + (s + 2) + 1) * (p:ℝ)^(s-1))
      (raw p (shift z (invDeriv p a f))) :=
  hl a ha charge_nonneg charge_base charge_remainder

omit [NeZero s] in
theorem raw_homog {f : WP Bool s K} {d : ℝ} (h : Homog (wt p) d f) :
    Homog (balance p) d (raw p f) := by
  let v : CSym → ℝ := fun i => match i with
    | divisor => 0
    | _ => 1
  refine h.waeval_wt fun i => WHomog.add ?_ (WHomog.wx_scaled (v := v))
  have hmul := (WHomog.wx_scaled (p := p) (s := s) (R := K) (v := v) (i := divisor)).mul
    (WHomog.wx_scaled (i := quotient i))
  exact WHomog.of (hmul.deg.mono (by simp [v])) (hmul.low.mono (by simp [v]))

omit [NeZero s] in
theorem raw_degree {f : WP Bool s K} {d : ℝ} (h : Deg (wt p) d f) :
    Deg (wt p) (2 * d) (raw p f) := by
  refine (h.scaled (c := 2) (by norm_num)).waeval fun i j => ?_
  have hx : WDeg (wt p) 2 (wx (p := p) (s := s) (R := K) divisor *
      wx (quotient i) + wx (remainder i)) :=
    WDeg.add ((WDeg.wx.mul WDeg.wx).mono (by norm_num)) (WDeg.wx.mono (by norm_num))
  exact hx j

section Keep
variable {σ : Type} {g : MvPolynomial σ K} {w : σ → ℝ} {b d : ℝ}

theorem filter_homog (h : Homog w d g) :
    keep (fun m => weight w m = b) g = if d = b then g else 0 := by
  ext m
  rw [coeff_keep]
  by_cases hm : m ∈ g.support
  · rw [h m hm]
    by_cases he : d = b <;> simp [he]
  · rw [notMem_support_iff.mp hm]
    by_cases he : d = b <;> simp [he, notMem_support_iff.mp hm]

omit [NeZero s] in
theorem raw_keep (f : WP Bool s K) (d : ℝ) :
    raw p (keep (fun m => weight (wt p) m = d) f) =
      keep (fun m => weight (balance p) m = d) (raw p f) := by
  classical
  rw [f.as_sum]
  simp only [map_sum]
  refine sum_congr rfl fun m _ => ?_
  have h : Homog (wt p) (weight (wt p) m) (monomial m (f.coeff m)) :=
    Homog.monomial rfl
  rw [filter_homog h, filter_homog (raw_homog h)]
  split <;> simp

end Keep

/-- Integral weight of one monomial, used for taking powers. -/
def order (p : ℕ) {σ : Type} (m : σ × Fin s →₀ ℕ) : ℕ :=
  weight (fun i => p^i.2.val) m

omit [NeZero s] [Fact p.Prime] in
theorem order_cast {σ : Type} (m : σ × Fin s →₀ ℕ) :
    (order p m : ℝ) = weight (wt p) m := by
  simp only [order, ← weight_natCast, Nat.cast_pow]
  rfl

omit [NeZero s] in
theorem aeval_teich {σ R : Type} [CommRing R] [Algebra K R]
    {f : WP σ s K} {d : ℕ} (h : Homog (wt p) d f) (t : R) (u : σ → W p s R) :
    waeval (fun i => W.teich t * u i) f = t ^ d * waeval u f := by
  classical
  rw [f.as_sum, map_sum, map_sum, Finset.mul_sum]
  refine sum_congr rfl fun m hm => ?_
  have he : order p m = d := Nat.cast_injective (R := ℝ) ((order_cast m).trans (h m hm))
  rw [waeval_monomial, waeval_monomial]
  simp_rw [W.slot_teich_mul, mul_pow, Finsupp.prod_mul]
  have hpow : (m.prod fun i k => (t ^ p ^ i.2.val) ^ k) = t ^ d := by
    simp only [← he, order, Finsupp.weight_apply, Finsupp.sum, Finsupp.prod,
      Finset.prod_pow_eq_pow_sum, smul_eq_mul, ← pow_mul, mul_comm]
  rw [hpow, mul_left_comm]

end Consecutive.WittGrid.CRT

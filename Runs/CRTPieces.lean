module

public import Runs.CRTLowSplit

/-!
# Removing large base powers before substitution

Any homogeneous part of small total weight can be substituted in
full. For every larger monomial, only a bounded product of base slots
is substituted. This keeps the clearing exponent independent of the
number of grid points.
-/

@[expose] public section
noncomputable section
namespace Consecutive.WittGrid.CRT
open Finset MvPolynomial OAI.NumberTheory.ABC.Witt
open Finsupp (weight)

variable {p s : ℕ} [Fact p.Prime] [NeZero s] {K : Type} [Field K]
open CSym
variable {t Q : ℕ} {dx dy E : ℝ} {f : WP Bool s K}

/-- Bounds for a factor which stays in the original variables. -/
structure Bounds (p : ℕ) (dx dy E : ℝ) (f : WP Bool s K) : Prop where
  x : Deg (row p false) dx f
  y : Deg (row p true) dy f
  en : Deg (energy p) E f

omit [NeZero s] [Fact p.Prime] in
theorem Bounds.keep (h : Bounds p dx dy E f) (c : (Bool × Fin s →₀ ℕ) → Prop) :
    Bounds p dx dy E (keep c f) :=
  ⟨h.x.keep _, h.y.keep _, h.en.keep _⟩

omit [NeZero s] [Fact p.Prime] in
theorem Bounds.submonomial (h : Bounds p dx dy E f) {m q : Bool × Fin s →₀ ℕ}
    (hm : m ∈ f.support) (hq : q ≤ m) (a : K) :
    Bounds p dx dy E (monomial q a) := by
  have hn (b : Bool) : ∀ i : Bool × Fin s, 0 ≤ row p b i :=
    scaledWt_nonneg _ (by intro i; split <;> simp)
  exact ⟨Deg.monomial ((weight_monotone (hn false) hq).trans (h.x _ hm)),
    Deg.monomial ((weight_monotone (hn true) hq).trans (h.y _ hm)),
    Deg.monomial ((weight_monotone (energy_nonneg _) hq).trans (h.en _ hm))⟩

omit [Fact p.Prime] in
theorem base_exponents (m : Bool × Fin s →₀ ℕ) :
    weight (wt p) m ≤ (m (false,0) : ℝ) + m (true,0) + weight (energy p) m := by
  let h : Bool × Fin s → ℝ := Pi.single (false,0) 1 + Pi.single (true,0) 1 + energy p
  have hi : ∀ i : Bool × Fin s, wt p i ≤ h i := by
    rintro ⟨b,j⟩
    by_cases hj : j = 0
    · subst j; cases b <;> simp [h, wt, energy]
    · have hp : 1 ≤ (j.val : ℝ) :=
        Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr (fun e => hj (Fin.ext e)))
      simpa [h, Pi.single_apply, hj, energy] using
        (le_mul_of_one_le_left (wt_nonneg p (b,j)) hp)
  simpa only [h, weight_add, Finsupp.weight_single_index, nsmul_eq_mul, mul_one]
    using weight_mono hi m

theorem raw_base_power (b : Bool) (t : ℕ) :
    Low (charge p) t (raw p ((X (b,0) : WP Bool s K) ^ t)) := by
  rw [map_pow]
  have hz : Low (charge p) 1 (raw p (X (b,0) : WP Bool s K)) := by
    rw [raw, waeval_X, ← W.base_apply, map_add, map_mul, base_wx, base_wx, base_wx]
    exact Low.add ((Low.X (by simp [charge] : (1:ℝ) ≤ charge p (divisor, (0 : Fin s)))).mul_right
      charge_nonneg) (Low.X (by simp [charge]; linarith [Nat.cast_nonneg (α := ℝ) s]))
  simpa only [mul_one] using hz.pow t

/-- A large monomial contains a homogeneous, locally admissible
factor of weight exactly t, made of base slots only. -/
theorem large_piece (hf : Bounds p dx dy E f) (ht : t + E ≤ (Q:ℝ))
    {m : Bool × Fin s →₀ ℕ} (hm : m ∈ f.support)
    (hbig : (Q:ℝ) < weight (wt p) m) (c : K) :
    ∃ u v : WP Bool s K, monomial m c = u * v ∧ Bounds p dx dy E u ∧
      Homog (wt p) t v ∧ Low (charge p) t (raw p v) := by
  have he : weight (energy p) m ≤ E := hf.en m hm
  have ht' : t ≤ m (false,0) + m (true,0) := by
    have : (t:ℝ) ≤ (m (false,0) : ℝ) + m (true,0) := by
      linarith only [ht, he, hbig, base_exponents (p := p) m]
    exact_mod_cast this
  let a := min t (m (false,0))
  let b := t - a
  have hab : a + b = t := by unfold b a; omega
  let q := Finsupp.single (false,(0 : Fin s)) a + Finsupp.single (true,(0 : Fin s)) b
  have hq : q ≤ m := by
    rintro ⟨i,j⟩
    by_cases hj : j = 0
    · subst j; cases i <;> simp [q, b, a]; omega
    · simp [q, hj]
  refine ⟨monomial (m-q) c, X (false,0)^a * X (true,0)^b, ?_,
    hf.submonomial hm tsub_le_self _, ?_, ?_⟩
  · rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, monomial_mul_monomial]
    change monomial m c = monomial (m-q+q) _
    rw [tsub_add_cancel_of_le hq, mul_one, mul_one]
  · have h (i : Bool) : Homog (wt p) 1 (X (i,0) : WP Bool s K) := Homog.X (by simp [wt])
    simpa only [mul_one, ← Nat.cast_add, hab] using
      ((h false).pow a).mul ((h true).pow b)
  · rw [map_mul]
    simpa only [← Nat.cast_add, hab] using
      (raw_base_power (p := p) (s := s) (K := K) false a).mul (raw_base_power true b)

omit [NeZero s] [Fact p.Prime] in
theorem pieces_sum (p : ℕ) (f : WP Bool s K) :
    (∑ n ∈ f.support.image (order p),
      keep (fun m => weight (wt p) m = (n:ℝ)) f) = f := by
  classical
  ext m
  rw [coeff_sum, sum_eq_single (order p m)]
  · rw [coeff_keep, order_cast, ite_eq_left rfl]
  · intro n _ hn
    rw [coeff_keep, ite_eq_right]
    exact fun he => hn (Nat.cast_injective (R := ℝ) (he.symm.trans (order_cast m).symm))
  · intro hm
    have hm' : m ∉ f.support := fun h => hm (mem_image_of_mem _ h)
    rw [coeff_keep, notMem_support_iff.mp hm']
    simp

/-- It suffices to construct cleared representatives of the small
homogeneous pieces. The other factor can be left in place. -/
theorem pieces_induction (hf : Bounds p dx dy E f) (ht : t + E ≤ (Q:ℝ))
    (hx : 0 ≤ dx) (hy : 0 ≤ dy) (he : 0 ≤ E) (hl : Low (charge p) t (raw p f))
    (P : WP Bool s K → Prop) (h0 : P 0) (hadd : ∀ a b, P a → P b → P (a + b))
    (hpiece : ∀ (u v : WP Bool s K) (n : ℕ), n ≤ Q → Bounds p dx dy E u →
      Homog (wt p) n v → Low (charge p) t (raw p v) → P (u * v)) :
    P f := by
  classical
  have hsum {ι : Type} {I : Finset ι} {g : ι → WP Bool s K}
      (h : ∀ i ∈ I, P (g i)) : P (∑ i ∈ I, g i) := by
    induction I using Finset.induction_on with
    | empty => simpa using h0
    | @insert i I hi ih =>
      rw [sum_insert hi]
      exact hadd _ _ (h i (mem_insert_self ..)) (ih fun j hj => h j (mem_insert_of_mem hj))
  rw [← pieces_sum p f]
  refine hsum fun n _ => ?_
  let c := fun m : Bool × Fin s →₀ ℕ => weight (wt p) m = (n:ℝ)
  by_cases hn : n ≤ Q
  · rw [← one_mul (keep c f)]
    refine hpiece _ _ n hn ⟨Deg.one hx, Deg.one hy, Deg.one he⟩ (onSupp_keep _ _) ?_
    rw [raw_keep]
    exact hl.keep _
  · rw [(keep c f).as_sum]
    refine hsum fun m hm => ?_
    have hh : (Q:ℝ) < weight (wt p) m := by
      rw [(mem_support_keep.mp hm).2]
      exact Nat.cast_lt.mpr (lt_of_not_ge hn)
    obtain ⟨u,v,huv,hu,hv,hlow⟩ :=
      large_piece (hf.keep c) ht hm hh ((keep c f).coeff m)
    rw [huv]
    exact hpiece _ _ t (Nat.cast_le (α := ℝ) |>.mp
      ((le_add_of_nonneg_right he).trans ht)) hu hv hlow

end Consecutive.WittGrid.CRT

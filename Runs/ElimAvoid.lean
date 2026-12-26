module

public import Runs.ElimFactors

/-!
# Choosing a relatively prime linear combination

A line has at most one bad parameter for each prime divisor. This works
over finite fields admitting more distinct scalars than the bidegree.
-/

public section
namespace Consecutive.Elim
open MvPolynomial UniqueFactorizationMonoid

variable {F : Type*} [Field F] {N : ℕ} {P Q : MvPolynomial Bool F}

/-- Two bad parameters force the whole line into a principal ideal. -/
lemma bad_line {d : MvPolynomial Bool F} {x y : F} (hne : x ≠ y)
    (hx : d ∣ P + C x * Q) (hy : d ∣ P + C y * Q) : d ∣ P ∧ d ∣ Q := by
  have hl := dvd_sub hx hy
  rw [add_sub_add_left_eq_sub, ← sub_mul, ← map_sub] at hl
  have hunit : IsUnit (C (x-y) : MvPolynomial Bool F) :=
    IsUnit.map C (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne))
  have hq : d ∣ Q := hunit.dvd_mul_left.mp hl
  have h := dvd_sub hx (dvd_mul_of_dvd_right hq (C x))
  exact ⟨by simpa using h,hq⟩

lemma avoid_line (s : Finset (MvPolynomial Bool F))
    (h : ∀ p ∈ s, ¬ (p ∣ P ∧ p ∣ Q)) (hcard : s.card < N)
    {v : Fin N → F} (hv : Function.Injective v) :
    ∃ i, ∀ p ∈ s, ¬ p ∣ P + C (v i) * Q := by
  classical
  by_contra! hn
  choose d hd hdiv using hn
  let f (i : Fin N) : s := ⟨d i,hd i⟩
  have hlt : Fintype.card s < Fintype.card (Fin N) := by simpa using hcard
  obtain ⟨i,j,hij,hij'⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt
  have e : d i = d j := congrArg Subtype.val hij'
  exact h (d i) (hd i) (bad_line (hv.ne hij) (hdiv i) (e.symm ▸ hdiv j))

/-- A finite union of proper intersections with principal ideals misses
a member of V. -/
theorem avoid_finite (V : Submodule F (MvPolynomial Bool F)) (s : Finset (MvPolynomial Bool F))
    (h : ∀ p ∈ s, ∃ R ∈ V, ¬ p ∣ R) (hcard : s.card < N)
    {v : Fin N → F} (hv : Function.Injective v) :
    ∃ Q ∈ V, ∀ p ∈ s, ¬ p ∣ Q := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, V.zero_mem, by simp⟩
  | @insert p s hps ih =>
    obtain ⟨P,hP,hgood⟩ := ih (fun q hq => h q (by simp [hq]))
      (lt_of_le_of_lt (Finset.card_le_card (Finset.subset_insert p s)) hcard)
    obtain ⟨Q,hQ,hq⟩ := h p (by simp)
    have hboth : ∀ d ∈ insert p s, ¬ (d ∣ P ∧ d ∣ Q) := by
      intro d hd hdvd
      rcases Finset.mem_insert.mp hd with rfl | hd
      · exact hq hdvd.2
      · exact hgood d hd hdvd.1
    obtain ⟨i,hi⟩ := avoid_line _ hboth hcard hv
    exact ⟨P + C (v i)*Q, V.add_mem hP (by
      simpa [Algebra.smul_def, algebraMap_eq] using V.smul_mem (v i) hQ),hi⟩

/-- Find a coprime combination from any family without a common prime. -/
theorem coprime_combination {ι : Type*} [Fintype ι] (B : ι → MvPolynomial Bool F)
    (hp : P ≠ 0) (h : ∀ d, (∀ j, d ∣ B j) → IsUnit d)
    (hcard : bideg P < N) {v : Fin N → F} (hv : Function.Injective v) :
    ∃ c : ι → F, IsRelPrime P (∑ j, C (c j) * B j) := by
  classical
  let V := Submodule.span F (Set.range B)
  let s := (factors P).toFinset
  have hs : ∀ d ∈ s, ∃ R ∈ V, ¬ d ∣ R := by
    intro d hd
    have hne : ¬ (∀ j, d ∣ B j) :=
      fun hz => (prime_of_factor d (Multiset.mem_toFinset.mp hd)).not_isUnit (h d hz)
    obtain ⟨j,hj⟩ := not_forall.mp hne
    exact ⟨B j, Submodule.subset_span ⟨j,rfl⟩, hj⟩
  have hc := (Multiset.toFinset_card_le (factors P)).trans_lt ((factors_le hp).trans_lt hcard)
  obtain ⟨Q,hQ,hgood⟩ := avoid_finite V s hs hc hv
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hQ
  simp only [Algebra.smul_def, algebraMap_eq] at hc
  refine ⟨c, ?_⟩
  rw [hc]
  exact coprime_of_avoid hp (fun d hd => hgood d (Multiset.mem_toFinset.mpr hd))

end Consecutive.Elim

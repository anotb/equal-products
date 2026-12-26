module

public import Runs.ElimAvoid

/-!
# The residual shift theorem

A nonzero coefficient strip of width l can be isolated from any family
with no common prime factor. The construction stays over the given field.
-/

public section
namespace Consecutive.Elim
open MvPolynomial
open scoped Polynomial

variable {F : Type*} [Field F] {a b d e N l : ℕ} {ι : Type*} [Fintype ι]

lemma rect_Cmul {a b : ℕ} (c : F) {P : MvPolynomial Bool F} (hp : P ∈ rect F a b) :
    C c * P ∈ rect F a b := by
  simpa only [Algebra.smul_def, algebraMap_eq] using (rect F _ _).smul_mem c hp

lemma distribute_pair (B : ι → MvPolynomial Bool F) (j₀ : ι) (c : ι → F)
    (U V : MvPolynomial Bool F) (hU : U ∈ rect F a b) (hV : V ∈ rect F a b) (v : F) :
    ∃ Q : ι → MvPolynomial Bool F, (∀ i, Q i ∈ rect F a b) ∧
      U * move 0 v (B j₀) + V * move 0 v (∑ i, C (c i) * B i) =
        ∑ i, Q i * move 0 v (B i) := by
  classical
  refine ⟨fun i => (if j₀ = i then U else 0) + C (c i) * V, ?_, ?_⟩
  · intro i
    exact (rect F _ _).add_mem (by split <;> simp [hU]) (rect_Cmul _ hV)
  · simp only [map_sum, map_mul, move_C, Finset.mul_sum, add_mul, ite_mul, zero_mul,
      Finset.sum_add_distrib, Fintype.sum_ite_eq]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring

theorem residual_size (B : ι → MvPolynomial Bool F) (j₀ : ι)
    (hne : B j₀ ≠ 0) (hX : (B j₀).degreeOf false = a) (hY : (B j₀).degreeOf true = b)
    (hr : ∀ i, B i ∈ rect F a b)
    (h : ∀ u, (∀ j, u ∣ B j) → IsUnit u)
    (hsize : 2*a*b < (d+1)*(e+1))
    (hchar : Function.Injective (fun i : Fin (e+1) => (i.val : F)))
    (hcard : a+b < N) {v : Fin N → F} (hv : Function.Injective v) :
    ∃ R : F[X], ∃ Q : Fin (e+1) → ι → MvPolynomial Bool F,
      R.Monic ∧ R.natDegree ≤ d ∧ (∀ i j, Q i j ∈ rect F (a+d) (b+e)) ∧
      atX R = ∑ i, ∑ j, Q i j * move 0 (i.val : F) (B j) := by
  have hb : bideg (B j₀) < N := by simp [bideg,hX,hY,hcard]
  obtain ⟨c,hc⟩ := coprime_combination B hne h hb hv
  have sum_mem : (∑ j, C (c j) * B j) ∈ rect F a b :=
    Submodule.sum_mem _ (fun i _ => rect_Cmul _ (hr i))
  obtain ⟨R,U,V,hR,hdeg,hU,hV,hrep⟩ := residual_pair hc hne hX hY sum_mem hsize hchar
  choose Q hQ he using fun i => distribute_pair B j₀ c (U i) (V i) (hU i) (hV i) (i.val : F)
  exact ⟨R,Q,hR,hdeg,hQ,hrep.trans (Finset.sum_congr rfl (fun i _ => he i))⟩

/-- For a family of exact bidegree (a,b), extract a monic polynomial
in X of degree at most ⌊2ab/l⌋ by the shifts 0,...,l−1 in Y alone. -/
theorem residual (B : ι → MvPolynomial Bool F) (j₀ : ι)
    (hne : B j₀ ≠ 0) (hX : ∀ j, (B j).degreeOf false = a) (hY : ∀ j, (B j).degreeOf true = b)
    (h : ∀ u, (∀ j, u ∣ B j) → IsUnit u) (hl : 0 < l)
    (hchar : Function.Injective (fun i : Fin l => (i.val : F)))
    (hcard : a+b < N) {v : Fin N → F} (hv : Function.Injective v) :
    ∃ R : F[X], ∃ Q : Fin l → ι → MvPolynomial Bool F,
      R.Monic ∧ R.natDegree ≤ 2*a*b/l ∧
      (∀ i j, Q i j ∈ rect F (a+2*a*b/l) (b+(l-1))) ∧
      atX R = ∑ i, ∑ j, Q i j * move 0 (i.val : F) (B j) := by
  obtain ⟨e,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  exact residual_size B j₀ hne (hX _) (hY _)
    (fun j => mem_rect.mpr ⟨(hX j).le,(hY j).le⟩) h
    ((Nat.div_lt_iff_lt_mul hl).mp (Nat.lt_succ_self _)) hchar hcard hv

end Consecutive.Elim

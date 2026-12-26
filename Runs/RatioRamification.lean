module

public import Runs.RatioSeparation
public import Runs.RatioBelyi

/-! # Ramification at two disjoint sets of critical values

For common outputs z = f(x) = g(y), choose critical points from the
two sides with disjoint images. A single polynomial E vanishes on every
selected image. Its values have square divisors contributed by both
sides. The separation ensures a bounded gcd for these divisors. -/

@[expose] public section

namespace Consecutive.Ratio.Transfer

open Polynomial Filter Real

variable {A B E T f g : ℚ[X]}

private theorem marked_cover (ha : A.Separable) (hb : B.Separable)
    (had : A ∣ f.derivative) (hbd : B ∣ g.derivative) :
    ∃ E : ℚ[X], E ≠ 0 ∧ A^2 ∣ E.comp f ∧ B^2 ∣ E.comp g ∧
      ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ᶠ z : ℕ in atTop,
        defect (value (clear E) z) ≤ (1+ε)*log z + K := by
  classical
  let K := AlgebraicClosure ℚ
  have h₁ := (A.rootSet_finite K).image (fun u : K => aeval u f)
  have h₂ := (B.rootSet_finite K).image (fun u : K => aeval u g)
  obtain ⟨E,hE,hS,hdef⟩ := exists_cover (h₁.union h₂).toFinset
  refine ⟨E,hE,sq_dvd_comp ha had ?_,sq_dvd_comp hb hbd ?_,hdef⟩
  · apply dvd_of_separable_roots (K := K) ha (IsAlgClosed.splits _)
    intro u hu
    rw [aeval_comp]
    exact hS _ ((h₁.union h₂).mem_toFinset.mpr (Or.inl ⟨u,hu,rfl⟩))
  · apply dvd_of_separable_roots (K := K) hb (IsAlgClosed.splits _)
    intro u hu
    rw [aeval_comp]
    exact hS _ ((h₁.union h₂).mem_toFinset.mpr (Or.inr ⟨u,hu,rfl⟩))

private theorem clear_comp_associated (T f : ℚ[X]) :
    Associated (((clear T).map (algebraMap ℤ ℚ)).comp f) (T.comp f) := by
  obtain ⟨c,hc,h⟩ := clear_spec T
  rw [h,mul_comp,C_comp,mul_comm]
  exact associated_mul_unit_left _ _ ((isUnit_iff_ne_zero.mpr
    (by exact_mod_cast hc : (c : ℚ) ≠ 0)).map C)

private theorem square_values (h : A^2 ∣ E.comp f) :
    ∃ c : ℕ, 0 < c ∧ ∀ x z : ℕ, f.eval (x : ℚ) = z →
      value (clear A) x ^ 2 ∣ c * value (clear E) z := by
  have h' : ((clear A)^2).map (algebraMap ℤ ℚ) ∣
      ((clear E).map (algebraMap ℤ ℚ)).comp f := by
    rw [Polynomial.map_pow]
    exact ((pow_dvd_pow_of_dvd (clear_associated A).dvd 2).trans h).trans
      (clear_comp_associated E f).symm.dvd
  simpa only [value_pow] using values_dvd_of_comp h'

private theorem gcd_values (hc : IsCoprime A (T.comp f)) (hd : B ∣ T.comp g) :
    ∃ D : ℕ, 0 < D ∧ ∀ x y z : ℕ, f.eval (x : ℚ) = z → g.eval (y : ℚ) = z →
      Nat.gcd (value (clear A) x) (value (clear B) y) ≤ D := by
  apply values_gcd_bound (T := clear T)
  · obtain ⟨P,hP⟩ := (clear_associated A).dvd
    obtain ⟨Q,hQ⟩ := (clear_comp_associated T f).dvd
    rw [hP,hQ] at hc
    exact hc.of_mul_left_left.of_mul_right_left
  · exact ((clear_associated B).dvd.trans hd).trans (clear_comp_associated T g).symm.dvd

theorem joint_height (ha : A.Separable) (hb : B.Separable) (had : A ∣ f.derivative)
    (hbd : B ∣ g.derivative) (hc : IsCoprime A (T.comp f)) (hd : B ∣ T.comp g)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, ∃ N : ℕ, ∀ x y z : ℕ, N ≤ x → N ≤ y → N ≤ z →
      f.eval (x : ℚ) = z → g.eval (y : ℚ) = z →
      A.natDegree * log x + B.natDegree * log y ≤ (1+ε)*log z + K := by
  obtain ⟨E,hE,hA,hB,hdef⟩ := marked_cover ha hb had hbd
  obtain ⟨c,hc',hc₁⟩ := square_values hA
  obtain ⟨d,hd',hd₁⟩ := square_values hB
  obtain ⟨D,_,hD⟩ := gcd_values hc hd
  obtain ⟨L,hL⟩ := log_value_bounds (clear_ne_zero ha.ne_zero)
  obtain ⟨M,hM⟩ := log_value_bounds (clear_ne_zero hb.ne_zero)
  obtain ⟨_,hpos⟩ := log_value_bounds (clear_ne_zero hE)
  obtain ⟨K,hK⟩ := hdef ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hL.and (hM.and (hpos.and hK)))
  refine ⟨K + log c + log d + log D + L + M, N, fun x y z hx hy hz hfx hgy => ?_⟩
  obtain ⟨hx',hl,_⟩ := (hN x hx).1
  obtain ⟨hy',hm,_⟩ := (hN y hy).2.1
  obtain ⟨hz',hdef'⟩ := (hN z hz).2.2
  rw [clear_degree] at hl hm
  have h := square_defect_lower hx' hy' hz'.1 hc' hd' (hc₁ x z hfx) (hd₁ y z hgy)
    (hD x y z hfx hgy)
  linarith only [h,hl,hm,hdef']

end Consecutive.Ratio.Transfer

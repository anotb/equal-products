module

public import Runs.ElimOrbit

/-!
# Distinct short integer nodes in arbitrary characteristic
-/

public section
namespace Consecutive.Elim

variable {F : Type*} [Field F] {M N : ℕ}

/-- Monotonicity of the characteristic condition. -/
lemma nodes_mono (hn : M ≤ N)
    (h : Function.Injective (fun i : Fin N => (i.val : F))) :
    Function.Injective (fun i : Fin M => (i.val : F)) := by
  exact h.comp (Fin.castLE_injective hn)

/-- A short signed integer vanishing in F vanishes over the integers. -/
lemma cast_short {u : ℤ} (hu : u.natAbs < N)
    (h : Function.Injective (fun i : Fin N => (i.val : F))) (hz : (u : F) = 0) : u = 0 := by
  have h0 : (u.natAbs : F) = 0 := by
    rcases Int.natAbs_eq u with e|e
    · rw [e,Int.cast_natCast] at hz
      exact hz
    · rw [e,Int.cast_neg,Int.cast_natCast,neg_eq_zero] at hz
      exact hz
  have hi : (⟨u.natAbs,hu⟩ : Fin N) = ⟨0,by omega⟩ := h (by simpa using h0)
  simpa using congrArg Fin.val hi

lemma determinant_bound {u v w z : ℤ} {k l : ℕ}
    (hu : u.natAbs ≤ k) (hv : v.natAbs ≤ l) (hw : w.natAbs ≤ k) (hz : z.natAbs ≤ l) :
    (u*z-w*v).natAbs ≤ 2*k*l := by
  rw [mul_assoc, two_mul]
  apply (Int.natAbs_sub_le _ _).trans
  rw [Int.natAbs_mul, Int.natAbs_mul]
  exact Nat.add_le_add (Nat.mul_le_mul hu hz) (Nat.mul_le_mul hw hv)

/-- Two parallel periods with one short coordinate each yield a short
primitive normal. No bound on the coefficients of a Bézout relation is needed. -/
lemma short_normal {u v w z : ℤ} {A : ℕ}
    (hu : u ≠ 0) (hv : v ≠ 0) (hz : z ≠ 0)
    (hu' : u.natAbs ≤ A) (hz' : z.natAbs ≤ A) (he : u*z-w*v = 0) :
    ∃ a b : ℤ, 0 < a ∧ b ≠ 0 ∧ a.natAbs ≤ A ∧ b.natAbs ≤ A ∧
      IsCoprime a b ∧ a*u + b*v = 0 := by
  have hg := Int.gcd_pos_of_ne_zero_left (-u) hv
  obtain ⟨a,b,hab,hv',hu''⟩ := Int.exists_gcd_one hg
  have hc := Int.isCoprime_iff_gcd_eq_one.mpr hab
  let g := (v.gcd (-u) : ℤ)
  have hgn : g ≠ 0 := by unfold g; omega
  change v = a*g at hv'
  change -u = b*g at hu''
  have ha : a ≠ 0 := fun h => hv (hv'.trans (by rw [h,zero_mul]))
  have hb : b ≠ 0 := fun h => hu (neg_eq_zero.mp (hu''.trans (by rw [h,zero_mul])))
  have h1 : a*u + b*v = 0 := by
    rw [hv',← neg_neg u,hu'']
    ring
  have h2 : a*w+b*z = 0 := by
    apply mul_right_cancel₀ hgn
    rw [zero_mul]
    calc
      _ = w*(a*g) + z*(b*g) := by ring
      _ = 0 := by rw [← hv',← hu'']; linarith
  have hza : a ∣ z := hc.dvd_of_dvd_mul_left (show a ∣ b*z from
    ⟨-w,by rw [mul_neg]; exact eq_neg_of_add_eq_zero_right h2⟩)
  have hub : b ∣ u := ⟨-g,by rw [mul_neg,← hu'',neg_neg]⟩
  have ha' := (Int.natAbs_le_of_dvd_ne_zero hza hz).trans hz'
  have hb' := (Int.natAbs_le_of_dvd_ne_zero hub hu).trans hu'
  rcases lt_or_gt_of_ne ha with h|h
  · exact ⟨-a,-b,by omega,neg_ne_zero.mpr hb,by simpa,by simpa,hc.neg_left.neg_right,
      by rw [neg_mul,neg_mul,← neg_add,h1,neg_zero]⟩
  · exact ⟨a,b,h,hb,ha',hb',hc,h1⟩

end Consecutive.Elim

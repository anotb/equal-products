module

public import Runs.DetectSlots
public import Runs.RealizeMap

/-!
# From the integer equations to the projected division table

The helper labels may live in a ring quite different from the integers.
The denominator-cleared equations need only hold after passage to the Witt
ring. We then map them to the certificate field using the projected base.
-/

@[expose] public section
noncomputable section

namespace Consecutive.Detect

open MvPolynomial OAI.NumberTheory.ABC.Witt
open Consecutive.WittGrid Consecutive.Realize Consecutive.Elim Five Six
open scoped Polynomial

variable {σ K : Type} [Field K] {p m k l n z b B Bx Bθ L J : ℕ}
  {len : Entry L J → ℕ}

theorem eval_poly (u : σ → K) (x : MvPolynomial σ K) (f : K[X]) :
    eval u (Polynomial.aeval x f) = f.eval (eval u x) := by
  rw [← aeval_eq_eval, ← Polynomial.aeval_algHom_apply, Polynomial.coe_aeval_eq_eval]

theorem eval_leading (u : Slot len → K) (f : K[X]) (z : ℕ) :
    eval u (leadingTerm (Q len) f z) =
      f.eval (u .x) * (decode u (five (coord true))) ^ z := by
  rw [leadingTerm, xySub, map_mul, map_pow, atX,
    ← Polynomial.aeval_algHom_apply, aeval_X, aeval_X,
    map_mul, map_pow, eval_poly, xy, xy, eval_Q_lift, eval_Q_lift]
  rfl

variable [Fact p.Prime] [CharP K p]

theorem eval_scaled_of_cleared {u a : K}
    (hp : n < p)
    (h : (n.factorial:K)*a =
      (if n = 0 then 1 else (B:K)) * (ascPochhammer K n).eval u) :
    (scaledN K B n).eval u = a := by
  rw [scaledN, Polynomial.eval_mul, Polynomial.eval_C]
  apply mul_left_cancel₀ (factorial_nonzero K hp)
  rw [h, ← mul_assoc, normalScale]
  by_cases hn : n = 0
  · simp [hn]
  rw [ite_eq_right hn, ite_eq_right hn, mul_div_cancel₀ _ (factorial_nonzero K hp)]

theorem projected_encoded {u : Slot len → W p (m+1) K}
    (h : Encoded k l b n z B Bx Bθ u) :
    Encoded k l b n z B Bx Bθ (point u) :=
  h.map ((iterateFrobenius K p m).comp W.base)

/-- The scalar table recovers the full integer coding at the projected
base, even if the auxiliary coordinates are outside the prime subfield. -/
theorem encoded_table {u : Slot len → W p (m+1) K}
    (h : Encoded k l b n z B Bx Bθ u) (hnt : 0 < n) (hn : n < p) (hL : L * Bx < p) :
    FixedTable (Q len) (fun i => digitPoly len (.rem i)) (fun i => digitPoly len (.quo i))
      .x .radix B n z b Bx Bθ u := by
  obtain ⟨tx,A,he⟩ := projected_encoded h
  have ht : (scaledT K B n).eval (point u .x) = tx := by
    rw [scaledT, Polynomial.taylor_eval]
    apply eval_scaled_of_cleared hn
    rw [ite_eq_right hnt.ne']
    exact he.tX
  intro i
  have hi := (Nat.mul_le_mul_right Bx (Nat.le_of_lt_succ i.1.isLt)).trans_lt hL
  have hA : (scaledN K B (i.1.val*Bx)).eval (point u .x) = A i :=
    eval_scaled_of_cleared hi (he.blockX i)
  rw [divPower, map_pow, eval_Q_lift, binomTable, map_mul, map_pow, eval_poly, eval_X,
    eval_X, hA, eval_digit_lift, eval_digit_lift, eval_leading, ht, ← mul_assoc]
  exact he.table i

end Consecutive.Detect

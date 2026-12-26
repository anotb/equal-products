module

public import Runs.WittAgree

/-!
# Contact for normalized products with a varying unit

At each center, use a separate geometric inverse through the desired
jet order. After multiplying by the common clearing power, all centers
have the same polynomial representative.
-/

@[expose] public section
noncomputable section

namespace Consecutive.WittGrid

open MvPolynomial OAI.NumberTheory.ABC.Witt
open Five Six

variable {p s m b C₀ : ℕ} [Fact p.Prime] {K : Type} [Field K]
  {H T : Finset ℤ} {lx ly : ℝ} {g : WP Bool (m+1) K} {L : WP Five (m+1) K}

namespace Clearing

def polyReplace (κ : Bool → W p s K) (A : MvPolynomial Six (W p s K)) :
    Five → MvPolynomial Six (W p s K)
  | coord i => X (five (coord i))
  | common => X (five common)
  | aux i => A * (C (κ i) * X (five (aux i)))

theorem poly_expand (κ : Bool → W p s K) (A : MvPolynomial Six (W p s K)) :
    (fun i => expandW (polyReplace κ A i)) = replace κ (expandW A) := by
  funext i
  cases i <;> simp [polyReplace,replace]

theorem unit_jet (h : Centered (p:=p) b C₀ lx ly H T g L)
    (κ : Bool → W p (m+1) K) (z : Six → W p (m+1) K) (hz : Normalized H T κ z)
    (A : MvPolynomial Six (W p (m+1) K)) (hA : z unit * eval z A = 1) :
    Jet z ((p:ℝ)^m)
      (waeval (p:=p) (fun j => wx (five (coord j))) g)
      (X (five common,0) ^ (b*p^m) * waeval (replace κ (expandW A)) L) := by
  let y := fun i => eval z (polyReplace κ A i)
  have hx : block H (y (coord false)) = y common * y (aux false) := by
    simpa only [y,polyReplace,eval_X,map_mul,eval_C] using
      calc
        block H (z (five (coord false))) =
            z unit * eval z A * block H (z (five (coord false))) := by rw [hA, one_mul]
        _ = eval z A * (z unit * block H (z (five (coord false)))) := by ring
        _ = _ := by rw [hz.2.1]; ring
  have hy : block T (y (coord true)) = y common * y (aux true) := by
    simpa only [y,polyReplace,eval_X,map_mul,eval_C] using
      calc
        block T (z (five (coord true))) =
            z unit * eval z A * block T (z (five (coord true))) := by rw [hA, one_mul]
        _ = eval z A * (z unit * block T (z (five (coord true)))) := by ring
        _ = _ := by rw [hz.2.2]; ring
  have h' := Jet.expandW (F:=polyReplace κ A) (z:=z) (h.jet y hx hy)
  rw [poly_expand, map_mul, map_pow, waeval_X, algHom_waeval] at h'
  simpa only [map_waeval_wx,replace,slot_wx] using h'

end Clearing

open Clearing

theorem Centered.normalize [CharP K p] (h : Centered (p:=p) b C₀ lx ly H T g L)
    (κ : Bool → W p (m+1) K) :
    SixContact b C₀ lx ly H T κ g (numerator C₀ κ L) := by
  refine ⟨numerator_degree h κ, numerator_energy h κ, fun z hz => ?_⟩
  let d := (p:ℝ)^m / 2
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hd : d < (p:ℝ)^m := half_lt_self (by positivity)
  have hd' : d < ↑(p^m : ℕ) := by simpa using hd
  obtain ⟨a, ha⟩ := isUnit_iff_exists_inv.mp ((W.isUnit_iff (z unit)).mpr (isUnit_iff_ne_zero.mpr hz.1))
  let A := geometric a (p^m)
  have hA : z unit * eval z A = 1 := eval_geometric ha (pow_pos hp m)
  have hjet := (unit_jet h κ z hz A hA).mono hd.le
  have hq : Jet z d (numerator C₀ κ L)
      (X (unit,0)^(denExp m C₀ * p^m) * waeval (replace κ (expandW A)) L) :=
    reduce_eq.mp (numerator_image h (reduce z d) (expandW A) (reduce_geometric ha hd') κ)
  refine (hjet.mul_left _).trans ?_
  rw [mul_left_comm]
  exact hq.symm.mul_left _

end Consecutive.WittGrid

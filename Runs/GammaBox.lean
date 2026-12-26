module

public import Runs.GammaNodes
public import Runs.FlatMass
public import OAI.NumberTheory.Transcendence.AGL.Tile

@[expose] public section

/-! Integral coefficient boxes and the boundary matching argument. -/

noncomputable section

namespace Consecutive.Gamma

open Polynomial Finset OAI.NumberTheory.Transcendence
open OAI.NumberTheory.ABC.Transport (Match)

variable {A B N r : ℕ}

/-- If every translate in the interior stays in the box, the whole list admits
a permutation missing at most a fraction 1/A. -/
theorem match_of_width {ι X Y : Type} [Fintype ι] [Fintype X]
    (w d : ι → ℕ) (e : X ≃ ((i : ι) → Fin (w i)))
    {x y : X → Y} (hx : Function.Injective x) (hA : 0 < A)
    (hw : ∀ i, A * Fintype.card ι * 2 * d i ≤ w i)
    (hi : ∀ z, (∀ i, d i ≤ (e z i).val ∧ (e z i).val + d i < w i) →
      ∃ u, y u = x z) : Match x y (1 / (A : ℝ)) := by
  let bad (v : ∀ i, Fin (w i)) := ∃ i, (v i).val < d i ∨ w i ≤ (v i).val + d i
  have hb : Rare A bad := Rare.exists fun i =>
    Rare.eval (Z := fun j => Fin (w j)) (y := i) (Rare.fin_boundary (hw i))
  apply Match.of_partial hx (fun z => bad (e z))
  · apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hA)
    rw [← mul_assoc, mul_one_div_cancel (Nat.cast_ne_zero.mpr hA.ne'), one_mul,
      ← Nat.cast_mul, Nat.cast_le, ← Nat.card_eq_fintype_card]
    exact hb.equiv e
  · intro z hz
    apply hi z
    intro i
    exact ⟨le_of_not_gt (fun h => hz ⟨i, Or.inl h⟩), lt_of_not_ge (fun h => hz ⟨i, Or.inr h⟩)⟩

/-- Successive coefficient radii have ratio r. -/
def radius (N B r i : ℕ) := B * r ^ (N-i)

def width (N B r : ℕ) (i : Fin (N+1)) := 2 * radius N B r i.val + 1

abbrev CoeffBox (N B r : ℕ) := (i : Fin (N+1)) → Fin (width N B r i)

instance coeffBox_nonempty : Nonempty (CoeffBox N B r) :=
  ⟨fun _ => ⟨0, Nat.succ_pos _⟩⟩

/-- Integral polynomial carried by a label, in the centered box. -/
def poly (a : CoeffBox N B r) : ℤ[X] :=
  ∑ i : Fin (N+1), monomial i.val ((a i).val - (radius N B r i.val : ℤ))

theorem poly_coeff (a : CoeffBox N B r) (i : Fin (N+1)) :
    (poly a).coeff i.val = (a i).val - (radius N B r i.val : ℤ) := by
  simp [poly, finsetSum_coeff, coeff_monomial, Fin.val_inj]

theorem poly_degree (a : CoeffBox N B r) : (poly a).natDegree ≤ N :=
  natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (natDegree_monomial_le _).trans (Nat.le_of_lt_succ i.isLt)

theorem poly_injective : Function.Injective (poly : CoeffBox N B r → ℤ[X]) := by
  intro x y h
  funext i
  apply Fin.ext
  have he := congrArg (fun Q : ℤ[X] => Q.coeff i.val) h
  simpa only [poly_coeff, sub_left_inj, Int.natCast_inj] using he

theorem poly_bound (a : CoeffBox N B r) (i : ℕ) :
    ((poly a).coeff i).natAbs ≤ radius N B r i := by
  by_cases hi : i < N + 1
  · let k : Fin (N+1) := ⟨i, hi⟩
    have hk := (a k).isLt
    unfold width at hk
    change ((poly a).coeff k.val).natAbs ≤ radius N B r k.val
    rw [poly_coeff]
    omega
  · rw [coeff_eq_zero_of_natDegree_lt ((poly_degree a).trans_lt (by omega))]
    simp

theorem exists_poly {P : ℤ[X]} (hd : P.natDegree ≤ N)
    (hb : ∀ i : Fin (N+1), (P.coeff i.val).natAbs ≤ radius N B r i.val) :
    ∃ a : CoeffBox N B r, poly a = P := by
  let a : CoeffBox N B r := fun i =>
    ⟨(P.coeff i.val + (radius N B r i.val : ℤ)).toNat, by
      unfold width
      have := hb i
      omega⟩
  refine ⟨a, ?_⟩
  ext i
  by_cases hi : i < N + 1
  · let k : Fin (N+1) := ⟨i, hi⟩
    change (poly a).coeff k.val = P.coeff k.val
    rw [poly_coeff]
    have := hb k
    simp only [a]
    omega
  · rw [coeff_eq_zero_of_natDegree_lt ((poly_degree a).trans_lt (by omega)),
      coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by omega))]

theorem coeffBox_card (N B r : ℕ) :
    Fintype.card (CoeffBox N B r) = ∏ i : Fin (N+1), width N B r i := by
  simp only [CoeffBox, Fintype.card_pi, Fintype.card_fin]

theorem radius_le (hr : 0 < r) (i : ℕ) : radius N B r i ≤ B * r ^ N :=
  Nat.mul_le_mul_left B (Nat.pow_le_pow_right hr (Nat.sub_le _ _))

theorem coeffBox_card_le (hr : 0 < r) :
    Fintype.card (CoeffBox N B r) ≤ (2 * (B * r ^ N) + 1) ^ (N+1) := by
  rw [coeffBox_card]
  calc
    _ ≤ ∏ _i : Fin (N+1), (2 * (B * r ^ N) + 1) := by
      exact Finset.prod_le_prod (fun i _ => Nat.add_le_add_right
        (Nat.mul_le_mul_left 2 (radius_le hr i.val)) 1)
    _ = _ := by simp

end Consecutive.Gamma

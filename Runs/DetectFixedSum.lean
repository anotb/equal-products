module

public import Runs.DetectLaurent
public import Runs.ElimFixed

/-!
# Extraction in the moving coordinate

The fixed-length case needs one triangular loss in X and one ordinary
leading term in Y. Combining Casoratian extraction and the shifted
moment detector gives an identity valid before evaluating at any label.
-/

@[expose] public section

namespace Consecutive.Detect

open Polynomial Finset Consecutive.Elim

variable {F : Type*} [Field F] {m D n k : ℕ}

@[simp] theorem shiftX_shiftX (a b : F) (B : Polynomial F[X]) :
    shiftX a (shiftX b B) = shiftX (a+b) B := by
  ext1 j
  rw [coeff_shiftX, coeff_shiftX, coeff_shiftX, taylor_taylor]

@[simp] theorem shiftX_map_C (a : F) (P : F[X]) :
    shiftX a (P.map C) = P.map C := by
  ext1 j
  rw [coeff_shiftX, coeff_map, taylor_C]

/-- The Y multiplier need only be a power of Y. -/
theorem monic_pad {p : F[X]} (hp : p.Monic) (hdeg : p.natDegree ≤ m) :
    ∃ V : F[X], V.natDegree ≤ m-1 ∧ (m = 0 → V = 0) ∧
      X ^ m + V = p * X ^ (m - p.natDegree) := by
  let f := p * X ^ (m-p.natDegree)
  have hf : f.natDegree = m := by
    rw [show f = _ from rfl, natDegree_mul_X_pow _ hp.ne_zero, Nat.add_sub_of_le hdeg]
  have hmono : f.Monic := hp.mul (monic_X_pow _)
  have hc (i : ℕ) (hi : m ≤ i) : (f - X^m).coeff i = 0 := by
    rw [coeff_sub, coeff_X_pow]
    rcases hi.eq_or_lt with rfl|hlt
    · simp only [ite_true]
      exact sub_eq_zero.mpr (hf ▸ hmono.coeff_natDegree)
    · simp [hlt.ne', coeff_eq_zero_of_natDegree_lt (hf.trans_lt hlt)]
  exact ⟨f-X^m, natDegree_le_iff_coeff_eq_zero.mpr (fun i hi => hc i (by omega)),
    fun hm => Polynomial.ext fun i => by rw [hc i (by omega), coeff_zero],
    add_sub_cancel ..⟩

/-- Translate an elimination relation while keeping the second factor unchanged. -/
theorem transport_elimination {B : Polynomial F[X]} {PX PY : F[X]} {Q : Fin (m+1) → F[X]}
    (heq : C PX * PY.map C = ∑ j, C (Q j) * shiftX (j.val : F) B) (a : F) :
    C (taylor a PX) * PY.map C = ∑ j, C (taylor a (Q j)) * shiftX (a + j.val) B := by
  have h := congrArg (shiftX a) heq
  have hmul (p : F[X]) (q : Polynomial F[X]) :
      shiftX a (C p * q) = C (taylor a p) * shiftX a q := by
    rw [shiftX, Polynomial.map_mul, map_C]; rfl
  have hsum (p : Fin (m+1) → Polynomial F[X]) :
      shiftX a (∑ j, p j) = ∑ j, shiftX a (p j) := Polynomial.map_sum _ _ _
  simpa only [hsum, hmul, shiftX_map_C, shiftX_shiftX] using h

/-- Collect the repeated indices i+j without enlarging the degree in X. -/
theorem aggregate_shift {ι : Type*} [Fintype ι] (B : Polynomial F[X]) (g : ι → Fin n)
    (R : ι → F[X]) (hd : ∀ i, (R i).natDegree ≤ D) (d : ℕ) :
    ∃ W : Fin n → F[X], (∀ j, (W j).natDegree ≤ D) ∧
      (∑ i, C (R i) * X^d * shiftX ((g i).val : F) B) =
        ∑ j, C (W j) * X^d * shiftX (j.val : F) B := by
  refine ⟨fun j => ∑ i ∈ univ with g i = j, R i,
    fun j => natDegree_sum_le_of_forall_le _ _ (fun i _ => hd i), ?_⟩
  rw [← Finset.sum_fiberwise univ g]
  apply sum_congr rfl
  intro j _
  rw [map_sum, sum_mul, sum_mul]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

/-- Extract the leading factors using k translates of the elimination equation. -/
theorem fixed_sum (B : Polynomial F[X]) (hB : B ≠ 0)
    (hX : ∀ j, (B.coeff j).natDegree ≤ D) (hY : B.natDegree ≤ m)
    (hchar : Function.Injective (fun i : Fin (D+1) => (i.val : F)))
    (hk : 0 < k) (hinj : Function.Injective (fun i : Fin k => (i.val : F)))
    (hn : (m+1)*D + k ≤ n) (t : F[X]) (ht : t.natDegree ≤ n) :
    ∃ VX VY : F[X], ∃ d : ℕ, ∃ R : Fin (k+m) → F[X],
      VX.natDegree ≤ n-k ∧ VY.natDegree ≤ m-1 ∧ (m = 0 → VY = 0) ∧ d ≤ m ∧
      (∀ j, (R j).natDegree ≤ n+k + m*D) ∧
      C (t+VX) * (X^m + VY).map C =
        ∑ j, C (R j) * X^d * shiftX (j.val : F) B := by
  obtain ⟨PX,PY,Q,hPX,hPY,hdx,hdy,hQ,heq⟩ := fixed B hB hX hY hchar
  obtain ⟨u,hu,hdet⟩ := laurent hk (m := PX.natDegree) (by omega) ht hinj
  let VX := (∑ i, u i * taylor (i.val : F) PX) - t
  have hex : t + VX = ∑ i, u i * taylor (i.val : F) PX := add_sub_cancel ..
  obtain ⟨VY,hy,hy0,hey⟩ := monic_pad hPY hdy
  let d := m - PY.natDegree
  let g (a : Fin k × Fin (m+1)) : Fin (k+m) := ⟨a.1.val + a.2.val, by omega⟩
  let W (a : Fin k × Fin (m+1)) := u a.1 * taylor (a.1.val : F) (Q a.2)
  have hW (a : Fin k × Fin (m+1)) : (W a).natDegree ≤ n+k + m*D :=
    natDegree_mul_le_of_le (hu _) ((natDegree_taylor ..).le.trans (hQ _))
  obtain ⟨R,hR,hag⟩ := aggregate_shift B g W hW d
  refine ⟨VX,VY,d,R,hdet PX hPX rfl,hy,hy0,Nat.sub_le ..,hR,?_⟩
  rw [hex, hey, Polynomial.map_mul, Polynomial.map_pow, map_X, map_sum, sum_mul,
    ← hag, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  have hi := transport_elimination heq (i.val : F)
  calc
    _ = C (u i) * X^d * (C (taylor (i.val : F) PX) * PY.map C) := by
      rw [map_mul]
      dsimp [d]
      ring
    _ = _ := by
      rw [hi, Finset.mul_sum]
      apply sum_congr rfl
      intro j _
      dsimp only [g,W]
      rw [Nat.cast_add, map_mul]
      ring

end Consecutive.Detect

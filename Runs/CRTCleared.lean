module

public import Runs.CRTScale
public import OAI.NumberTheory.ABC.Witt.TranslateBounds

/-!
# Bounded representatives on all five-coordinate jets

The resulting multiplier has an additive degree charge in either
variable, linear in that length. The charges in all the remaining
variables and in energy are independent of both lengths.
-/

@[expose] public section
noncomputable section
namespace Consecutive.WittGrid.CRT
open Finset MvPolynomial OAI.NumberTheory.ABC.Witt
open Finsupp (weight)

open Five
variable {p s m b C : ℕ} [Fact p.Prime] {K : Type} [Field K]
variable {I J : Finset ℤ} {i j : ℤ} {dx dy : ℝ}

theorem inv_energy {σ : Type} {d : ℝ} {f : WP σ s K}
    (h : Deg (energy p) d f) (a : σ × Fin s →₀ ℕ) :
    Deg (energy p) d (invDeriv p a f) := by
  have hh : Deg (Sum.elim (energy p) (energy p)) d (coadd p f) := by
    refine h.waeval_energy fun i => ?_
    apply WEnergy.add <;> intro j <;> rw [W.slot_map, slot_wx, rename_X] <;> exact Deg.X le_rfl
  exact (hh.coeffL a).mono (sub_le_self _ (weight_nonneg (energy_nonneg p) _))

theorem Bounds.translated {E : ℝ} {f : WP Bool s K} (h : Bounds p dx dy E f)
    (a : Bool × Fin s →₀ ℕ) (z : Bool → W p s K) :
    Bounds p dx dy E (shift z (invDeriv p a f)) := by
  have aux {d : ℝ} {t : Bool} (ht : Deg (row p t) d f) :
      Deg (row p t) d (shift z (invDeriv p a f)) := by
    have hv : ∀ i : Bool, 0 ≤ (if i = t then (1:ℝ) else 0) := by intro i; split <;> norm_num
    exact ((ht.invDeriv_scaled a).mono (sub_le_self _
      (weight_nonneg (scaledWt_nonneg p hv) _))).shift_scaled hv z
  exact ⟨aux h.x, aux h.y, (inv_energy h.en a).shift_energy z⟩

def two {α : Type} (x y : α) (i : Bool) : α := if i then y else x

theorem mark_shift (i j : ℤ) (f : WP Bool s K) :
    waeval (mark (p := p) (K := K) (s := s) (two i j)) (shift (point p s K i j) f) =
      waeval (p := p) (fun k => wx (coord k)) f := by
  rw [waeval_shift]
  exact waeval_congr (fun k => by
    cases k <;> simp [point, mark, two]) _

theorem scaleFactor_eq [NeZero s] (p : ℕ) [Fact p.Prime]
    (K : Type) [Field K] (I J : Finset ℤ) (i j : ℤ) :
    scaleFactor (K := K) (s := s) (p := p) (two I J) (two i j) =
      (Polynomial.aeval (X (coord false, (0 : Fin s))) (cofactor I (Int.cast : ℤ → K) i) *
       Polynomial.aeval (X (coord true, (0 : Fin s))) (cofactor J (Int.cast : ℤ → K) j)) ^ s := by
  simp only [scaleFactor, pairProd, map_mul, depleted, cofactor_base, base_wx]
  rfl

/-- The coefficient in the weight cutoff, independent of either length. -/
def cut (s b C : ℕ) := b + (s + 2) + C

/-- The full exponent on either complementary product. -/
def exponent (p m b C : ℕ) := (m+1) * (cut (m+1) b C * p^m)

/-- A common bound for the degree and energy losses. -/
def bound (m b C : ℕ) := C + (4*(m+1)+6) * cut (m+1) b C

/-- The local certificate before combining different pairs of marks. -/
structure Cleared (b C : ℕ) (dx dy : ℝ) (I J : Finset ℤ) (i j : ℤ) (f : WP Bool (m+1) K)
    (a : Bool × Fin (m+1) →₀ ℕ) (L : WP Five (m+1) K) : Prop where
  deg : ∀ v, (∀ i, 0 ≤ v i) → Deg (scaledWt p v)
    (dx*(p:ℝ)^m * v (coord false) + dy*(p:ℝ)^m * v (coord true) +
      3 * ((cut (m+1) b C * p^m : ℕ) : ℝ) * price (two I J) (m+1) v) L
  en : Deg (energy p)
    (C * (p:ℝ)^m + 2 * ((m+1:ℕ):ℝ) * ((cut (m+1) b C * p^m : ℕ) : ℝ)) L
  jet : ∀ z : Five → W p (m+1) K,
    block I (z (coord false)) = z common * z (aux false) →
    block J (z (coord true)) = z common * z (aux true) →
    Jet z ((p:ℝ)^m)
      ((Polynomial.aeval (X (coord false, 0)) (cofactor I (Int.cast : ℤ → K) i) *
        Polynomial.aeval (X (coord true, 0)) (cofactor J (Int.cast : ℤ → K) j)) ^
        exponent p m b C * waeval (p:=p) (fun k => wx (coord k)) (invDeriv p a f))
      (X (common,0)^(b*p^m) * L)

theorem clear_pair [CharP K p] (hi : i ∈ I) (hj : j ∈ J)
    {f : WP Bool (m+1) K} (hx : 0 ≤ dx) (hy : 0 ≤ dy)
    (hf : Bounds p (dx * (p:ℝ)^m) (dy * (p:ℝ)^m) (C * (p:ℝ)^m) f)
    (hl : Local p b (point p (m+1) K i j) f)
    {a : Bool × Fin (m+1) →₀ ℕ} (ha : weight (wt p) a ≤ 4 * (m+1:ℕ) * (p:ℝ)^m) :
    ∃ L, Cleared (p := p) b C dx dy I J i j f a L := by
  let S := setup (p := p) (s := m+1) (K := K) (two I J) (two i j)
    (by intro k; cases k; exact hi; exact hj)
  let P := (p:ℝ)^m
  let t := (b + ((m+1) + 2)) * p^m
  let Q := cut (m+1) b C * p^m
  have hT : (t:ℝ) = ((b*p^m:ℕ):ℝ) + (((m+1:ℕ):ℝ) + 2) * P := by
    simp only [t,P,Nat.cast_add,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_pow, add_mul]
  have ht : (t:ℝ) + C * P ≤ Q := by
    simp only [t,Q,cut,P,Nat.cast_add,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_pow, add_mul, le_refl]
  have hl' := raw_low hl ha
  have hle : (t:ℝ) ≤ (b + ((m+1:ℕ) + (2:ℝ)) + 1) * (p:ℝ)^((m+1)-1) := by
    rw [Nat.add_sub_cancel]
    unfold t
    push_cast
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)
  obtain ⟨L,hdeg,hen,hjet⟩ :=
    transfer S (hf.translated a (point p (m+1) K i j)) hT ht
      (by positivity) (by positivity) (by positivity) (hl'.mono hle)
  refine ⟨L, hdeg, hen, ?_⟩
  intro z hz hz'
  have h0 : S.center z := by intro k; cases k; exact hz; exact hz'
  have hh := hjet z h0
  change Jet z P (scaleFactor (p := p) (two I J) (two i j) ^ Q *
    waeval (mark (two i j)) (shift (point p (m+1) K i j) (invDeriv p a f))) _ at hh
  rw [mark_shift, scaleFactor_eq, ← pow_mul] at hh
  exact hh

end Consecutive.WittGrid.CRT

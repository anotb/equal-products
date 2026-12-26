module

public import Runs.HighLabelsWeights

/-!
# Passage from exact integer labels to moving Witt conditions
-/

@[expose] public section
noncomputable section
namespace Consecutive.HighLabels

open MvPolynomial WittGrid WittGrid.Five

variable {ι : Type}

open OAI.NumberTheory.ABC.Witt

variable {K : Type} [Field K] {p m : ℕ} [Fact p.Prime]
variable {len : Entry ι → ℕ}

def witt (p m : ℕ) [Fact p.Prime] (K : Type) [Field K] (x : Col len → ℤ) :
    Col len → W p (m+1) K := fun i => x i

theorem read_witt (x : Col len → ℤ) (i : Five) :
    Detect.readAt (fivePoly len) (witt p m K x) i = (eval x (fivePoly len i) : W p (m+1) K) :=
  eval_liftPoly x _

theorem base_witt [CharP K p] (x : Col len → ℤ) :
    Detect.point (witt p m K x) = (fun i => (x i : K)) := by
  ext i
  unfold Detect.point witt
  rw [← W.base_apply, map_intCast, ← iterateFrobenius_def, map_intCast]

theorem witt_centers (x : Col len → ℤ) {a : Data ι} (h : a.Valid (raw x) (readAll x))
    (i : Bool) :
    block (inner (a.k i)) (Detect.readAt (fivePoly len) (witt p m K x) (coord i)) =
      Detect.readAt (fivePoly len) (witt p m K x) common *
      Detect.readAt (fivePoly len) (witt p m K x) (aux i) := by
  simp only [read_witt, eval_axis, map_block, ← Int.cast_mul]
  exact congrArg (Int.cast : ℤ → W p (m+1) K) (h.centers i)

theorem substitute_axes :
    (Detect.substitute (fivePoly len) : MvPolynomial Bool K →ₐ[K] _) =
      rename (axis (len := len)) := by
  apply MvPolynomial.algHom_ext
  intro i
  rw [Detect.substitute, aeval_X, rename_X]
  simp [Detect.liftPoly, Detect.coords, fivePoly]

def mZero (len : Entry ι → ℕ) (b : ℕ) (t : MvPolynomial Bool ℤ) :
    MvPolynomial (Col len) ℤ :=
  readPoly len divSlot ^ b * rename axis t

theorem eval_mZero (x : Col len → ℤ) (b : ℕ) (t : MvPolynomial Bool ℤ) :
    eval x (mZero len b t) = readAll x divSlot ^ b * eval (raw x) t := by
  rw [mZero, map_mul, map_pow, eval_rename]
  rfl

theorem lift_mZero (b : ℕ) (t : MvPolynomial Bool ℤ) :
    Detect.liftPoly K (mZero len b t) =
      (Detect.liftPoly K (fivePoly len common))^b *
        Detect.substitute (fivePoly len) (Detect.liftPoly K t) := by
  rw [substitute_axes]
  simp only [mZero, fivePoly, Detect.liftPoly, map_mul, map_pow, map_rename]

omit [Fact p.Prime] in
theorem cast_ne_zero [CharP K p] {x : ℤ} (hx : x ≠ 0) (hp : x.natAbs < p) : (x:K) ≠ 0 := by
  intro h
  have hdiv := Int.natAbs_dvd_natAbs.mpr ((CharP.intCast_eq_zero_iff K p x).mp h)
  rw [Int.natAbs_natCast] at hdiv
  exact hp.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hx) hdiv)

variable {L J k l b B B' : ℕ} {t : MvPolynomial Bool ℤ}
  {d : Entry (Index L J) → ℕ}

theorem witt_table [CharP K p] (x : Col d → ℤ)
    (h : (grid L J k l b B B' t).Valid (raw x) (readAll x)) (i : Index L J) :
    let y := Detect.point (witt p m K x)
    eval y (Detect.liftPoly K (fivePoly d common) ^ b) *
      eval y (Detect.monomialTable B B' (axis false) (axis true) i) =
    eval y (remPoly K d i) + eval y (Detect.substitute (fivePoly d) (Detect.liftPoly K t)) *
      eval y (quoPoly K d i) := by
  rw [base_witt]
  simp only [Detect.monomialTable, substitute_axes, remPoly, quoPoly, map_pow, map_mul,
    eval_X, eval_rename, eval_liftPoly]
  rw [show eval ((fun i => (x i : K)) ∘ axis) (Detect.liftPoly K t) =
    (eval (raw x) t : K) from eval_liftPoly (raw x) t]
  have hu := congrArg (Int.cast : ℤ → K) (h.table i)
  simp only [Data.left, Int.cast_add, Int.cast_mul, Int.cast_pow, grid, exponent, Bool.false_eq_true,
    ↓reduceIte] at hu
  rw [mul_assoc] at hu
  exact hu

theorem movingLabels [CharP K p] {Λ : Type} {S : Set (Col d → ℤ)} {T : Λ → Col d → ℤ}
    (hm : ∀ a, T a ∈ S) (hv : ∀ x ∈ S, (grid L J k l b B B' t).Valid (raw x) (readAll x))
    (hn : ∀ a, eval (T a) (mZero d b t) ≠ 0)
    (hp : ∀ a, (eval (T a) (mZero d b t)).natAbs < p)
    (δ : Λ → Bool → ℤ) (z : Bool → ℤ)
    (hd : ∀ a, |δ a false| ≤ (k:ℤ) ∧ |δ a true| ≤ (l:ℤ))
    (hs : ∀ a i, raw (T a) i = z i + δ a i) :
    Detect.MovingLabels k l b B B' (axis false) (axis true) (fivePoly d)
      (Detect.liftPoly K t) (remPoly K d) (quoPoly K d)
      (witt p m K '' S) (fun a => witt p m K (T a)) := by
  refine ⟨fun a => Set.mem_image_of_mem _ (hm a), ?_, ?_, ?_, ?_, ⟨δ,fun i => z i,hd,?_⟩⟩
  · intro a
    rw [base_witt, ← lift_mZero, eval_liftPoly]
    exact cast_ne_zero (hn a) (hp a)
  · rintro _ ⟨x,hx,rfl⟩
    exact witt_centers x (hv x hx) false
  · rintro _ ⟨x,hx,rfl⟩
    exact witt_centers x (hv x hx) true
  · rintro _ ⟨x,hx,rfl⟩ i
    exact witt_table x (hv x hx) i
  · intro a i
    rw [read_witt, eval_axis, ← Int.cast_add, ← hs]
    rfl

end Consecutive.HighLabels

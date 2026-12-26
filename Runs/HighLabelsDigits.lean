module

public import Runs.HighLabelsLift

/-!
# Encoding target and helper labels with the same integer polynomials
-/

@[expose] public section
noncomputable section
namespace Consecutive.HighLabels

open MvPolynomial WittGrid WittGrid.Five

variable {ι : Type}

variable {len : Entry ι → ℕ} {N : ℕ}

def raw (x : Col len → ℤ) (j : Bool) : ℤ := x (axis j)
def readAll (x : Col len → ℤ) (e : Entry ι) : ℤ := eval x (readPoly len e)

theorem card_col [Fintype ι] (len : Entry ι → ℕ) :
    Fintype.card (Col len) = 3 + ∑ e, len e := by
  simp only [Col, Fintype.card_sum, Fintype.card_option, Fintype.card_sigma,
    Fintype.card_fin, Fintype.card_bool]
  omega

theorem exists_target (len : Entry ι → ℕ) {θ : ℕ} (hθ : 0 < θ)
    (z : Bool → ℤ) (v : Entry ι → ℤ)
    (h : ∀ e, (v e).natAbs < θ ^ len e) :
    ∃ x : Col len → ℤ, raw x = z ∧ x radix = (θ:ℤ) ∧ readAll x = v ∧
      ∀ e i, (x (digit e i)).natAbs < θ := by
  choose u hu hb using fun e => Realize.exists_digits hθ (h e)
  refine ⟨pack z θ u,rfl,rfl,?_,hb⟩
  ext e
  rw [readAll, eval_readPoly]
  exact hu e

/-- Residue representatives in all coordinates, corrected exactly in
the units column for each decoded entry. -/
def update (N : ℕ) (x : Col len → ℤ) (z' : Bool → ℤ) (v' : Entry ι → ℤ) :
    Col len → ℤ :=
  pack z' (small N (x radix)) (fun e => Realize.correct (small N (x radix))
    (v' e) (fun i => small N (x (digit e i))))

variable {x : Col len → ℤ} {z' : Bool → ℤ} {v' : Entry ι → ℤ}

@[simp] theorem update_raw : raw (update N x z' v') = z' := rfl

@[simp] theorem update_read (hn : ∀ e, 0 < len e) :
    readAll (update N x z' v') = v' := by
  ext e
  rw [readAll, eval_readPoly]
  exact Realize.read_correct (hn e) _ _ _

theorem update_cast [NeZero N]
    (hz : ∀ i, (z' i : ZMod N) = raw x i)
    (hv : ∀ e, (v' e : ZMod N) = readAll x e) :
    ∀ j, (update N x z' v' j : ZMod N) = x j := by
  rintro (j | _ | ⟨e,i⟩)
  · exact hz j
  · exact small_cast _
  · refine (Realize.map_correct (f:=Int.castRingHom (ZMod N)) (θ:=small N (x radix))
      (u:=fun i => small N (x (digit e i))) (v:=v' e) ?_ i).trans (small_cast _)
    simp only [Int.coe_castRingHom, small_cast, hv, readAll, eval_readPoly]
    exact Realize.map_read (Int.castRingHom (ZMod N)) _ _

theorem read_natAbs {n N : ℕ} {θ : ℤ} (hN : 0 < N) (hθ : θ.natAbs ≤ N)
    (v : Fin n → ℤ) (hv : ∀ i, (v i).natAbs ≤ N) :
    (Realize.read θ v).natAbs ≤ n * N^n := by
  unfold Realize.read
  apply (Int.natAbs_sum_le ..).trans
  apply (Finset.sum_le_card_nsmul _ _ (N^n) ?_).trans
  · simp
  · intro i _
    rw [Int.natAbs_mul,Int.natAbs_pow]
    exact (Nat.mul_le_mul (hv i) (Nat.pow_le_pow_left hθ _)).trans
      (by rw [← pow_succ']; exact Nat.pow_le_pow_right hN i.isLt)

theorem update_digit_le [NeZero N] (e : Entry ι) (i : Fin (len e)) :
    (update N x z' v' (digit e i)).natAbs ≤
      N + ((v' e).natAbs + len e * N^len e) := by
  let u := fun j => small N (x (digit e j))
  let θ := small N (x radix)
  change (Realize.correct θ (v' e) u i).natAbs ≤ _
  unfold Realize.correct
  apply (Int.natAbs_add_le ..).trans
  refine Nat.add_le_add (small_lt _).le ?_
  split
  · exact (Int.natAbs_sub_le ..).trans (Nat.add_le_add_left
      (read_natAbs (NeZero.pos N) (small_lt _).le u (fun _ => (small_lt _).le)) _)
  · exact Nat.zero_le _

namespace Data

def lift (a : Data ι) (N : ℕ) (x : Col len → ℤ) : Col len → ℤ :=
  let D := readAll x divSlot
  update N x (fun i => multiple N D (raw x i)) (a.helper N (raw x) D)

variable (a : Data ι)

theorem lift_valid (hn : ∀ e, 0 < len e) (N : ℕ) (x : Col len → ℤ) :
    a.Valid (raw (a.lift N x)) (readAll (a.lift N x)) := by
  simp only [lift, update_read hn, update_raw]
  exact a.helper_valid ..

theorem lift_cast [NeZero N] (x : Col len → ℤ) {D : ℤ}
    (h : a.Valid (raw x) (readAll x)) (he : readAll x = a.target (raw x) D)
    (hD : IsUnit (D : ZMod N)) :
    ∀ j, (a.lift N x j : ZMod N) = x j := by
  unfold lift
  rw [he] at h ⊢
  apply update_cast (fun _ => multiple_cast hD _)
  intro e
  rw [he]
  exact helper_cast hD h e

theorem lift_cast_prime {ℓ s D : ℕ} (x : Col len → ℤ)
    (h : a.Valid (raw x) (readAll x)) (he : readAll x = a.target (raw x) D)
    (hp : ℓ.Prime) (hd : ¬ ℓ ∣ D) (j : Col len) :
    a.lift (ℓ^s) x j ≡ x j [ZMOD (ℓ^s : ℕ)] := by
  have : NeZero (ℓ^s) := ⟨pow_ne_zero _ hp.ne_zero⟩
  apply (ZMod.intCast_eq_intCast_iff ..).mp
  refine a.lift_cast x h he ?_ j
  rw [Int.cast_natCast, ZMod.isUnit_iff_coprime]
  exact Nat.Coprime.pow_right _ (hp.coprime_iff_not_dvd.mpr hd).symm

end Data

end Consecutive.HighLabels

module

public import Runs.HighLabelsMoving
public import Runs.CRTAxes

/-!
# Simultaneous integer labels on a translated rectangular grid
-/

@[expose] public section
noncomputable section
namespace Consecutive.HighLabels

open MvPolynomial WittGrid WittGrid.Five

variable {ι : Type}

open IntegerProbe

variable {Λ : Type} {a : Data ι} {len : Entry ι → ℕ}
variable {d : ℕ} {X : Bool → ℕ} {u : Λ → Bool → ℤ}
  {h : Bool → ℕ} {θ : ℕ}

def node (X : Bool → ℕ) (u : Λ → Bool → ℤ) (l : Λ) (i : Bool) : ℤ :=
  (X i : ℤ) + u l i

def boxes (X : Bool → ℕ) (h : Bool → ℕ) (i : Bool) : Finset ℤ :=
  Finset.Icc ((X i:ℤ) - h i) ((X i:ℤ) + h i)

@[simp] theorem boxes_card (i : Bool) : (boxes X h i).card = 2*h i+1 := by
  rw [boxes,Int.card_Icc]
  omega

theorem boxes_small {ℓ : ℕ} (hℓ : ∀ i, 2*h i < ℓ) : Small (boxes X h) ℓ := by
  intro i v hv w hw
  rw [boxes,Finset.mem_Icc] at hv hw
  have := hℓ i
  omega

theorem spanCost_boxes (c : Bool → ℝ) (ω : ℝ) :
    spanCost (weights len c ω) axis (boxes X h) =
    (2*(h false:ℝ)+1)*c false + (2*(h true:ℝ)+1)*c true := by
  simp [spanCost]

/-- One choice of integer labels before the simulation primes are fixed. -/
structure Family (a : Data ι) (len : Entry ι → ℕ) (d : ℕ)
    (X : Bool → ℕ) (u : Λ → Bool → ℤ) (θ : ℕ) (x : Λ → Col len → ℤ) : Prop where
  length_pos : ∀ e, 0 < len e
  common : ∀ i, d ∣ Ratio.P (X i) (a.k i)
  shift : ∀ l i, |u l i| ≤ (a.k i : ℤ)
  coords : ∀ l, raw (x l) = node X u l
  entries : ∀ l, readAll (x l) = a.target (node X u l) d
  base : ∀ l, x l radix = (θ : ℤ)
  size : ∀ l e i, (x l (digit e i)).natAbs < θ

variable {x : Λ → Col len → ℤ}

theorem exists_family (hn : ∀ e, 0 < len e) (hθ : 0 < θ)
    (hD : ∀ i, d ∣ Ratio.P (X i) (a.k i))
    (hu : ∀ l i, |u l i| ≤ (a.k i : ℤ))
    (hv : ∀ l e, (a.target (node X u l) d e).natAbs < θ ^ len e) :
    ∃ x, Family a len d X u θ x := by
  choose x hx hbase hx' hb using fun l =>
    exists_target len hθ (node X u l) (a.target (node X u l) d) (hv l)
  exact ⟨x,hn,hD,hu,hx,hx',hbase,hb⟩

namespace Family

variable (F : Family a len d X u θ x)
include F

theorem valid (l : Λ) : a.Valid (raw (x l)) (readAll (x l)) := by
  rw [F.coords,F.entries]
  exact Data.valid_shift F.common (F.shift l)

theorem divisor (l : Λ) : readAll (x l) divSlot = d := by rw [F.entries,Data.target_divSlot]

theorem axes (hi : Function.Injective u) (hb : ∀ l i, |u l i| ≤ (h i : ℤ)) :
    Axes x axis (boxes X h) := by
  constructor
  · intro l i
    change raw (x l) i ∈ _
    rw [F.coords, node, boxes, Finset.mem_Icc]
    have := abs_le.mp (hb l i)
    omega
  · intro l l' he
    apply hi
    funext i
    have ha : raw (x l) i = raw (x l') i := congrFun he i
    rw [F.coords,F.coords,node,node] at ha
    exact add_left_cancel ha

theorem mZero_eq (l : Λ) :
    eval (x l) (mZero len a.b a.t) = (d : ℤ)^a.b * eval (node X u l) a.t := by
  rw [eval_mZero,F.divisor,F.coords]

theorem hit (hd : 0 < d) (ht : ∀ l, eval (node X u l) a.t ≠ 0) (l : Λ) :
    eval (x l) (mZero len a.b a.t) ≠ 0 := by
  rw [F.mZero_eq]
  exact mul_ne_zero (pow_ne_zero _ (by omega)) (ht l)

theorem lift_congr {ℓ : ℕ} (hp : ℓ.Prime) (hd : ¬ ℓ ∣ d) (s : ℕ) (l : Λ) (j : Col len) :
    x l j ≡ a.lift (ℓ^s) (x l) j [ZMOD (ℓ^s : ℕ)] :=
  (a.lift_cast_prime _ (F.valid l) (by rw [F.coords,F.entries]) hp hd j).symm

theorem lift_congr_one {ℓ s : ℕ} (hp : ℓ.Prime) (hd : ¬ ℓ ∣ d)
    (hs : 0 < s) (l : Λ) (j : Col len) :
    x l j ≡ a.lift (ℓ^s) (x l) j [ZMOD ℓ] :=
  Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr (dvd_pow_self ℓ hs.ne')) (F.lift_congr hp hd s l j)

end Family

/-- Targets and a group of lifted labels for each simulation prime. -/
def group (a : Data ι) (x : Λ → Col len → ℤ) (S : Finset ℕ) (s : ℕ) :
    Set (Col len → ℤ) :=
  Set.range x ∪ {z | ∃ ℓ ∈ S, ∃ l, z = a.lift (ℓ^s) (x l)}

theorem Family.group_valid (F : Family a len d X u θ x) (S : Finset ℕ) (s : ℕ)
    (z : Col len → ℤ) (hz : z ∈ group a x S s) :
    a.Valid (raw z) (readAll z) := by
  rcases hz with ⟨l,rfl⟩ | ⟨ℓ,_,l,rfl⟩
  · exact F.valid _
  · exact a.lift_valid F.length_pos _ _

end Consecutive.HighLabels

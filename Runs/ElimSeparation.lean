module

public import Runs.ElimGeometry
public import Runs.ProjForm

/-!
# Simultaneous separation over a fixed set of directions

A sequence separated by a fixed proportion from each rational line has
a uniform proportion for the finitely many directions used in elimination.
-/

@[expose] public section
namespace Consecutive.Elim.Direction
open Real Filter Consecutive.Detect

variable {A k l x y : ℕ} {c : ℝ}

def Separation (A : ℕ) (c : ℝ) (x y : ℕ) : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b → a ≤ A → b ≤ A →
    c * max (x:ℝ) (y:ℝ) ≤ |(a:ℝ) * x - (b:ℝ)*y|

lemma finite_separation {ι : Type*} {f : Filter ι} {x y : ι → ℕ}
    (s : Finset (ℕ × ℕ))
    (hs : ∀ i ∈ s, ∃ c : ℝ, 0 < c ∧ ∀ᶠ t in f,
      c * max (x t:ℝ) (y t:ℝ) ≤ |(i.1:ℝ) * x t - (i.2:ℝ)*y t|) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ᶠ t in f, ∀ i ∈ s,
      c * max (x t:ℝ) (y t:ℝ) ≤ |(i.1:ℝ) * x t - (i.2:ℝ)*y t| := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,one_pos,le_rfl,Eventually.of_forall fun _ => by simp⟩
  | @insert i s hi ih =>
    obtain ⟨u,hu,he⟩ := hs i (by simp)
    obtain ⟨v,hv,hv1,hv'⟩ := ih (fun j hj => hs j (by simp [hj]))
    refine ⟨min u v,lt_min hu hv,(min_le_right _ _).trans hv1,?_⟩
    filter_upwards [he,hv'] with t ht ht'
    intro j hj
    have hnn : 0 ≤ max (x t:ℝ) (y t:ℝ) := (Nat.cast_nonneg _).trans (le_max_left _ _)
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hnn).trans ht
    · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hnn).trans (ht' j hj)

theorem eventual_separation {ι : Type*} {f : Filter ι} {x y : ι → ℕ} (A : ℕ)
    (h : ∀ a b : ℕ, 0 < a → 0 < b → ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in f,
      c * max (x i:ℝ) (y i:ℝ) ≤ |(a:ℝ) * x i - (b:ℝ)*y i|) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ᶠ i in f, Separation A c (x i) (y i) := by
  let s := Finset.Icc 1 A ×ˢ Finset.Icc 1 A
  obtain ⟨c,hc,hc1,h'⟩ := finite_separation (x:=x) (y:=y) (f:=f) s
    (fun j hj => h j.1 j.2 (Finset.mem_Icc.mp (Finset.mem_product.mp hj).1).1
      (Finset.mem_Icc.mp (Finset.mem_product.mp hj).2).1)
  refine ⟨c,hc,hc1,?_⟩
  filter_upwards [h'] with i hi
  intro a b ha hb hA hB
  exact hi (a,b) (Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ha,hA⟩,
    Finset.mem_Icc.mpr ⟨hb,hB⟩⟩)

def point (x y : ℕ) (i : Bool) : ℤ := if i then y else x

@[simp] lemma value_point (x y : ℕ) (ν : Direction A k l) :
    directionValue (point x y) ν = ν.val.1 * x + ν.val.2 * y := by simp [point,directionValue]

noncomputable def scale (ν : Direction A k l) (x y : ℕ) : ℝ :=
  if ν.val.1 = 0 then y else if ν.val.2 = 0 then x else max (x:ℝ) (y:ℝ)

lemma min_le_scale (ν : Direction A k l) (x y : ℕ) :
    min (x:ℝ) (y:ℝ) ≤ ν.scale x y := by
  unfold scale
  split
  · exact min_le_right _ _
  · split
    · exact min_le_left _ _
    · exact (min_le_left _ _).trans (le_max_left _ _)

lemma scale_pos (ν : Direction A k l) (hx : 0 < x) (hy : 0 < y) : 0 < ν.scale x y :=
  (lt_min (Nat.cast_pos.mpr hx) (Nat.cast_pos.mpr hy)).trans_le (min_le_scale _ _ _)

lemma value_upper (ν : Direction A k l) (x y : ℕ) :
    |(directionValue (point x y) ν : ℝ)| ≤ (2*A+1)*ν.scale x y := by
  have ha : |(ν.val.1:ℝ)| ≤ (A:ℝ) := by
    simpa using (Nat.cast_le (α:=ℝ)).mpr ν.property.1
  have hb : |(ν.val.2:ℝ)| ≤ (A:ℝ) := by
    simpa using (Nat.cast_le (α:=ℝ)).mpr ν.property.2.1
  rw [value_point, Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul,Nat.abs_cast,Nat.abs_cast]
  have px : (0:ℝ) ≤ x := by positivity
  have py : (0:ℝ) ≤ y := by positivity
  have pA : (0:ℝ) ≤ A := by positivity
  unfold scale
  split
  · next h =>
    rw [h,Int.cast_zero,abs_zero,zero_mul,zero_add]
    exact mul_le_mul_of_nonneg_right (by linarith) py
  · split
    · next h =>
      rw [h,Int.cast_zero,abs_zero,zero_mul,add_zero]
      exact mul_le_mul_of_nonneg_right (by linarith) px
    · have h1 := mul_le_mul ha (le_max_left (x:ℝ) (y:ℝ)) px pA
      have h2 := mul_le_mul hb (le_max_right (x:ℝ) (y:ℝ)) py pA
      linarith [le_max_left (x:ℝ) (y:ℝ)]

lemma value_lower (ν : Direction A k l) (hc : c ≤ 1) (h : Separation A c x y) :
    c*ν.scale x y ≤ |(directionValue (point x y) ν : ℝ)| := by
  rw [value_point, Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast]
  have hsign := ν.property.2.2.2.1
  have px : (0:ℝ) ≤ x := by positivity
  have py : (0:ℝ) ≤ y := by positivity
  unfold scale
  by_cases ha : ν.val.1 = 0
  · have hb : ν.val.2 = 1 := by omega
    simpa [ha,hb] using mul_le_mul_of_nonneg_right hc py
  rw [ite_eq_right ha]
  have hpa : (1:ℝ) ≤ (ν.val.1:ℝ) := by exact_mod_cast (show 1 ≤ ν.val.1 by omega)
  have hx := le_mul_of_one_le_left px hpa
  by_cases hb : ν.val.2 = 0
  · rw [ite_eq_left hb,hb,Int.cast_zero,zero_mul,add_zero]
    exact (mul_le_mul_of_nonneg_right (hc.trans hpa) px).trans (le_abs_self _)
  rw [ite_eq_right hb]
  rcases lt_or_gt_of_ne hb with hneg|hpos
  · have eh := h ν.val.1.natAbs ν.val.2.natAbs (by omega) (by omega)
      ν.property.1 ν.property.2.1
    have ea : (ν.val.1.natAbs:ℝ) = (ν.val.1:ℝ) := by
      simpa using congrArg (Int.cast : ℤ → ℝ) (show (ν.val.1.natAbs:ℤ) = ν.val.1 by omega)
    have eb : (ν.val.2.natAbs:ℝ) = -(ν.val.2:ℝ) := by
      simpa using congrArg (Int.cast : ℤ → ℝ) (show (ν.val.2.natAbs:ℤ) = -ν.val.2 by omega)
    rw [ea,eb,neg_mul,sub_neg_eq_add] at eh
    exact eh
  · have hpb : (1:ℝ) ≤ (ν.val.2:ℝ) := by exact_mod_cast (show 1 ≤ ν.val.2 by omega)
    have hy := le_mul_of_one_le_left py hpb
    have hle := mul_le_mul_of_nonneg_right hc (px.trans (le_max_left _ (y:ℝ)))
    rw [one_mul] at hle
    apply hle.trans
    apply le_trans _ (le_abs_self _)
    exact max_le (by linarith) (by linarith)

lemma value_ne_zero (ν : Direction A k l) (hx : 0 < x) (hy : 0 < y)
    (hc : 0 < c) (hc1 : c ≤ 1) (h : Separation A c x y) :
    directionValue (point x y) ν ≠ 0 :=
  Int.cast_ne_zero.mp (abs_pos.mp ((mul_pos hc (scale_pos ν hx hy)).trans_le (value_lower ν hc1 h)))

end Consecutive.Elim.Direction

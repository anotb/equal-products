module

public import Runs.ElimNodes

/-!
# Small normals from two thin rectangles

Use a thin strip in each orientation. One bounds the horizontal component
of a period, the other the vertical component. Collinearity followed by
integer cancellation yields the two bounds on a primitive normal.
-/

public section
namespace Consecutive.Elim
open MvPolynomial
open scoped Polynomial

variable {F : Type*} [Field F] {P B : MvPolynomial Bool F}
variable {k l N M A d e : ℕ}

lemma strip_collision (hm : mixed P)
    (hd : bideg P < N) (hk : k ≤ N) (hl : l ≤ N)
    (hchar : Function.Injective (fun i : Fin N => (i.val : F)))
    (f : Fin k → Fin l → Fin M) (horb : ∀ i j s t, f i j = f s t →
      move ((s.val:F)-i.val) ((t.val:F)-j.val) P = P)
    (hu : d ≤ k) (hv : e ≤ l) (hsize : M < d*e) :
    ∃ u v : ℤ, u ≠ 0 ∧ v ≠ 0 ∧ u.natAbs < d ∧ v.natAbs < e ∧
      move (u : F) (v : F) P = P := by
  let g (s : Fin d × Fin e) := f (Fin.castLE hu s.1) (Fin.castLE hv s.2)
  obtain ⟨⟨i,j⟩,⟨s,t⟩,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by simpa using hsize)
  let u := (s.val:ℤ) - i.val
  let v := (t.val:ℤ) - j.val
  have h1 : u.natAbs < d := by dsimp [u]; omega
  have h2 : v.natAbs < e := by dsimp [v]; omega
  have hp : move (u:F) (v:F) P = P := by
    simp only [u,v,Int.cast_sub,Int.cast_natCast]
    exact horb (Fin.castLE hu i) (Fin.castLE hv j) (Fin.castLE hu s) (Fin.castLE hv t) he
  have hne' : ¬ (u = 0 ∧ v = 0) := by
    rintro ⟨h,h'⟩
    apply hne
    dsimp [u] at h
    dsimp [v] at h'
    simp only [Prod.mk.injEq, Fin.ext_iff]
    omega
  refine ⟨u,v,?_,?_,h1,h2,hp⟩
  · intro h
    rw [h,Int.cast_zero] at hp
    exact hne' ⟨h,cast_short (by omega) hchar (period_Y hp hm.2 hd hchar)⟩
  · intro h
    rw [h,Int.cast_zero] at hp
    exact hne' ⟨cast_short (by omega) hchar (period_X hp hm.1 hd hchar),h⟩

/-- The normal extracted from two strip collisions is small in both coordinates. -/
theorem mixed_form (hm : mixed P) (hA : A < k) (hA' : A < l)
    (hd : bideg P < N) (hk : k ≤ N) (hl : l ≤ N) (hdet : 2*k*l < N)
    (hchar : Function.Injective (fun i : Fin N => (i.val : F)))
    (f : Fin k → Fin l → Fin (A*min k l)) (horb : ∀ i j s t, f i j = f s t →
      move ((s.val:F)-i.val) ((t.val:F)-j.val) P = P) :
    ∃ ν : Direction A k l, ∃ q : F[X], P = Polynomial.aeval (Direction.form F ν) q := by
  have hcomp : max k l ≤ A * min k l := by
    apply max_le
    · by_contra! h
      obtain ⟨u,v,_,hv,_,hv',_⟩ := strip_collision hm hd hk hl hchar f horb
        (le_refl k) (by omega : 1 ≤ l) (by simpa using h)
      omega
    · by_contra! h
      obtain ⟨u,v,hu,_,hu',_,_⟩ := strip_collision hm hd hk hl hchar f horb
        (by omega : 1 ≤ k) (le_refl l) (by simpa using h)
      omega
  have h1 : A * min k l < (A+1) * l := by
    rw [add_mul,one_mul]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left A (min_le_right _ _)) (by omega)
  have h2 : A * min k l < k * (A+1) := by
    rw [mul_comm k,add_mul,one_mul]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left A (min_le_left _ _)) (by omega)
  obtain ⟨u,v,hu,hv,hu',hv',h⟩ := strip_collision hm hd hk hl hchar f horb
    (Nat.succ_le_of_lt hA) (le_refl l) h1
  obtain ⟨w,z,_,hz,hw',hz',h'⟩ := strip_collision hm hd hk hl hchar f horb
    (le_refl k) (Nat.succ_le_of_lt hA') h2
  have he : u*z - w*v = 0 := by
    apply cast_short ((determinant_bound (by omega : u.natAbs ≤ k) hv'.le hw'.le
      (by omega : z.natAbs ≤ l)).trans_lt hdet) hchar
    rw [Int.cast_sub,Int.cast_mul,Int.cast_mul]
    exact period_det h h' hm.1 hd hchar
  obtain ⟨a,b,ha,hb,ha',hb',hab,hp⟩ := short_normal hu hv hz
    (Nat.le_of_lt_succ hu') (Nat.le_of_lt_succ hz') he
  let ν : Direction A k l :=
    ⟨(a,b),ha',hb',hab,Or.inl ha,Or.inr (Or.inr hcomp)⟩
  refine ⟨ν,period_form h (fun hv0 => hv (cast_short (hv'.trans_le hl) hchar hv0))
    hd hchar (fun ha0 => ha.ne' (cast_short (ha'.trans_lt (hA.trans_le hk)) hchar ha0)) ?_⟩
  change (a:F)*u + (b:F)*v = 0
  simpa only [Int.cast_add,Int.cast_mul,Int.cast_zero] using congrArg (Int.cast : ℤ → F) hp

end Consecutive.Elim

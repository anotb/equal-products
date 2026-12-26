module

public import Runs.ElimPrepare

/-!
# Quantifier order for the moving detector
-/

public section
namespace Consecutive.Final.PairShape
open Real Filter Ratio Elim

variable {x k y l : ℕ → ℕ} {M E : ℕ → ℝ} {U γ ε ω : ℝ}

/-- All real and integer inputs of the moving detector are available
eventually, with the auxiliary constants chosen uniformly along the
sequence. -/
theorem eventual_frame (h : PairShape x k y l M) (hnc : NoCancellation x y)
    (hbig : BigGCD x k y l M γ) (P : Plan U γ)
    (hsize : ∀ᶠ n in atTop, M n ≤ U*(k n * log (x n)) ∧
      k n * log (x n) ≤ U*M n ∧ M n ≤ U*(l n * log (y n)) ∧
      l n * log (y n) ≤ U*M n)
    (hω : 0 < ω) (hω' : ω ≤ P.precision) (hε : 0 < ε)
    (htilt : ∀ᶠ n in atTop, ε*M n ≤ E n ∧ E n ≤ M n) :
    ∀ᶠ n in atTop, Plan.Frame P (x n) (k n) (y n) (l n) (M n) ω (E n) := by
  obtain ⟨c,hc,hc1,hsep⟩ := Direction.eventual_separation (x:=x) (y:=y) P.e hnc
  filter_upwards [hsize,hbig,hsep,h.pos,h.mass_pos,h.endpoints_large,h.endpoint_logs hε,
    h.endpoints_constant P hc,h.error_small P c hω,htilt,h.log_room hω hε,
    axis_small P h.fst,axis_small P h.snd,h.small_const (log 2) 1 one_pos]
    with n hsz hd hs hp hm hlarge hlog he herr hE h3 hk hl h2
  obtain ⟨h1x,h2x,h1y,h2y⟩ := hsz
  obtain ⟨hx,hy⟩ := hp
  obtain ⟨hx',hy'⟩ := hlarge
  obtain ⟨hke,hk0,hkD,hk'⟩ := hk
  obtain ⟨hle,hl0,hlD,hl'⟩ := hl
  have hu := P.U_pos
  have hkw := Direction.weight_range hm hu h1x h2x
  have hlw := Direction.weight_range hm hu h1y h2y
  have wx := hk' _ (Direction.coord_nonneg hx hm) hkw.2
  have wy := hl' _ (Direction.coord_nonneg hy hm) hlw.2
  have hlt : (k n:ℝ)*log 2 ≤ M n := by
    rw [one_mul] at h2
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_max_left ..))
      (log_nonneg (by norm_num : (1:ℝ) ≤ 2))).trans h2.le
  have hd' := Direction.divisor_upper (y n) (l n) (by omega) (by omega) h2x hlt
  have htilt0 := (mul_pos hε hm).le.trans hE.1
  have htilt3 := h3.trans (mul_le_mul_of_nonneg_left hE.1 hω.le)
  have hg : γ ≤ Plan.dNorm (x n) (k n) (y n) (l n) (M n) := (le_div_iff₀ hm).mpr hd
  have hg' : Plan.dNorm (x n) (k n) (y n) (l n) (M n) ≤ U+1 := by
    apply (div_le_iff₀ hm).mpr
    simpa [Direction.divisor, Plan.gcdNat] using hd'
  refine ⟨hm,hω,hω',htilt0,hE.2,htilt3,hx',hy',hk0,hl0,hke,hle,hkD,hlD,h2x,h2y,
    hkw.1,hlw.1,?_,?_,hg,hg',Direction.mass_range P.e P.N hx hy hm hu.le h2x h2y,?_,?_⟩
  · intro i
    cases i
    · have hnx : (1:ℝ) < x n := Nat.one_lt_cast.mpr (by omega)
      exact ⟨div_pos (log_pos hnx) hm,wx.1⟩
    · have hny : (1:ℝ) < y n := Nat.one_lt_cast.mpr (by omega)
      exact ⟨div_pos (log_pos hny) hm,wy.1⟩
  · rw [mul_max_of_nonneg _ _ (Nat.cast_nonneg P.e)]
    exact max_le wx.2 wy.2
  · intro u hu i
    have hshift (j : Bool) := (hu j).trans (Nat.cast_le.mpr (P.widths_le (k n) (l n) j))
    cases i
    · simpa [Plan.axisCost,Plan.endpoints] using
        Direction.raw_axis hm (by omega : k n < x n) hE.1 hlog.1 (u false) (hshift false)
    · simpa [Plan.axisCost,Plan.endpoints] using
        Direction.raw_axis hm (by omega : l n < y n) hE.1 hlog.2 (u true) (hshift true)
  · intro u hu
    obtain ⟨hdiv,_,hne,ht,ht',hcore⟩ := Direction.high_precise
      (P.precision_small hω.le hω').2.1 hx hy hm P.U_pos.le h2x h2y hc hc1 hs P.grid_pos
      P.grid_width (Nat.mul_div_le (k n) P.H) (Nat.mul_div_le (l n) P.H) P.grid_loss he herr
      (Direction.divisor_pos (x n) (k n) (y n) (l n)).ne'
      (Direction.delta_eq _ _ _ _ P.b hm) u (hu false) (hu true)
    rw [← P.delta_eq] at hcore
    exact ⟨hdiv,hne,ht,ht',hcore⟩

end Consecutive.Final.PairShape

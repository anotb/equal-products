module

public import Runs.ElimFrameData

/-!
# Independent slack for the raw targets

The shrinkage of the rectangle is chosen from the saving g. The
remaining error in each target value can later be made smaller than
the digit width ω, without revisiting that rectangle.
-/

public section
namespace Consecutive.Elim.Direction
open Real Consecutive.Detect

variable {A k l hx hy H U x y b : ℕ} {g M C c Δ : ℝ} {D : ℤ}

theorem high_precise {ω : ℝ} (hω : ω ≤ g/2)
    (hx0 : 0 < x) (hy0 : 0 < y) (hM : 0 < M) (hC : 0 ≤ C)
    (hX : k * log x ≤ C * M) (hY : l * log y ≤ C * M)
    (hc : 0 < c) (hc1 : c ≤ 1) (hsep : Separation A c x y)
    (hH : 0 < H) (hU : 4*A*A ≤ H*U)
    (hx' : H*hx ≤ k) (hy' : H*hy ≤ l)
    (hs : 8 * cap A * (A:ℝ)*A*C ≤ g*H)
    (hbig : 4*(U:ℝ)*(max k l:ℕ) ≤ c * min (x:ℝ) (y:ℝ))
    (herr : (logError A c+log 2) * (cap A * (U:ℝ) * (max k l:ℕ)) ≤ ω*M)
    (hD : D ≠ 0) (hΔ : b * log D = Δ * M)
    (u : Bool → ℤ) (hu : |u false| ≤ hx) (hv : |u true| ≤ hy) :
    let τ := mass A k l U x y M
    let T := target A k l U x y u
    let W := common A k l U x y hx hy
    D^b * W ∣ D^b * T ∧ D^b * T ≠ 0 ∧ D^b * W ≠ 0 ∧
      T ≠ 0 ∧ |(T:ℝ)| ≤ exp ((τ+ω)*M) ∧ (Δ + τ - g)*M ≤ log (D^b * W : ℤ) := by
  let I := Direction A k l
  let n := fun ν : I => U * ν.length
  let e := fun ν : I => ν.radius hx hy
  let a := fun ν : I => ν.cost (log x/M) (log y/M)
  have he (ν : I) := radius_small ν hH hU hx' hy'
  have hs' := loss_upper (a:=a) hC
    (fun ν => cost_nonneg ν (coord_nonneg hx0 hM) (coord_nonneg hy0 hM))
    (fun ν => coord_cap ν hx0 hy0 hM hX hY) hH hx' hy' hs
  have herr' := (mul_le_mul_of_nonneg_left (width_upper A k l U)
    (add_nonneg (logError_nonneg A c) (log_nonneg (by norm_num : (1:ℝ) ≤ 2)))).trans herr
  have herr'' := herr'.trans (show ω*M ≤ g*M/2 by
    linarith only [mul_le_mul_of_nonneg_right hω hM.le])
  obtain ⟨hdiv,hne,hne',ht,hcore⟩ := moving_core (directionValue (point x y)) (directionValue u)
    n e a D b hD hΔ hM.le (fun ν => value_ne_zero ν hx0 hy0 hc hc1 hsep)
    (fun ν => value_large ν (he ν) hc hc1 hsep hbig) he
    (fun ν => value_displacement ν u hu hv) (logError_nonneg A c)
    (fun ν => log_error ν hx0 hy0 hM hc hc1 hsep) (τ:=mass A k l U x y M) rfl hs' herr''
  simp only [target,eval_formProduct_shift]
  have htne := right_ne_zero_of_mul hne
  refine ⟨hdiv,hne,hne',htne,?_,hcore⟩
  rw [← log_le_iff_le_exp (abs_pos.mpr (Int.cast_ne_zero.mpr htne)),log_abs,add_mul]
  exact ht.trans (add_le_add le_rfl herr')

lemma raw_axis {ε E : ℝ} (hM : 0 < M) (hk : k < x)
    (htilt : ε * M ≤ E) (hlog : log 2 ≤ ε * log x)
    (u : ℤ) (hu : |u| ≤ k) :
    |((x + u : ℤ):ℝ)| + 1 ≤ exp ((log x / M)*(M+E)) := by
  have hx : 0 < x := by omega
  have h1 : |((x + u : ℤ):ℝ)| + 1 ≤ 2*x := by
    exact_mod_cast (show |(x:ℤ) + u| + 1 ≤ 2*x by
      rw [abs_le] at hu
      rw [abs_of_nonneg (show 0 ≤ (x:ℤ)+u by omega)]
      omega)
  have h2 := mul_le_mul_of_nonneg_left htilt (coord_nonneg hx hM)
  have h3 : log x / M * (ε*M) = ε*log x := by field_simp
  apply h1.trans
  rw [← log_le_iff_le_exp (by positivity),log_mul (by norm_num) (by positivity),
    mul_add, div_mul_cancel₀ _ hM.ne']
  linarith only [h2,h3,hlog]

end Consecutive.Elim.Direction

module

public import Runs.ElimBudget

/-!
# The common divisor and both heights in the moving-length case

The only pointwise assumptions here concern the four input integers,
the separation and size of the endpoints, and the grid constants.
No hypothesis on the individual linear forms is needed.
-/

@[expose] public section
namespace Consecutive.Elim.Direction
open Real Consecutive.Detect

variable {A k l hx hy H U x y b : ℕ} {g M C c Δ : ℝ} {D : ℤ}

noncomputable def mass (A k l U x y : ℕ) (M : ℝ) : ℝ :=
  ∑ ν : Direction A k l, (↑(U * ν.length : ℕ) : ℝ) * ν.cost (log x/M) (log y/M)

noncomputable def common (A k l U x y hx hy : ℕ) : ℤ :=
  ∏ ν : Direction A k l,
    core (directionValue (point x y) ν) (U*ν.length) (ν.radius hx hy)

noncomputable def target (A k l U x y : ℕ) (u : Bool → ℤ) : ℤ :=
  MvPolynomial.eval (point x y + u)
    (formProduct (fun ν : Direction A k l => U * ν.length))

lemma coord_nonneg (hx : 0 < x) (hM : 0 < M) : 0 ≤ log x / M :=
  div_nonneg (log_nonneg (Nat.one_le_cast.mpr hx)) hM.le

lemma coord_cap (ν : Direction A k l) (hx : 0 < x) (hy : 0 < y) (hM : 0 < M)
    (hX : k * log x ≤ C * M) (hY : l * log y ≤ C * M) :
    ν.length * ν.cost (log x/M) (log y/M) ≤ C := by
  have h1 : 0 ≤ (k : ℝ) * (log x/M) :=
    mul_nonneg (Nat.cast_nonneg _) (coord_nonneg hx hM)
  have h2 : 0 ≤ (l : ℝ) * (log y/M) :=
    mul_nonneg (Nat.cast_nonneg _) (coord_nonneg hy hM)
  exact (length_cost ν (coord_nonneg hx hM) (coord_nonneg hy hM) h1
    (by rw [← mul_div_assoc]; exact (div_le_iff₀ hM).mpr hX) h2
    (by rw [← mul_div_assoc]; exact (div_le_iff₀ hM).mpr hY)).2

lemma mass_range (A U : ℕ) (hx : 0 < x) (hy : 0 < y) (hM : 0 < M)
    (hC : 0 ≤ C) (hX : k * log x ≤ C * M) (hY : l * log y ≤ C * M) :
    0 ≤ mass A k l U x y M ∧ mass A k l U x y M ≤ cap A * (U:ℝ) * C :=
  ⟨Finset.sum_nonneg (fun ν _ => mul_nonneg (Nat.cast_nonneg _)
    (cost_nonneg ν (coord_nonneg hx hM) (coord_nonneg hy hM))),
    mass_upper U hC (fun ν => coord_cap ν hx hy hM hX hY)⟩

/-- The estimates hold simultaneously for every shift in the target rectangle. -/
theorem high_core
    (hx0 : 0 < x) (hy0 : 0 < y) (hM : 0 < M) (hC : 0 ≤ C)
    (hX : k * log x ≤ C * M) (hY : l * log y ≤ C * M)
    (hc : 0 < c) (hc1 : c ≤ 1) (hsep : Separation A c x y)
    (hH : 0 < H) (hU : 4*A*A ≤ H*U)
    (hx' : H*hx ≤ k) (hy' : H*hy ≤ l)
    (hs : 8 * cap A * (A:ℝ)*A*C ≤ g*H)
    (hbig : 4*(U:ℝ)*(max k l:ℕ) ≤ c * min (x:ℝ) (y:ℝ))
    (herr : (logError A c+log 2) * (cap A * (U:ℝ) * (max k l:ℕ)) ≤ g*M/2)
    (hD : D ≠ 0) (hΔ : b * log D = Δ * M)
    (u : Bool → ℤ) (hu : |u false| ≤ hx) (hv : |u true| ≤ hy) :
    let τ := mass A k l U x y M
    let T := target A k l U x y u
    let W := common A k l U x y hx hy
    D^b * W ∣ D^b * T ∧ D^b * T ≠ 0 ∧ D^b * W ≠ 0 ∧
      log T ≤ τ*M + g*M/2 ∧ (Δ + τ - g)*M ≤ log (D^b * W : ℤ) := by
  let I := Direction A k l
  let n := fun ν : I => U * ν.length
  let e := fun ν : I => ν.radius hx hy
  let a := fun ν : I => ν.cost (log x/M) (log y/M)
  have he (ν : I) := radius_small ν hH hU hx' hy'
  have hs' := loss_upper (a:=a) hC
    (fun ν => cost_nonneg ν (coord_nonneg hx0 hM) (coord_nonneg hy0 hM))
    (fun ν => coord_cap ν hx0 hy0 hM hX hY) hH hx' hy' hs
  have herr' := total_error A k l U (logError_nonneg A c) herr
  obtain ⟨hdiv,hne,hne',ht,hcore⟩ := moving_core (directionValue (point x y)) (directionValue u)
    n e a D b hD hΔ hM.le (fun ν => value_ne_zero ν hx0 hy0 hc hc1 hsep)
    (fun ν => value_large ν (he ν) hc hc1 hsep hbig) he
    (fun ν => value_displacement ν u hu hv) (logError_nonneg A c)
    (fun ν => log_error ν hx0 hy0 hM hc hc1 hsep) (τ:=mass A k l U x y M) rfl hs' herr'
  simp only [target,eval_formProduct_shift]
  exact ⟨hdiv,hne,hne',ht.trans (add_le_add le_rfl herr'),hcore⟩

end Consecutive.Elim.Direction

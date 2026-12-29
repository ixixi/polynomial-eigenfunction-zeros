module

public import PolynomialEigenfunctionZeros.DensityCuts
public import PolynomialEigenfunctionZeros.QuarticEquation
public import PolynomialEigenfunctionZeros.NoEscape

/-! Index conventions and two coefficient checks. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros
open Filter Topology

theorem interior_off (D : ℕ) (m e τ : ℝ) {k : ℕ} (hk : 1 ≤ k) (_hkD : k ≤ D) :
    off D m e τ k =
      coupling (fun j => up D j) (fun j => downY D m e τ j) (k - 1) / (D:ℝ)^3 := by
  simp [off, entry, coupling, Nat.sub_add_cancel hk, Nat.cast_sub hk]

theorem recovery_steps :
    (∀ n, 1 < (1 - step n)⁻¹ ∧ (1 - step n)⁻¹ ≤ 2) ∧
    Tendsto (fun n => (1 - step n)⁻¹) atTop (𝓝 1) := by
  constructor
  · intro n
    have h : 0 < 1 - step n := by linarith [step_le n]
    rw [← one_div, lt_div_iff₀ h, div_le_iff₀ h]
    constructor <;> linarith [step_pos n, step_le n]
  · have h := (tendsto_const_nhds (x := (1:ℝ)) |>.sub step_limit).inv₀
      (show (1:ℝ) - 0 ≠ 0 by norm_num)
    simpa using h

theorem linearCoefficient {r L : ℝ} (hr : 0 ≤ r) (hl : lower r < L) :
    0 < 108*L^2 ∧ 108*L^2 ≤ -edgeQuadraticB r L ∧
      -edgeQuadraticB r L = (edgeQuadraticC r L + 16*edgeQuadraticA r L -
        edgeQuadratic r L 4)/4 := by
  have hL := (lower_nonnegative r).trans_lt hl
  refine ⟨by positivity,?_,?_⟩
  · unfold edgeQuadraticB
    have h : 0 ≤ 18*L*r^3+90*L*r^2+216*L*r+r^6+6*r^5+39*r^4+152*r^3+288*r^2 := by
      positivity
    linarith
  · unfold edgeQuadratic
    ring

open PolynomialEigenfunctionZeros.Quartic in
theorem derivativeCoefficients (a κ w z : ℂ) {hs ks ws : ℕ → ℂ}
    (hh : Tendsto hs atTop (𝓝 0)) (hk : Tendsto ks atTop (𝓝 κ))
    (hw : Tendsto ws atTop (𝓝 w)) :
    Tendsto (fun n => dispersion (hs n) (ws n) z) atTop (𝓝 0) ∧
    Tendsto (fun n => diffusion (hs n) (ks n) (ws n) z) atTop (𝓝 (-12*z)) ∧
    Tendsto (fun n => drift (hs n) a (ks n) (ws n*z)) atTop (𝓝 (-12*a)) := by
  have h (y₁ y₂ y₃ : ℂ) := ((residual_continuous a z).tendsto _).comp
    (hh.prodMk_nhds (hk.prodMk_nhds (hw.prodMk_nhds
      ((tendsto_const_nhds (x := (0:ℂ))).prodMk_nhds
       ((tendsto_const_nhds (x := (0:ℂ))).prodMk_nhds
       ((tendsto_const_nhds (x := y₁)).prodMk_nhds
       ((tendsto_const_nhds (x := y₂)).prodMk_nhds (tendsto_const_nhds (x := y₃)))))))))
  simp only [Function.comp_def,limiting_residual] at h
  exact ⟨by simpa [Quartic.residual] using h 0 0 1,
    by simpa [Quartic.residual] using h 0 1 0,by simpa [Quartic.residual] using h 1 0 0⟩

end PolynomialEigenfunctionZeros

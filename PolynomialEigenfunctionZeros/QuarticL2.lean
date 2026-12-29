module

public import PolynomialEigenfunctionZeros.QuarticRadial
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! Square integrability of the oscillator solutions on the real axis. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros.Quartic
open Filter Topology Set MeasureTheory

variable {a κ L : ℝ} {f : ℝ → ℝ} {j : ℕ} {U : ℂ → ℂ}

theorem State.global_decay (h : State a κ L f) (ha : 0 < a) :
    ∃ C : ℝ, ∀ x ≥ 0, |f x| ≤ C * Real.exp (-x) := by
  obtain ⟨C,hC⟩ := h.exp_bound ha
  obtain ⟨R,hR⟩ := eventually_atTop.1 hC
  have hc : Continuous (fun x => |f x| * Real.exp x) := h.d.continuous.abs.mul Real.continuous_exp
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := (0:ℝ)) (b := R)).bddAbove_image hc.continuousOn
  refine ⟨max B C,fun x hx => ?_⟩
  rcases le_total x R with h₁|h₁
  · rw [Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _)]
    exact (hB ⟨x,⟨hx,h₁⟩,rfl⟩).trans (le_max_left _ _)
  · exact (hR x h₁).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)

theorem Level.sector_square_integrable (h : Level a κ j L U) (ha : 0 < a) (e : ℕ) :
    Integrable (fun q : ℝ => ‖sector e U q‖^2) := by
  obtain ⟨C,hC⟩ := h.state.global_decay ha
  have hi := (integrable_rpow_mul_exp_neg_mul_sq (b := 2) (by norm_num)
    (s := (↑(e*2:ℕ):ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) (e*2)])).mul_const (C^2)
  have hc : Continuous (fun q : ℝ => ‖sector e U q‖^2) := by
    have hu := h.ode.1.continuous
    unfold sector radial
    fun_prop
  apply hi.mono hc.aestronglyMeasurable
  filter_upwards with q
  simp only [sector,radial,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    ← Complex.ofReal_pow,h.real (q^2),Real.rpow_natCast,abs_of_pos (Real.exp_pos _),
    abs_abs,sq_abs C]
  have he := pow_le_pow_left₀ (abs_nonneg _) (hC (q^2) (sq_nonneg _)) 2
  rw [mul_pow,← Real.exp_nat_mul] at he
  rw [mul_pow,← pow_mul]
  convert mul_le_mul_of_nonneg_left he (pow_nonneg (abs_nonneg q) (e*2)) using 1
  push_cast
  ring_nf

end PolynomialEigenfunctionZeros.Quartic

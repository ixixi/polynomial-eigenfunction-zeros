module

public import PolynomialEigenfunctionZeros.ArrayTransfer
public import PolynomialEigenfunctionZeros.DensitySpectral

/-! Translating the arcsine form of the varying-recurrence theorem. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros
open Filter Topology Set MeasureTheory Real

def arcsineTest (b a : ℝ) (f : ℝ → ℝ) :=
  if a = 0 then f b else
  (∫ x, f x * (√((b+2*a-x)*(x-(b-2*a))))⁻¹)/π

theorem array_arcsine {r s : ℝ} (hr : 0 ≤ r) (hs : s ∈ Ioo (0:ℝ) 1) (f : ℝ → ℝ) :
    arcsineTest (arrayBlim r s) (arrayAlim r s) f = angular r f s := by
  have h : ∀ x ∉ symbol r s '' Ioo 0 π, f x * bandKernel r s x = 0 := by
    intro x hx
    rw [bandKernel_zero (le_of_not_gt fun hh => hx (band_symbol_image hr hs hh)),mul_zero]
  have hd : ∀ u ∈ Ioo 0 π,
      HasDerivWithinAt (symbol r s) (2*link r s*(-sin u)) (Ioo 0 π) u := fun u _ =>
    (((hasDerivAt_cos u).const_mul (2*link r s)).const_add (centre r s)).hasDerivWithinAt
  have hin : StrictAntiOn (symbol r s) (Ioo 0 π) := by
    intro u hu v hv hlt
    have := link_pos hr hs.1 hs.2
    exact add_lt_add_right (mul_lt_mul_of_pos_left
      (strictAntiOn_cos (Ioo_subset_Icc_self hu) (Ioo_subset_Icc_self hv) hlt)
      (by positivity)) _
  have hk (x : ℝ) :
      (√((centre r s+2*link r s-x)*(x-(centre r s-2*link r s))))⁻¹ = bandKernel r s x := by
    rw [bandKernel,dual_link hr hs.2.le]
    congr 2
    ring
  simp only [arcsineTest,arrayBlim,arrayAlim,min_eq_left hs.2.le,
    ite_eq_right (link_pos hr hs.1 hs.2).ne',hk,angular,angleMean]
  congr 1
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hin.injOn,
    intervalIntegral.integral_of_le pi_pos.le,integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro u hu
  dsimp only
  rw [smul_eq_mul,mul_left_comm,band_jacobian hr hs hu,mul_one]

theorem array_arcsine_mean {ρ : ℝ} (hr : 0 ≤ ρ) (f : ℝ → ℝ) :
    (∫ s in (0:ℝ)..1, arcsineTest (arrayBlim ρ s) (arrayAlim ρ s) f) = arrayMixture ρ f := by
  rw [array_mixture,mixture,intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo fun _ hs => array_arcsine hr hs f

def bandCutoff (ρ : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  f x * max 0 (min 1 (min (x-lower ρ+2) (upper ρ+2-x)))

theorem bandCutoff_continuous (ρ : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (bandCutoff ρ f) := by unfold bandCutoff; fun_prop

theorem bandCutoff_support (ρ : ℝ) (f : ℝ → ℝ) :
    ∀ x ∉ Icc (lower ρ-2) (upper ρ+2), bandCutoff ρ f x = 0 := by
  intro x hx
  unfold bandCutoff
  rw [max_eq_left,mul_zero]
  simp only [mem_Icc,not_and_or,not_le] at hx
  rcases hx with h|h
  · exact min_le_of_right_le (min_le_of_left_le (by linarith))
  · exact min_le_of_right_le (min_le_of_right_le (by linarith))

theorem bandCutoff_eq (ρ : ℝ) (f : ℝ → ℝ) {x : ℝ}
    (hx : x ∈ Icc (lower ρ-1) (upper ρ+1)) : bandCutoff ρ f x = f x := by
  rw [bandCutoff,min_eq_left (show (1:ℝ) ≤ min (x-lower ρ+2) (upper ρ+2-x) by
    obtain ⟨h,h'⟩ := hx; exact le_min (by linarith) (by linarith)),
    max_eq_right zero_le_one,mul_one]

theorem cutoff_integral {ρ : ℝ} (hr : 0 ≤ ρ) (f : ℝ → ℝ) :
    arrayMixture ρ (bandCutoff ρ f) = arrayMixture ρ f := by
  rw [array_mixture,array_mixture]
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le zero_le_one] at hs
  apply congrArg angleMean
  funext u
  obtain ⟨hl,hu⟩ := symbol_range hr hs u
  exact bandCutoff_eq _ _ ⟨by linarith, by linarith⟩

end PolynomialEigenfunctionZeros

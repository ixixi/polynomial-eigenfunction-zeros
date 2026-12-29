module

public import PolynomialEigenfunctionZeros.DensityBoundary
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-! Stieltjes inversion on intervals with atomless endpoints. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros
open Filter Topology Set MeasureTheory
open scoped Real

def zeroXLaw (μ : RealLaw) : RealLaw :=
  μ.map (fun y : ℝ => y+4)

theorem zeroXLaw_cauchy (μ : RealLaw) (z : ℂ) :
    cauchy (zeroXLaw μ) z = cauchy μ (z-4) := by
  rw [cauchy,zeroXLaw,ProbabilityMeasure.toMeasure_map,
    integral_map (by fun_prop) (by fun_prop),cauchy]
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  push_cast
  congr 1
  ring

theorem zeroXLaw_atomless {μ : RealLaw} {r L : ℝ} (hr : 0 ≤ r) (h : realSolves r L μ)
    (x : ℝ) : (zeroXLaw μ : Measure ℝ) {x} = 0 := by
  rw [zeroXLaw,ProbabilityMeasure.toMeasure_map,
    Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
  exact measure_mono_null (t := {x-4}) (fun y hy =>
    show y = x-4 from eq_sub_of_add_eq hy) (atomless hr h _)

def inversionKernel (η x u : ℝ) := η/((x-u)^2+η^2)/π

theorem inversionKernel_pos {η : ℝ} (hη : 0 < η) (x u : ℝ) :
    0 < inversionKernel η x u := by unfold inversionKernel; positivity

theorem inversionKernel_bound {η : ℝ} (hη : 0 < η) (x u : ℝ) :
    ‖inversionKernel η x u‖ ≤ (1/η)/π := by
  rw [Real.norm_eq_abs,abs_of_pos (inversionKernel_pos hη _ _),inversionKernel]
  apply div_le_div_of_nonneg_right _ Real.pi_pos.le
  rw [div_le_div_iff₀ (by positivity) hη]
  nlinarith [sq_nonneg (x-u)]

theorem inversionKernel_integral {η a b : ℝ} (hη : 0 < η) (hab : a ≤ b) (u : ℝ) :
    ∫ x in Ioc a b, inversionKernel η x u =
      (Real.arctan ((b-u)/η)-Real.arctan ((a-u)/η))/π := by
  unfold inversionKernel
  rw [integral_div,← intervalIntegral.integral_of_le hab]
  congr 1
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x => Real.arctan ((x-u)/η))
  · intro x _
    convert (((hasDerivAt_id' x).sub_const u).div_const η).arctan using 1
    field_simp
    ring
  · exact Continuous.intervalIntegrable (Continuous.div continuous_const
      (by fun_prop) (fun x => by positivity)) _ _

def inversionAverage (ν : RealLaw) (n : ℕ) (x : ℝ) :=
  -(cauchy ν (x+increment n)).im/π

theorem inversionAverage_eq (ν : RealLaw) (n : ℕ) (x : ℝ) :
    inversionAverage ν n x =
      ∫ u, inversionKernel (step n) x u ∂(ν : Measure ℝ) := by
  have hi : Integrable (fun u : ℝ => ((x:ℂ)+increment n-u)⁻¹) (ν : Measure ℝ) := by
    refine Integrable.of_bound (by fun_prop) (1/step n) (Eventually.of_forall fun u => ?_)
    rw [norm_inv,← one_div]
    apply one_div_le_one_div_of_le (step_pos _)
    simpa [increment] using Complex.im_le_norm ((x:ℂ)+increment n-u)
  have him := Complex.imCLM.integral_comp_comm hi
  change (∫ u : ℝ, ((x+increment n-(u:ℂ))⁻¹).im ∂(ν : Measure ℝ)) =
    (cauchy ν (x+increment n)).im at him
  rw [inversionAverage,← him,← integral_neg,← integral_div]
  apply integral_congr_ae
  refine Eventually.of_forall fun u => ?_
  simp [Complex.inv_im, Complex.normSq_apply, increment, inversionKernel, sq,neg_div]

theorem inversionAverage_nonneg (ν : RealLaw) (n : ℕ) (x : ℝ) :
    0 ≤ inversionAverage ν n x := by
  rw [inversionAverage_eq]
  exact integral_nonneg (fun u => (inversionKernel_pos (step_pos n) x u).le)

theorem inversionAverage_integral (ν : RealLaw) {a b : ℝ} (hab : a ≤ b) (n : ℕ) :
    ∫ x in Ioc a b, inversionAverage ν n x =
      ∫ u, (Real.arctan ((b-u)/step n)-Real.arctan ((a-u)/step n))/π ∂(ν : Measure ℝ) := by
  have hi : Integrable (Function.uncurry (inversionKernel (step n)))
      ((volume.restrict (Ioc a b)).prod (ν : Measure ℝ)) := by
    refine Integrable.of_bound ?_ ((1/step n)/π)
      (Eventually.of_forall fun p => inversionKernel_bound (step_pos n) p.1 p.2)
    unfold Function.uncurry inversionKernel
    have hη := step_pos n
    apply Continuous.aestronglyMeasurable
    exact (Continuous.div continuous_const (by fun_prop) (fun x => by positivity)).div_const _
  simp_rw [inversionAverage_eq]
  rw [integral_integral_swap hi]
  simp_rw [inversionKernel_integral (step_pos n) hab]

theorem inversion_angle_limit {a b u : ℝ} (hab : a < b) (ha : u ≠ a) (hb : u ≠ b) :
    Tendsto (fun n => (Real.arctan ((b-u)/step n)-Real.arctan ((a-u)/step n))/π) atTop
      (𝓝 ((Ioc a b).indicator (1 : ℝ → ℝ) u)) := by
  have ht : Tendsto (fun n => (step n)⁻¹) atTop atTop := by
    simp only [step,inv_inv]
    exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hp (c : ℝ) (hc : u < c) :
      Tendsto (fun n => Real.arctan ((c-u)/step n)) atTop (𝓝 (π/2)) := by
    simp only [div_eq_mul_inv]
    exact (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp
      (ht.const_mul_atTop (sub_pos.mpr hc))
  have hn (c : ℝ) (hc : c < u) :
      Tendsto (fun n => Real.arctan ((c-u)/step n)) atTop (𝓝 (-(π/2))) := by
    simp only [div_eq_mul_inv]
    exact (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atBot).comp
      (ht.const_mul_atTop_of_neg (sub_neg.mpr hc))
  rcases ha.lt_or_gt with h|h
  · rw [indicator_of_notMem (show u ∉ Ioc a b from fun hh => h.not_gt hh.1)]
    simpa using ((hp b (h.trans hab)).sub (hp a h)).div_const π
  rcases hb.lt_or_gt with k|k
  · rw [indicator_of_mem (show u ∈ Ioc a b from ⟨h,k.le⟩), Pi.one_apply]
    convert ((hp b k).sub (hn a h)).div_const π using 2
    field_simp
    ring
  · simpa [k.not_ge] using ((hn b k).sub (hn a h)).div_const π

theorem inversion_mass (ν : RealLaw) {a b : ℝ} (hab : a < b)
    (ha : (ν : Measure ℝ) {a} = 0) (hb : (ν : Measure ℝ) {b} = 0) :
    Tendsto (fun n => ∫ x in Ioc a b, inversionAverage ν n x) atTop
      (𝓝 ((ν : Measure ℝ).real (Ioc a b))) := by
  simp_rw [inversionAverage_integral ν hab.le]
  rw [← integral_indicator_one measurableSet_Ioc]
  apply tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
    (fun _ => by fun_prop) (integrable_const _)
  · intro n
    refine Eventually.of_forall fun u => ?_
    rw [Real.norm_eq_abs, abs_div, abs_of_pos Real.pi_pos, div_le_one Real.pi_pos, abs_le]
    constructor <;> linarith [Real.arctan_lt_pi_div_two ((a-u)/step n),
      Real.arctan_lt_pi_div_two ((b-u)/step n), Real.neg_pi_div_two_lt_arctan ((a-u)/step n),
      Real.neg_pi_div_two_lt_arctan ((b-u)/step n)]
  · have h₁ : ∀ᵐ u ∂(ν : Measure ℝ), u ≠ a := by simpa [ae_iff] using ha
    have h₂ : ∀ᵐ u ∂(ν : Measure ℝ), u ≠ b := by simpa [ae_iff] using hb
    filter_upwards [h₁,h₂] with u hu hv
    exact inversion_angle_limit hab hu hv

end PolynomialEigenfunctionZeros

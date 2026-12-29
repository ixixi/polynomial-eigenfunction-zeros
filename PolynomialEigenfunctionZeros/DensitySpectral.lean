module

public import PolynomialEigenfunctionZeros.DensityCritical
public import PolynomialEigenfunctionZeros.DensityCurve
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-! The spectral distribution has an inverse-square-root density
obtained by integrating along the real bands of the dual curve. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros
open Filter Topology Set MeasureTheory Real

def bandKernel (r s x : ℝ) := (√(-bandDiscriminant r x s))⁻¹

def spectralDensity (r x : ℝ) := (∫ s in Ioo 0 1, bandKernel r s x)/π

variable {r s x : ℝ}

theorem bandKernel_zero (hx : 0 ≤ bandDiscriminant r x s) :
    bandKernel r s x = 0 := by
  rw [bandKernel,sqrt_eq_zero_of_nonpos (neg_nonpos.mpr hx),inv_zero]

theorem band_symbol_image (hr : 0 ≤ r) (hs : s ∈ Ioo (0:ℝ) 1)
    (hx : bandDiscriminant r x s < 0) : x ∈ symbol r s '' Ioo 0 π := by
  rw [dual_link hr hs.2.le] at hx
  have hp := link_pos hr hs.1 hs.2
  have h : 0 < 2*link r s := by positivity
  let k := (x-centre r s)/(2*link r s)
  have hk : k < 1 := by
    unfold k
    rw [div_lt_iff₀ h]
    by_contra! hh
    nlinarith [sq_le_sq₀ h.le (by linarith : 0 ≤ x-centre r s) |>.mpr (by linarith)]
  have hk' : -1 < k := by
    unfold k
    rw [lt_div_iff₀ h]
    by_contra! hh
    nlinarith [sq_le_sq₀ h.le (by linarith : 0 ≤ centre r s-x) |>.mpr (by linarith)]
  refine ⟨arccos k,⟨arccos_pos.mpr hk,arccos_lt_pi.mpr hk'⟩,?_⟩
  rw [symbol,cos_arccos hk'.le hk.le]
  unfold k
  rw [mul_div_cancel₀ _ h.ne']
  ring

theorem band_jacobian (hr : 0 ≤ r) (hs : s ∈ Ioo (0:ℝ) 1)
    {u : ℝ} (hu : u ∈ Ioo 0 π) :
    |2*link r s*(-sin u)| * bandKernel r s (symbol r s u) = 1 := by
  have hp := link_pos hr hs.1 hs.2
  have hv := sin_pos_of_pos_of_lt_pi hu.1 hu.2
  have hj : -bandDiscriminant r (symbol r s u) s = (2*link r s*(-sin u))^2 := by
    rw [dual_link hr hs.2.le,symbol]
    linear_combination -4*link r s^2 * sin_sq_add_cos_sq u
  rw [bandKernel,hj,sqrt_sq_eq_abs,mul_inv_cancel₀ (abs_ne_zero.mpr (mul_ne_zero (by positivity) (neg_ne_zero.mpr hv.ne')))]

theorem bandKernel_change (hr : 0 ≤ r) (hs : s ∈ Ioo (0:ℝ) 1)
    (A : Set ℝ) (hA : MeasurableSet A) :
    (∫ x in A, bandKernel r s x) =
      (volume.restrict (Ioo 0 π)).real (symbol r s ⁻¹' A) := by
  have h : ∀ x ∉ symbol r s '' Ioo 0 π, A.indicator (bandKernel r s) x = 0 := by
    intro x hx
    by_cases he : x ∈ A
    · rw [indicator_of_mem he]
      exact bandKernel_zero (le_of_not_gt fun hh => hx (band_symbol_image hr hs hh))
    exact indicator_of_notMem he _
  have hd : ∀ u ∈ Ioo 0 π,
      HasDerivWithinAt (symbol r s) (2*link r s*(-sin u)) (Ioo 0 π) u := fun u _ =>
    (((hasDerivAt_cos u).const_mul (2*link r s)).const_add (centre r s)).hasDerivWithinAt
  have hin : StrictAntiOn (symbol r s) (Ioo 0 π) := by
    intro u hu v hv hlt
    have := link_pos hr hs.1 hs.2
    exact add_lt_add_right (mul_lt_mul_of_pos_left
      (strictAntiOn_cos (Ioo_subset_Icc_self hu) (Ioo_subset_Icc_self hv) hlt)
      (by positivity)) _
  have hm : Measurable (symbol r s) := by unfold symbol; fun_prop
  rw [← integral_indicator hA,← setIntegral_eq_integral_of_forall_compl_eq_zero h,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hin.injOn,
    ← integral_indicator_one (hA.preimage hm)]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro u hu
  dsimp only
  rw [smul_eq_mul]
  by_cases he : symbol r s u ∈ A
  · rw [indicator_of_mem he, indicator_of_mem (show u ∈ symbol r s ⁻¹' A from he)]
    exact band_jacobian hr hs hu
  rw [indicator_of_notMem he,indicator_of_notMem (show u ∉ symbol r s ⁻¹' A from he),mul_zero]

theorem bandKernel_total (hr : 0 ≤ r) (hs : s ∈ Ioo (0:ℝ) 1) :
    (∫ x, bandKernel r s x) = π := by
  simpa [measureReal_def,volume_Ioo,ENNReal.toReal_ofReal pi_pos.le] using
    bandKernel_change hr hs univ MeasurableSet.univ

theorem bandKernel_width (hr : 0 ≤ r) (hs : s ∈ Ioo (0:ℝ) 1) (L : ℝ) :
    (∫ x in Iic L, bandKernel r s x) = bandAngle r L s := by
  rw [bandKernel_change hr hs _ measurableSet_Iic,measureReal_def]
  change (volume.restrict (Ioo 0 π) (Prod.mk s ⁻¹' below r L)).toReal = _
  rw [band_width hr hs,ENNReal.toReal_ofReal (show 0 ≤ bandAngle r L s from arccos_nonneg _)]

theorem bandKernel_integrable (hr : 0 ≤ r) :
    Integrable (Function.uncurry (bandKernel r)) ((volume.restrict (Ioo 0 1)).prod volume) := by
  have hm : Measurable (Function.uncurry (bandKernel r)) := by
    unfold Function.uncurry bandKernel bandDiscriminant centre radicand
    fun_prop
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    by_contra hh
    exact pi_pos.ne' ((bandKernel_total hr hs).symm.trans (integral_undef hh))
  refine (integrable_const π).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  change π = ∫ x, ‖bandKernel r s x‖
  have hh (x : ℝ) : 0 ≤ bandKernel r s x := inv_nonneg.mpr (sqrt_nonneg _)
  simp_rw [Real.norm_eq_abs, fun x => abs_of_nonneg (hh x)]
  exact (bandKernel_total hr hs).symm

theorem lawCDF_density_integral (hr : 0 ≤ r) (L : ℝ) :
    lawCDF r L = ∫ x in Iic L, spectralDensity r x := by
  have hi : Integrable (Function.uncurry (bandKernel r))
      ((volume.restrict (Ioo 0 1)).prod (volume.restrict (Iic L))) := by
    rw [Measure.prod_restrict]
    apply (bandKernel_integrable hr).mono_measure
    nth_rw 4 [← Measure.restrict_univ (μ := (volume : Measure ℝ))]
    rw [Measure.prod_restrict]
    exact Measure.restrict_mono (prod_mono_right (subset_univ _)) le_rfl
  unfold spectralDensity
  rw [lawCDF_angle hr,integral_div,← integral_integral_swap hi]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioo fun s hs => (bandKernel_width hr hs L).symm

theorem spectralDensity_eq (r L : ℝ) :
    spectralDensity r L =
      (∫ s in {s ∈ Ioo (0:ℝ) 1 | bandDiscriminant r L s < 0},
        (√(-bandDiscriminant r L s))⁻¹)/π := by
  have hm : Measurable (fun s => bandDiscriminant r L s) := by
    unfold bandDiscriminant centre radicand
    fun_prop
  unfold spectralDensity
  congr 1
  apply angle_cut_integral (measurableSet_Ioo.inter (measurableSet_lt hm measurable_const))
    measurableSet_Ioo inter_subset_left
  intro s hs hn
  exact bandKernel_zero (le_of_not_gt (fun hh => hn ⟨hs,hh⟩))

theorem lawCDF_density (hr : 0 ≤ r) :
    ∀ᵐ L, HasDerivAt (lawCDF r) (spectralDensity r L) L := by
  have hi : Integrable (spectralDensity r) :=
    (bandKernel_integrable hr).integral_prod_right.div_const π
  filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hi.locallyIntegrable] with L hL
  have he : lawCDF r = fun t => (∫ x in (0:ℝ)..t, spectralDensity r x)+lawCDF r 0 := by
    ext t
    rw [lawCDF_density_integral hr,lawCDF_density_integral hr,
      ← intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn,sub_add_cancel]
  rw [he]
  exact (hL 0).add_const _

theorem cubic_below_lower {r : ℝ} (h : 6 < r) : cubic r < lower r := by
  rw [lower,ite_eq_right h.not_ge,cubic]
  linarith only [show 0 < (r-6)^2*(r+3) from
    mul_pos (sq_pos_of_pos (by linarith)) (by linarith)]

theorem lawCDF_band_integral_ae (hr : 0 ≤ r) :
    ∀ᵐ L, IntegrableOn (fun s => (√(-bandDiscriminant r L s))⁻¹)
        {s ∈ Ioo (0:ℝ) 1 | bandDiscriminant r L s < 0} ∧
      HasDerivAt (lawCDF r)
        ((∫ s in {s ∈ Ioo (0:ℝ) 1 | bandDiscriminant r L s < 0},
          (√(-bandDiscriminant r L s))⁻¹)/π) L := by
  filter_upwards [(bandKernel_integrable hr).prod_left_ae,lawCDF_density hr] with L hi hd
  rw [← spectralDensity_eq]
  exact ⟨IntegrableOn.mono_set hi inter_subset_left,hd⟩

end PolynomialEigenfunctionZeros

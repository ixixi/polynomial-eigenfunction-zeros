module

public import PolynomialEigenfunctionZeros.DensityClassification
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! The integrated angular width and its square-root behavior. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros
open Filter Topology Set MeasureTheory Real
open scoped ENNReal

def bandAngle (r L s : ℝ) := arccos ((centre r s-L)/(2*link r s))

theorem bandAngle_measurable (r L : ℝ) : Measurable (bandAngle r L) := by
  unfold bandAngle link centre radicand
  apply continuous_arccos.measurable.comp
  exact Measurable.div (by fun_prop) (by fun_prop)

theorem angle_le_cos {u : ℝ} (hu : u ∈ Ioo 0 π) (k : ℝ) :
    cos u ≤ -k ↔ π-arccos k ≤ u := by
  rcases le_total 1 k with hk|hk
  · rw [arccos_of_one_le hk,sub_zero]
    have h := strictAntiOn_cos (Ioo_subset_Icc_self hu) (right_mem_Icc.mpr pi_pos.le) hu.2
    rw [cos_pi] at h
    exact iff_of_false (by linarith) hu.2.not_ge
  rcases le_total k (-1) with hk'|hk'
  · rw [arccos_of_le_neg_one hk',sub_self]
    exact iff_of_true ((cos_le_one _).trans (by linarith)) hu.1.le
  have hn : π-arccos k ∈ Icc 0 π := ⟨sub_nonneg.mpr (arccos_le_pi _),
    sub_le_self _ (arccos_nonneg _)⟩
  simpa only [cos_pi_sub,cos_arccos hk' hk] using
    strictAntiOn_cos.le_iff_ge (Ioo_subset_Icc_self hu) hn

theorem band_width {r s : ℝ} (hr : 0 ≤ r) (hs : s ∈ Ioo (0:ℝ) 1) (L : ℝ) :
    volume.restrict (Ioo 0 π) (Prod.mk s ⁻¹' below r L) = ENNReal.ofReal (bandAngle r L s) := by
  rw [Measure.restrict_apply ((measurable_below r L).preimage (by fun_prop))]
  have hm (u : ℝ) (hu : u ∈ Ioo 0 π) :
      (s,u) ∈ below r L ↔ π-bandAngle r L s ≤ u := by
    change centre r s + 2*link r s*cos u ≤ L ↔ _
    have := link_pos hr hs.1 hs.2
    rw [bandAngle,← angle_le_cos hu,← neg_div,le_div_iff₀ (by positivity)]
    constructor <;> intro <;> linarith
  have hl : 0 ≤ π-bandAngle r L s := sub_nonneg.mpr (arccos_le_pi _)
  apply le_antisymm
  · have hsub : Prod.mk s ⁻¹' below r L ∩ Ioo 0 π ⊆ Icc (π-bandAngle r L s) π :=
      fun u h => ⟨(hm u h.2).mp h.1,h.2.2.le⟩
    exact (measure_mono hsub).trans (by rw [volume_Icc,sub_sub_cancel])
  · have hsub : Ioo (π-bandAngle r L s) π ⊆ Prod.mk s ⁻¹' below r L ∩ Ioo 0 π := by
      intro u hu
      have hu' : u ∈ Ioo 0 π := ⟨hl.trans_lt hu.1,hu.2⟩
      exact ⟨(hm u hu').mpr hu.1.le,hu'⟩
    exact le_trans (by rw [volume_Ioo,sub_sub_cancel]) (measure_mono hsub)

theorem lawCDF_angle {r : ℝ} (hr : 0 ≤ r) (L : ℝ) :
    lawCDF r L = (∫ s in Ioo (0:ℝ) 1, bandAngle r L s) / π := by
  have hi : IntegrableOn (bandAngle r L) (Ioo 0 1) := by
    refine Integrable.of_bound (bandAngle_measurable r L).aestronglyMeasurable π
      (Eventually.of_forall fun s => ?_)
    rw [Real.norm_eq_abs,bandAngle,abs_of_nonneg (arccos_nonneg _)]
    exact arccos_le_pi _
  have hne : ∀ s, 0 ≤ bandAngle r L s := fun _ => arccos_nonneg _
  rw [lawCDF,measureReal_def, area,rectangle,Measure.volume_eq_prod,← Measure.prod_restrict,
    Measure.prod_apply (measurable_below r L)]
  congr 1
  have he := ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hne)
  rw [lintegral_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono fun s hs =>
    band_width hr hs L), ← he, ENNReal.toReal_ofReal (integral_nonneg hne)]

theorem arccos_half {k : ℝ} (hk : -1 ≤ k) :
    2 * sin (arccos k/2) = √(2*(1-k)) := by
  rcases le_total 1 k with h|h
  · rw [arccos_of_one_le h,sqrt_eq_zero_of_nonpos (by linarith)]
    simp
  have hh : 0 ≤ arccos k/2 := div_nonneg (arccos_nonneg _) (by norm_num)
  have hp : arccos k/2 ≤ π := by linarith [arccos_le_pi k,pi_pos]
  have hv := cos_two_mul' (arccos k/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),cos_arccos hk h] at hv
  apply (sq_eq_sq₀ (mul_nonneg (by norm_num) (sin_nonneg_of_nonneg_of_le_pi hh hp))
    (sqrt_nonneg _)).mp
  rw [sq_sqrt (by linarith)]
  linarith [sin_sq_add_cos_sq (arccos k/2)]

theorem arccos_bound (k : ℝ) : arccos k ≤ π/2 * √(2*(1-k)) := by
  rcases le_total (-1) k with h|h
  · rw [← arccos_half h]
    have hh := mul_le_sin (div_nonneg (arccos_nonneg k) (by norm_num : (0:ℝ) ≤ 2)) (by linarith [arccos_le_pi k])
    field_simp at hh
    linarith
  apply le_trans (arccos_le_pi _)
  have hs : 2 ≤ √(2*(1-k)) := by
    rw [le_sqrt (by norm_num) (by linarith)]
    linarith
  nlinarith [pi_pos]

theorem arccos_sinc {k : ℝ} (hk : -1 ≤ k) :
    arccos k = √(2*(1-k)) / sinc (arccos k/2) := by
  rw [← arccos_half hk]
  by_cases h : arccos k = 0
  · simp [h]
  have hh : arccos k/2 ≠ 0 := by positivity
  have hp : 0 < sinc (arccos k/2) := sinc_pos (by
    rw [abs_of_nonneg (div_nonneg (arccos_nonneg _) (by norm_num))]
    linarith [arccos_le_pi k,pi_pos])
  rw [eq_div_iff hp.ne',sinc_of_ne_zero hh]
  field_simp

theorem arccos_scaling {ι : Type} {l : Filter ι} {ε q : ι → ℝ} {z : ℝ}
    (he : Tendsto ε l (𝓝 0)) (hp : ∀ᶠ i in l, 0 < ε i) (hq : Tendsto q l (𝓝 z)) :
    Tendsto (fun i => arccos (1-ε i*q i)/√(ε i)) l (𝓝 (√(2*z))) := by
  have hk : Tendsto (fun i => 1-ε i*q i) l (𝓝 1) := by simpa using (he.mul hq).const_sub 1
  have hs := ((continuous_sinc.tendsto _).comp (hk.arccos.div_const 2))
  have ht := (hq.const_mul 2).sqrt.div hs (by simp)
  simp only [arccos_one,zero_div,sinc_zero,div_one] at ht
  apply ht.congr'
  filter_upwards [hp,hk.eventually (lt_mem_nhds (by norm_num : (-1:ℝ)<1))] with i hi hi'
  rw [arccos_sinc hi'.le, sub_sub_cancel,
    show 2*(ε i*q i) = ε i*(2*q i) by ring, sqrt_mul hi.le]
  dsimp only [Function.comp_def,Pi.div_apply]
  rw [div_right_comm, mul_div_cancel_left₀ _ (by positivity)]

end PolynomialEigenfunctionZeros

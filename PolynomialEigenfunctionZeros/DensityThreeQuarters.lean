module

public import PolynomialEigenfunctionZeros.DensityCritical

/-! The pure critical law, its beta integral, and the inverse quantile. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros
open Filter Topology Set MeasureTheory Real

theorem criticalLaw_positive : 0 < criticalLaw 0 1 := by
  rw [criticalLaw_cut (K := 1) le_rfl (by norm_num) le_rfl]
  apply div_pos _ pi_pos
  have hi : IntegrableOn (criticalProfile 0 1) (Ioo 0 1) := by
    apply ((intervalIntegral.integrableOn_Ioo_rpow_iff (s := -(1/2:ℝ)) zero_lt_one).mpr
      (by norm_num)).mono'
    · unfold criticalProfile
      exact (continuous_sqrt.measurable.comp
        (Measurable.div (by fun_prop) (by fun_prop))).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hx' := hx.1
    rw [Real.norm_eq_abs,criticalProfile,abs_of_nonneg (sqrt_nonneg _),
      rpow_neg hx'.le,← sqrt_eq_rpow,← sqrt_inv]
    apply sqrt_le_sqrt
    rw [div_le_iff₀ (by positivity)]
    field_simp
    nlinarith [sq_nonneg x]
  apply (setIntegral_pos_iff_support_of_nonneg_ae (f := criticalProfile 0 1)
    (Eventually.of_forall fun x => sqrt_nonneg _) hi).mpr
  have hs : Ioo (0:ℝ) (1/16) ⊆ Function.support (criticalProfile 0 1) ∩ Ioo 0 1 := by
    rintro x ⟨hx,hx'⟩
    refine ⟨(sqrt_pos_of_pos (div_pos ?_ (by positivity : 0 < 12*x))).ne',hx,by linarith⟩
    nlinarith
  apply lt_of_lt_of_le _ (measure_mono hs)
  rw [volume_Ioo,ENNReal.ofReal_pos]
  norm_num

def criticalBetaKernel (u : ℝ) := u^(-(3/4:ℝ))*√(1-u)

theorem criticalLaw_beta :
    criticalLaw 0 1 = √(√3/16) / (2*π*√12) * ∫ u in Ioo 0 1, criticalBetaKernel u := by
  let c : ℝ := √3/16
  have hc : 0 < c := by unfold c; positivity
  have hc' : c^2 = 3/256 := by unfold c; rw [div_pow,sq_sqrt (by norm_num)]; norm_num
  have hb : ∫ u in Ioi 0, criticalBetaKernel u = ∫ u in Ioo 0 1, criticalBetaKernel u := by
    apply angle_cut_integral measurableSet_Ioo measurableSet_Ioi Ioo_subset_Ioi_self
    intro u hu h
    have h₁ : 1 ≤ u := le_of_not_gt fun hh => h ⟨hu,hh⟩
    simp [criticalBetaKernel,sqrt_eq_zero_of_nonpos (by linarith : 1-u ≤ 0)]
  have hs := integral_comp_mul_left_Ioi (criticalProfile 0 1) 0 hc
  rw [mul_zero,smul_eq_mul,← div_eq_inv_mul] at hs
  have he : (∫ x in Ioi 0, criticalProfile 0 1 (c*x)) =
      1/(2*√12*√c)*(∫ u in Ioi 0, criticalBetaKernel u) := by
    rw [← integral_comp_rpow_Ioi_of_pos (g := criticalBetaKernel) (by norm_num : (0:ℝ)<2), ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    have hp : 0 < x := hx
    dsimp only [criticalProfile,criticalBetaKernel,smul_eq_mul]
    rw [show (2:ℝ)-1 = 1 by norm_num, rpow_one,← rpow_mul hp.le,
      show (2:ℝ)*-(3/4) = -(1/2) - 1 by ring, rpow_sub hp, rpow_one,
      rpow_neg hp.le,← sqrt_eq_rpow, rpow_two,
      show 1-32/3*0*(c*x)-256/3*(c*x)^2 = 1-x^2 by rw [mul_pow,hc']; ring,
      sqrt_div' _ (by positivity : 0 ≤ 12*(c*x)),sqrt_mul (by norm_num : (0:ℝ)≤12),
      sqrt_mul hc.le]
    field_simp
  rw [criticalLaw,← hb,← (eq_div_iff hc.ne').mp hs]
  rw [he]
  change _ = √c / _ * _
  have h := sq_sqrt hc.le
  field_simp
  rw [h,mul_comm]

theorem three_quarter_law :
    Tendsto (fun δ : ℝ => lawCDF 6 (4+δ) / δ^(3/4:ℝ)) (𝓝[>] 0) (𝓝 (criticalLaw 0 1)) := by
  have hs : Tendsto Real.sqrt (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨by simpa using ((continuous_sqrt.tendsto 0).mono_left (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)),
      (eventually_mem_set.mpr self_mem_nhdsWithin).mono fun _ h => sqrt_pos_of_pos h⟩
  have hl := (criticalLaw_limit (q := fun _ => 0) tendsto_const_nhds 1).comp hs
  apply hl.congr'
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have hp : 0 < δ := hδ
  simp only [Function.comp_def,mul_zero,add_zero,mul_one,sq_sqrt hp.le]
  rw [sqrt_eq_rpow,sqrt_eq_rpow,← rpow_mul hp.le,← rpow_add hp]
  norm_num

theorem critical_quantile_tendsto :
    Tendsto (fun t => quantile 6 t - 4) (𝓝[>] 0) (𝓝[>] 0) := by
  have hr : (0:ℝ) ≤ 6 := by norm_num
  have hv := lower_flat (r := 6) le_rfl
  have hi : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < quantile 6 t - 4 := by
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t ht
    rw [sub_pos,← hv]
    exact (quantile_interior hr ht).1
  rw [tendsto_nhdsWithin_iff]
  refine ⟨tendsto_order.mpr ⟨fun a ha => hi.mono fun _ h => ha.trans h,?_⟩,hi⟩
  intro b hb
  let c := min (4+b) (upper 6)
  have hc : 4 < c := lt_min (by linarith) (by norm_num [upper])
  have hc' : c ∈ Icc (lower 6) (upper 6) := ⟨by rw [hv]; exact hc.le,min_le_right _ _⟩
  have hF : 0 < lawCDF 6 c := by
    rw [← critical_rank_zero (r := 6) le_rfl]
    exact lawCDF_strict hr ⟨hv.le,by norm_num [upper]⟩ hc' hc
  filter_upwards [Ioo_mem_nhdsGT hF,Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t ht ht'
  have hq := quantile_spec hr (Ioo_subset_Icc_self ht')
  have hlt : quantile 6 t < c := by
    apply lt_of_not_ge
    intro hn
    have hh := (lawCDF_strict hr).monotoneOn hc' hq.1 hn
    exact ht.2.not_ge (hh.trans_eq hq.2)
  linarith [show c ≤ 4+b from min_le_left _ _]

theorem four_thirds_quantile :
    Tendsto (fun t : ℝ => (quantile 6 t - 4) / (t/criticalLaw 0 1)^(4/3:ℝ))
      (𝓝[>] 0) (𝓝 1) := by
  have hp := criticalLaw_positive
  have ht := (three_quarter_law.comp critical_quantile_tendsto).div_const (criticalLaw 0 1)
  rw [div_self hp.ne'] at ht
  have hh := (ht.rpow_const (p := 4/3) (Or.inl one_ne_zero)).inv₀ (by simp)
  rw [one_rpow,inv_one] at hh
  apply hh.congr'
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num),
    critical_quantile_tendsto.eventually self_mem_nhdsWithin] with t ht hx
  have hn : 0 < quantile 6 t - 4 := hx
  have he := (quantile_spec (by norm_num : (0:ℝ)≤6) (Ioo_subset_Icc_self ht)).2
  dsimp only [Function.comp_def]
  rw [add_sub_cancel,he,div_right_comm,div_rpow (div_nonneg ht.1.le hp.le)
    (rpow_nonneg hn.le _),← rpow_mul hn.le,show (3/4:ℝ)*(4/3) = 1 by norm_num,
    rpow_one,inv_div]

end PolynomialEigenfunctionZeros

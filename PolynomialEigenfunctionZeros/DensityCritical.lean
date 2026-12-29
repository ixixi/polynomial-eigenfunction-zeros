module

public import PolynomialEigenfunctionZeros.DensityScaling

/-! Two-parameter scaling of the limiting spectral distribution at six. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros
open Filter Topology Set MeasureTheory Real

variable {ε x k z K : ℝ}

theorem bandAngle_bound (he : 0 < ε) (hK : 1 ≤ K) (hk : -K ≤ k) (hz : z ≤ K)
    (hr : 6+ε*k ∈ Icc (5:ℝ) 7) (hε : ε*K < 1/2) (hx : x ∈ Ioo 0 K) :
    ‖bandAngle (6+ε*k) (4+ε^2*z) (ε*x) / √ε‖ ≤
      (π/2*√(K+60*K^2))*x^(-(1/2:ℝ)) := by
  obtain ⟨hx,hx'⟩ := hx
  have hK' : 0 < K := by linarith
  have hs := (mul_lt_mul_of_pos_left hx' he).trans hε
  have hb := edgeRatio_bounds hr (show ε*x ∈ Icc (0:ℝ) 1 from
    ⟨(mul_pos he hx).le,by linarith⟩)
  have ha := edgeAmp_lower hr hs.le
  have h₁ : 2*edgeWidth ε k z x ≤ (K+60*K^2)/x := by
    have hg := mul_le_mul_of_nonneg_left
      (show -(k+8*x) ≤ K by linarith) hx.le
    have hn : x * -(k+8*x) * edgeRatio (6+ε*k) (ε*x) ≤ K*K*60 := by
      have hp : 0 < edgeRatio (6+ε*k) (ε*x) := lt_of_lt_of_le one_pos hb.1
      apply le_trans (mul_le_mul_of_nonneg_right hg hp.le)
      gcongr
      exact hb.2
    have hp : 0 < edgeAmp (6+ε*k) (ε*x) := by linarith
    rw [edgeWidth, ← mul_div_assoc,div_le_div_iff₀ (by positivity) hx]
    have hh : z-x*(k+8*x)*edgeRatio (6+ε*k) (ε*x) ≤ K+60*K^2 := by linarith
    have hu := le_mul_of_one_le_right (show 0 ≤ K+60*K^2 by positivity) ha
    linarith only [mul_le_mul_of_nonneg_right (hh.trans hu) hx.le]
  rw [bandAngle_scale he hx (by linarith) hr,Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (arccos_nonneg _) (sqrt_nonneg _))]
  apply le_trans (div_le_div_of_nonneg_right (arccos_bound _) (sqrt_nonneg _))
  rw [sub_sub_cancel,show 2*(ε*edgeWidth ε k z x) = ε*(2*edgeWidth ε k z x) by ring,
    sqrt_mul he.le,mul_left_comm, mul_div_cancel_left₀ _ (by positivity : √ε ≠ 0),
    rpow_neg hx.le,← sqrt_eq_rpow,← div_eq_mul_inv,mul_div_assoc,
    ← sqrt_div (by positivity : 0 ≤ K+60*K^2)]
  exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt h₁) (by positivity)

theorem angle_cut_integral {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hab : A ⊆ B) {g : ℝ → ℝ} (hg : ∀ x ∈ B, x ∉ A → g x = 0) :
    ∫ x in B, g x = ∫ x in A, g x := by
  rw [← integral_indicator hA, ← integral_indicator hB]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  by_cases h : x ∈ A
  · rw [indicator_of_mem h,indicator_of_mem (hab h)]
  rw [indicator_of_notMem h]
  by_cases hh : x ∈ B
  · rw [indicator_of_mem hh,hg x hh h]
  exact indicator_of_notMem hh _

theorem lawCDF_rescaled (he : 0 < ε) (hK : 1 ≤ K) (hk : -K ≤ k) (hz : z ≤ K)
    (hr : 6+ε*k ∈ Icc (5:ℝ) 7) (hε : ε*K < 1/2) :
    lawCDF (6+ε*k) (4+ε^2*z) / (ε*√ε) =
      (∫ x in Ioo 0 K, bandAngle (6+ε*k) (4+ε^2*z) (ε*x)/√ε) / π := by
  let g := bandAngle (6+ε*k) (4+ε^2*z)
  have hK' : 0 < K := by linarith
  have hs : 0 < ε*K := mul_pos he hK'
  have ha : (∫ x in Ioo 0 1, g x) = ∫ x in Ioo 0 (ε*K), g x := by
    apply angle_cut_integral measurableSet_Ioo measurableSet_Ioo
      (Ioo_subset_Ioo_right (by linarith))
    intro y hy h
    have h' : K ≤ y/ε := (le_div_iff₀ he).mpr (by
      rw [mul_comm]
      exact le_of_not_gt (fun hh => h ⟨hy.1,hh⟩))
    have hm : ε*(y/ε) = y := mul_div_cancel₀ _ he.ne'
    simpa [g,hm] using bandAngle_cutoff he hK hk hz hr h'
      (by rw [hm]; exact hy.2)
  have hi := intervalIntegral.integral_comp_mul_left (a := 0) (b := K) g he.ne'
  rw [intervalIntegral.integral_of_le hK'.le,integral_Ioc_eq_integral_Ioo,mul_zero,
    intervalIntegral.integral_of_le hs.le,integral_Ioc_eq_integral_Ioo,smul_eq_mul] at hi
  rw [lawCDF_angle (show 0 ≤ 6+ε*k by linarith [hr.1]),integral_div]
  change (∫ x in Ioo 0 1, g x) / π / (ε*√ε) = (∫ x in Ioo 0 K, g (ε*x)) / √ε / π
  rw [ha,hi]
  ring

def criticalLaw (k z : ℝ) := (∫ x in Ioi 0, criticalProfile k z x)/π

theorem criticalLaw_cut (hK : 1 ≤ K) (hk : -K ≤ k) (hz : z ≤ K) :
    criticalLaw k z = (∫ x in Ioo 0 K, criticalProfile k z x)/π := by
  unfold criticalLaw
  congr 1
  apply angle_cut_integral measurableSet_Ioo measurableSet_Ioi Ioo_subset_Ioi_self
  intro x hx hh
  have hp : 0 < x := hx
  have hu : K ≤ x := le_of_not_gt fun h => hh ⟨hx,h⟩
  apply sqrt_eq_zero_of_nonpos
  apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
  nlinarith

theorem criticalLaw_limit {κ : ℝ} {q : ℝ → ℝ} (hq : Tendsto q (𝓝[>] 0) (𝓝 κ)) (z : ℝ) :
    Tendsto (fun ε => lawCDF (6+ε*q ε) (4+ε^2*z) / (ε*√ε)) (𝓝[>] 0)
      (𝓝 (criticalLaw κ z)) := by
  let K := max 1 (max z (1-κ))
  have hK : 1 ≤ K := le_max_left _ _
  have hK' : 0 < K := zero_lt_one.trans_le hK
  have hz : z ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hk : -K < κ := by
    have h : 1-κ ≤ K := (le_max_right _ _).trans (le_max_right _ _)
    linarith
  have hi : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have ht : Tendsto (fun ε => 6+ε*q ε) (𝓝[>] 0) (𝓝 6) := by
    simpa using (hi.mul hq).const_add 6
  have hev : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε ∧ -K ≤ q ε ∧
      6+ε*q ε ∈ Icc (5:ℝ) 7 ∧ ε*K < 1/2 := by
    filter_upwards [self_mem_nhdsWithin,hq.eventually (lt_mem_nhds hk),ht.eventually
      (eventually_mem_set.mpr (Icc_mem_nhds (by norm_num : (5:ℝ)<6) (by norm_num : (6:ℝ)<7))),
      (hi.mul_const K).eventually (gt_mem_nhds (by norm_num : (0:ℝ)*K<1/2))] with ε he hq' hr hs
    exact ⟨he,hq'.le,hr,hs⟩
  rw [criticalLaw_cut hK hk.le hz]
  let F := fun (ε x : ℝ) => bandAngle (6+ε*q ε) (4+ε^2*z) (ε*x)/√ε
  have hl : Tendsto (fun ε => ∫ x in Ioo 0 K, F ε x) (𝓝[>] 0)
      (𝓝 (∫ x in Ioo 0 K, criticalProfile κ z x)) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (fun x => (π/2*√(K+60*K^2))*x^(-(1/2:ℝ)))
    · exact Eventually.of_forall fun ε =>
        (((bandAngle_measurable _ _).comp
          (show Measurable (fun x : ℝ => ε*x) by fun_prop)).div_const _).aestronglyMeasurable
    · filter_upwards [hev] with ε he
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      exact bandAngle_bound he.1 hK he.2.1 hz he.2.2.1 he.2.2.2 hx
    · exact ((intervalIntegral.integrableOn_Ioo_rpow_iff (s := -(1/2:ℝ)) hK').mpr
        (by norm_num)).const_mul _
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      exact bandAngle_limit hq hx.1 z
  apply (hl.div_const π).congr'
  filter_upwards [hev] with ε he
  exact (lawCDF_rescaled he.1 hK he.2.1 hz he.2.2.1 he.2.2.2).symm

end PolynomialEigenfunctionZeros

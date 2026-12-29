module

public import PolynomialEigenfunctionZeros.DensityRankKernel
public import PolynomialEigenfunctionZeros.DensityThreeQuarters

/-! Explicit rank at which the zero support becomes connected. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros
open Filter Topology Set MeasureTheory Real

theorem rankAngle_integral {d : ℝ} (hd : 0 < d) (hd' : d < 8) :
    (∫ s in Ioo 0 1, rankAngle (rankCoordinate d s)) =
      rankAngle d - d * rankOffset d := by
  have hm : 0 ≤ 1-d/8 := by linarith
  have hcut : (∫ s in Ioo 0 1, rankAngle (rankCoordinate d s)) =
      ∫ s in Ioo 0 (1-d/8), rankAngle (rankCoordinate d s) := by
    apply angle_cut_integral measurableSet_Ioo measurableSet_Ioo
      (Ioo_subset_Ioo_right (by linarith))
    intro s hs hh
    have hu : 1-d/8 ≤ s := le_of_not_gt fun h => hh ⟨hs.1,h⟩
    apply rankKernel_cut
    rw [rankCoordinate, le_div_iff₀ (sub_pos.mpr hs.2)]
    linarith
  have hc : ContinuousOn (rankCoordinate d) (Icc 0 (1-d/8)) := fun s hs =>
    (rankCoordinate_deriv (by linarith [hs.2]) d).continuousAt.continuousWithinAt
  have hp : ∀ s ∈ Icc 0 (1-d/8), 0 < rankCoordinate d s :=
    fun s hs => div_pos hd (by linarith [hs.2])
  have ha : ContinuousOn (fun s => rankAngle (rankCoordinate d s)) (Icc 0 (1-d/8)) := by
    unfold rankAngle rankKernel
    fun_prop (disch := intros; have := hp _ (by assumption); positivity)
  have hb : ContinuousOn (fun s => rankOffset (rankCoordinate d s)) (Icc 0 (1-d/8)) := by
    unfold rankOffset rankRadical
    fun_prop (disch := intros; have := hp _ (by assumption); positivity)
  have hcont : ContinuousOn (rankPrimitive d) (Icc 0 (1-d/8)) :=
    ((continuousOn_id.sub continuousOn_const).mul ha).add (continuousOn_const.mul hb)
  have ht : rankCoordinate d (1-d/8) = 8 := by rw [rankCoordinate,sub_sub_cancel]; field_simp
  have hb8 : rankOffset 8 = 0 := by simp [rankOffset,rankRadical]
  rw [hcut,← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hm,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hm hcont
      (fun _ hs => rankPrimitive_deriv hd hs.2) (ha.intervalIntegrable_of_Icc hm),
    rankPrimitive,ht,rankKernel_cut (le_refl _),hb8]
  simp [rankPrimitive,rankCoordinate]
  ring

theorem critical_rank_explicit {r : ℝ} (hr : 0 ≤ r) (hr' : r < 6) :
    lawCDF r 4 = (rankAngle (r+2) - (r+2)*rankOffset (r+2))/π := by
  rw [lawCDF_angle hr,← rankAngle_integral (d := r+2) (by linarith) (by linarith)]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioo (fun _ hs => rankAngle_eq hr hs)

theorem critical_rank_half : lawCDF 0 4 = 1/2 := by
  have h : rankKernel 2 = -(√3/2) := by
    norm_num [rankKernel]
    field_simp
    nlinarith [sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  have h' : rankRadical 2/3 = (√3)⁻¹ := by
    rw [rankRadical,show ((8:ℝ)-2)/2 = 3 by norm_num]
    field_simp
    nlinarith [sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  have hp := pi_pos
  rw [critical_rank_explicit le_rfl (by norm_num),zero_add,rankAngle,h,arccos_neg,
    ← cos_pi_div_six,arccos_cos (by positivity) (by linarith),rankOffset,h',
    arctan_inv_sqrt_three]
  field_simp
  ring

theorem criticalLaw_left : criticalLaw (-1) 0 = √2/(18*π) := by
  have hcut : (∫ x in Ioi 0, criticalProfile (-1) 0 x) =
      ∫ x in Ioo 0 (1/8), criticalProfile (-1) 0 x := by
    apply angle_cut_integral measurableSet_Ioo measurableSet_Ioi Ioo_subset_Ioi_self
    intro x hx hh
    have hp : 0 < x := hx
    have hu : 1/8 ≤ x := le_of_not_gt fun h => hh ⟨hx,h⟩
    apply sqrt_eq_zero_of_nonpos
    apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
    nlinarith
  have he (x : ℝ) (hx : x ∈ Ioo (0:ℝ) (1/8)) :
      criticalProfile (-1) 0 x = (2*√2/3)*√(1-8*x) := by
    have : 0 < x := hx.1
    rw [criticalProfile,show (0-32/3*(-1)*x-256/3*x^2)/(12*x) =
      (2*√2/3)^2*(1-8*x) by
        rw [div_pow,mul_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
        field_simp
        ring, sqrt_mul (sq_nonneg _),sqrt_sq (by positivity)]
  rw [criticalLaw,hcut,setIntegral_congr_fun measurableSet_Ioo he,
    integral_const_mul,← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1/8),
    intervalIntegral.integral_comp_sub_mul (fun x => √x) (by norm_num : (8:ℝ) ≠ 0) 1]
  simp_rw [sqrt_eq_rpow]
  rw [integral_rpow (Or.inl (by norm_num : (-1:ℝ) < 1/2))]
  norm_num [zero_rpow]
  ring

theorem critical_rank_asymptotic :
    Tendsto (fun ε => lawCDF (6-ε) 4 / (ε*√ε)) (𝓝[>] 0) (𝓝 (√2/(18*π))) := by
  simpa [criticalLaw_left,sub_eq_add_neg] using
    criticalLaw_limit (q := fun _ => -1) tendsto_const_nhds 0

end PolynomialEigenfunctionZeros

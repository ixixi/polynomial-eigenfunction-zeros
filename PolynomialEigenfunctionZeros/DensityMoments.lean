module

public import PolynomialEigenfunctionZeros.DensityTail

/-! The critical exponent of moments and the asymptotic tail probability. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros
open Filter Topology Set MeasureTheory
open scoped Real ENNReal

variable {μ : RealLaw} {r t p : ℝ}

theorem zeroTailConstant_pos (h : RankedLaw r t μ) (ht : t < 1) :
    0 < zeroTailConstant r (quantile r t) := by
  have := sub_pos.mpr (quantile_below_upper h.nonnegative h.rank ht)
  unfold zeroTailConstant
  positivity

theorem zero_integrableOn_iff (h : RankedLaw r t μ) {S : Set ℝ} (hS : MeasurableSet S)
    (g : ℝ → ℝ) :
    IntegrableOn g S (zeroXLaw μ : Measure ℝ) ↔
      IntegrableOn (fun x => g x * zeroDensity μ x) S := by
  rw [IntegrableOn,zeroXLaw_density h.nonnegative h.equation,restrict_withDensity hS,
    integrable_withDensity_iff (zeroDensity_measurable h.equation).ennreal_ofReal
      (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (zeroDensity_nonnegative h.equation _),IntegrableOn]

theorem zeroDensity_integrable (h : RankedLaw r t μ) : Integrable (zeroDensity μ) := by
  simpa using (zero_integrableOn_iff h MeasurableSet.univ (fun _ => 1)).mp
    (integrable_const _).integrableOn

theorem zero_moment_lower (h : RankedLaw r t μ) (hp : 0 ≤ p) (R : ℝ) :
    IntegrableOn (fun x : ℝ => x^p) (Iic R) (zeroXLaw μ : Measure ℝ) := by
  refine Integrable.of_bound (Real.continuous_rpow_const hp).aestronglyMeasurable (R^p) ?_
  filter_upwards [ae_restrict_of_ae (zeroDensity_positive_ae h.nonnegative h.equation),
    ae_restrict_mem measurableSet_Iic] with x hx hy
  have hx' := (zeroDensity_positive_left h.nonnegative h.equation hx).le
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hx' _)]
  exact Real.rpow_le_rpow hx' hy hp

theorem zero_moment_iff (h : RankedLaw r t μ) (hp : 0 ≤ p) :
    Integrable (fun x : ℝ => x^p) (zeroXLaw μ : Measure ℝ) ↔ t = 1 ∨ p < 1/3 := by
  rcases h.rank.2.eq_or_lt with he|ht
  · subst t
    obtain ⟨a,_,_,_,hs⟩ := support_upper h
    have hmem : Iic (4:ℝ) ∈ ae (zeroXLaw μ : Measure ℝ) := by
      apply Filter.mem_of_superset Measure.support_mem_ae
      rw [hs]
      exact Icc_subset_Iic_self
    have hi := zero_moment_lower h hp 4
    rw [IntegrableOn,Measure.restrict_eq_self_of_ae_mem (s := Iic 4) hmem] at hi
    exact iff_of_true hi (Or.inl rfl)
  rw [or_iff_right ht.ne]
  let K := zeroTailConstant r (quantile r t)
  have hk : 0 < K := zeroTailConstant_pos h ht
  have hlim := tail_density_limit h ht
  obtain ⟨R,hR⟩ := eventually_atTop.1
    ((eventually_gt_atTop (0:ℝ)).and ((hlim.eventually (lt_mem_nhds (half_lt_self hk))).and
      (hlim.eventually (gt_mem_nhds (show K < 2*K by linarith)))))
  have hR' := (hR R le_rfl).1
  have he (x : ℝ) (hx : 0 < x) :
      x^(p-4/3) * (x^(4/3:ℝ)*zeroDensity μ x) = x^p*zeroDensity μ x := by
    rw [Real.rpow_sub hx]
    have : 0 < x^(4/3:ℝ) := by positivity
    field_simp
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := R),integrableOn_union,
    and_iff_right (zero_moment_lower h hp R),zero_integrableOn_iff h measurableSet_Ioi]
  constructor
  · intro hi
    have hi' : IntegrableOn (fun x : ℝ => x^(p-4/3)) (Ioi R) := by
      apply (hi.const_mul (K/2)⁻¹).mono' (by fun_prop)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      obtain ⟨hx',hl,_⟩ := hR x (le_of_lt hx)
      rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hx'.le _),← he x hx',
        ← div_eq_inv_mul,le_div_iff₀ (half_pos hk)]
      exact mul_le_mul_of_nonneg_left hl.le (Real.rpow_nonneg hx'.le _)
    have := (integrableOn_Ioi_rpow_iff hR').mp hi'
    linarith
  · intro hh
    have hi := (integrableOn_Ioi_rpow_iff (s := p-4/3) hR').mpr (by linarith)
    apply (hi.const_mul (2*K)).mono'
      (((Real.continuous_rpow_const hp).measurable.mul
        (zeroDensity_measurable h.equation)).aestronglyMeasurable)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    obtain ⟨hx',_,hh'⟩ := hR x (le_of_lt hx)
    rw [Pi.mul_apply,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hx'.le _)
      (zeroDensity_nonnegative h.equation _)),← he x hx',mul_comm (2*K)]
    exact mul_le_mul_of_nonneg_left hh'.le (Real.rpow_nonneg hx'.le _)

theorem zero_tail_integral (h : RankedLaw r t μ) (R : ℝ) :
    (zeroXLaw μ : Measure ℝ).real (Ici R) = ∫ x in Ioi R, zeroDensity μ x := by
  have he : (zeroXLaw μ : Measure ℝ) (Ici R) = (zeroXLaw μ : Measure ℝ) (Ioi R) := by
    rw [← Ioi_union_left,measure_union (by simp) (measurableSet_singleton _),
      zeroXLaw_atomless h.nonnegative h.equation,add_zero]
  rw [measureReal_def,he,zeroXLaw_density h.nonnegative h.equation,
    withDensity_apply _ measurableSet_Ioi,
    ← ofReal_integral_eq_lintegral_ofReal (zeroDensity_integrable h).integrableOn
      (Eventually.of_forall (zeroDensity_nonnegative h.equation)),
    ENNReal.toReal_ofReal (integral_nonneg (zeroDensity_nonnegative h.equation))]

theorem tail_probability_limit (h : RankedLaw r t μ) (ht : t < 1) :
    Tendsto (fun R : ℝ => R^(1/3:ℝ) * (zeroXLaw μ : Measure ℝ).real (Ici R)) atTop
      (𝓝 (3*zeroTailConstant r (quantile r t))) := by
  let K := zeroTailConstant r (quantile r t)
  have hl := tail_density_limit h ht
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨A,hA⟩ := eventually_atTop.1
    (Metric.tendsto_nhds.mp hl (ε/4) (by positivity))
  filter_upwards [eventually_ge_atTop A,eventually_gt_atTop (0:ℝ)] with R hR hR'
  have hi := integrableOn_Ioi_rpow_of_lt (a := -(4/3:ℝ)) (by norm_num) hR'
  have hcmp (x : ℝ) (hx : R < x) :
      (K-ε/4)*x^(-(4/3:ℝ)) ≤ zeroDensity μ x ∧
      zeroDensity μ x ≤ (K+ε/4)*x^(-(4/3:ℝ)) := by
    have hh := hA x (hR.trans hx.le)
    rw [Real.dist_eq,abs_lt] at hh
    have hp : 0 < x := hR'.trans hx
    rw [Real.rpow_neg hp.le, ← div_eq_mul_inv, ← div_eq_mul_inv,
      div_le_iff₀ (by positivity),le_div_iff₀ (by positivity)]
    unfold K
    constructor <;> linarith
  have hd := (zeroDensity_integrable h).integrableOn (s := Ioi R)
  have hlo := integral_mono_ae (hi.const_mul (K-ε/4)) hd
    ((ae_restrict_mem measurableSet_Ioi).mono fun x hx => (hcmp x hx).1)
  have hhi := integral_mono_ae hd (hi.const_mul (K+ε/4))
    ((ae_restrict_mem measurableSet_Ioi).mono fun x hx => (hcmp x hx).2)
  have hp : 0 < R^(1/3:ℝ) := by positivity
  have he (u : ℝ) : R^(1/3:ℝ)*(∫ x in Ioi R, u*x^(-(4/3:ℝ))) = 3*u := by
    rw [integral_const_mul,integral_Ioi_rpow_of_lt (by norm_num) hR',
      show -(4/3:ℝ)+1 = -(1/3:ℝ) by ring, Real.rpow_neg hR'.le]
    field_simp
  have hlo' := mul_le_mul_of_nonneg_left hlo hp.le
  have hhi' := mul_le_mul_of_nonneg_left hhi hp.le
  rw [he] at hlo' hhi'
  rw [zero_tail_integral h R,Real.dist_eq,abs_lt]
  unfold K at *
  constructor <;> linarith

end PolynomialEigenfunctionZeros

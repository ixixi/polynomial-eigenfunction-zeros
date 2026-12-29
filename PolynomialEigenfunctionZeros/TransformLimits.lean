module

public import PolynomialEigenfunctionZeros.PowerIdentification

/-! Right limits of the negative-axis branch and moment transforms. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros
open Filter Topology Set MeasureTheory

theorem branch_right_limit (ν : CompactLaw) :
    Tendsto (branch ν) (𝓝[>] (0:ℝ)) (𝓝 ((ν : Measure Segment).real ({0} : Set Segment)ᶜ)) := by
  rw [← integral_indicator_one (measurableSet_singleton (0:Segment)).compl]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ))
  · filter_upwards [self_mem_nhdsWithin] with b hb
    exact (fraction_continuous hb).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with b hb
    refine Eventually.of_forall fun z => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (fraction_mem hb z).1]
    exact (fraction_mem hb z).2
  · exact integrable_const _
  · refine Eventually.of_forall fun z => ?_
    by_cases hz : z = 0
    · subst z
      simp [fraction]
    · have hb : Tendsto (fun v : ℝ => v) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      have ht := tendsto_const_nhds (x := z.val) |>.div
        ((hb.mul_const
          (1-z.val)).const_add z.val)
        (show z.val+0*(1-z.val) ≠ 0 by simpa using (positive_coordinate hz).ne')
      simpa [fraction,hz,(positive_coordinate hz).ne',Pi.div_def] using ht

def momentKernel (k : ℕ) (v : ℝ) (z : Segment) := z.val^k / (1-v*z.val)
def momentTransform (ν : CompactLaw) (k : ℕ) (v : ℝ) :=
  ∫ z, momentKernel k v z ∂(ν : Measure Segment)

theorem momentKernel_denom {v : ℝ} (hv : v ∈ Icc (0:ℝ) (1/2)) (z : Segment) :
    1/2 ≤ 1-v*z.val := by
  linarith [mul_le_of_le_one_right hv.1 z.property.2,hv.2]

theorem momentKernel_continuous (k : ℕ) {v : ℝ} (hv : v ∈ Icc (0:ℝ) (1/2)) :
    Continuous (momentKernel k v) := by
  unfold momentKernel
  exact Continuous.div (by fun_prop) (by fun_prop) (fun z =>
    ne_of_gt (lt_of_lt_of_le (by norm_num) (momentKernel_denom hv z)))

theorem momentKernel_bound (k : ℕ) {v : ℝ} (hv : v ∈ Icc (0:ℝ) (1/2)) (z : Segment) :
    ‖momentKernel k v z‖ ≤ 2 := by
  have hd := momentKernel_denom hv z
  have hp : 0 < 1-v*z.val := by linarith
  have h₀ := z.property.1
  rw [momentKernel,Real.norm_eq_abs,abs_of_nonneg (by positivity),div_le_iff₀ hp]
  linarith [pow_le_one₀ h₀ z.property.2 (n := k)]

theorem momentTransform_zero (ν : CompactLaw) (k : ℕ) :
    momentTransform ν k 0 = moment ν k := by simp [momentTransform,momentKernel,moment]

theorem momentTransform_step (ν : CompactLaw) (k n : ℕ) :
    momentTransform ν k (step n) = generating ν k n := rfl

theorem momentTransform_limit (ν : CompactLaw) (k : ℕ) :
    Tendsto (momentTransform ν k) (𝓝[>] (0:ℝ)) (𝓝 (momentTransform ν k 0)) := by
  rw [momentTransform_zero]
  have he : ∀ᶠ v in 𝓝[>] (0:ℝ), v ∈ Icc (0:ℝ) (1/2) := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with v hv hv'
    exact ⟨(show 0 < v from hv).le,(show v < 1/2 from hv').le⟩
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => (2:ℝ))
  · exact he.mono fun _ hv => (momentKernel_continuous k hv).aestronglyMeasurable
  · exact he.mono fun _ hv => Eventually.of_forall (momentKernel_bound k hv)
  · exact integrable_const _
  · refine Eventually.of_forall fun z => ?_
    have ht : Tendsto (fun v : ℝ => v) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have h := (tendsto_const_nhds (x := z.val^k)).div
      (tendsto_const_nhds.sub (ht.mul_const z.val))
      (show 1-0*z.val ≠ 0 by simp)
    simpa [momentKernel,Pi.div_def] using h

theorem momentTransform_quotient (ν : CompactLaw) (k : ℕ) {v : ℝ} (hv : v ∈ Ioc (0:ℝ) (1/2)) :
    momentTransform ν (k+1) v = (momentTransform ν k v - momentTransform ν k 0) / v := by
  have hp := hv.1
  have hv' := Ioc_subset_Icc_self hv
  rw [eq_div_iff hp.ne',mul_comm,eq_sub_iff_add_eq,momentTransform_zero]
  have h₁ : Integrable (fun z : Segment => z.val^k) (ν : Measure Segment) :=
    segment_integrable ν (by fun_prop)
  have h₂ := segment_integrable ν (momentKernel_continuous (k+1) hv')
  unfold momentTransform moment
  rw [← integral_const_mul,← integral_add (h₂.const_mul v) h₁]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  have hd : 0 < 1-v*z.val := by linarith [momentKernel_denom hv' z]
  unfold momentKernel
  field_simp
  ring

theorem momentTransform_first (ν : CompactLaw) {v : ℝ} (hv : v ∈ Icc (0:ℝ) (1/2)) :
    branch ν ((1-v)⁻¹) = (1-v)*momentTransform ν 1 v := by
  unfold branch momentTransform
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  have h : 0 < 1-v := by linarith [hv.2]
  have he : z.val+(1-v)⁻¹*(1-z.val) = (1-v*z.val)/(1-v) := by
    field_simp
    ring
  dsimp only [fraction,momentKernel]
  rw [he,pow_one,div_div_eq_mul_div]
  ring

theorem branch_recovery_limit :
    Tendsto (fun v : ℝ => (1-v)⁻¹) (𝓝[>] (0:ℝ)) (𝓝[>] 1) := by
  apply tendsto_nhdsWithin_iff.mpr
  have ht : Tendsto (fun v : ℝ => v) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  refine ⟨by simpa using (ht.const_sub (1:ℝ)).inv₀ (by norm_num), ?_⟩
  filter_upwards [self_mem_nhdsWithin,ht.eventually (gt_mem_nhds zero_lt_one)] with v hv hv'
  exact one_lt_inv₀ (sub_pos.mpr hv') |>.mpr (sub_lt_self _ hv)

end PolynomialEigenfunctionZeros

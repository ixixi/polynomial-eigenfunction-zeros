module

public import PolynomialEigenfunctionZeros.Support

/-! Continuity, strict increase and inversion of the spectral distribution function. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros
open Filter Topology Set Real MeasureTheory
open scoped ENNReal

def below (ρ x : ℝ) := chart ρ ⁻¹' Iic x
def lawCDF (ρ x : ℝ) := area.real (below ρ x) / π

theorem measurable_below (ρ x : ℝ) : MeasurableSet (below ρ x) :=
  measurableSet_Iic.preimage (chart_continuous ρ).measurable

theorem chart_ae_mem : ∀ᵐ z ∂area, z ∈ rectangle := ae_restrict_mem rectangle_open.measurableSet

variable {ρ : ℝ}

theorem chart_ae_ne (hr : 0 ≤ ρ) (x : ℝ) : ∀ᵐ z ∂area, chart ρ z ≠ x := by
  rw [ae_iff]
  simpa only [not_ne_iff] using level_null hr x

theorem lawCDF_lower (hr : 0 ≤ ρ) : lawCDF ρ (lower ρ) = 0 := by
  have h : below ρ (lower ρ) =ᵐ[area] (∅ : Set (ℝ × ℝ)) := by
    filter_upwards [chart_ae_mem,chart_ae_ne hr (lower ρ)] with z hz hn
    exact propext ⟨fun h => (hn (le_antisymm h (chart_mem hr hz).1)).elim,False.elim⟩
  rw [lawCDF,measureReal_congr h,measureReal_empty,zero_div]

theorem lawCDF_upper (hr : 0 ≤ ρ) : lawCDF ρ (upper ρ) = 1 := by
  have h : below ρ (upper ρ) =ᵐ[area] (univ : Set (ℝ × ℝ)) := by
    filter_upwards [chart_ae_mem] with z hz
    exact propext ⟨fun _ => mem_univ _, fun _ => (chart_mem hr hz).2⟩
  rw [lawCDF,measureReal_congr h,measureReal_def,area_univ,
    ENNReal.toReal_ofReal pi_pos.le,div_self pi_ne_zero]

theorem lawCDF_strict (hr : 0 ≤ ρ) : StrictMonoOn (lawCDF ρ) (Icc (lower ρ) (upper ρ)) := by
  have : IsFiniteMeasure area := area_finite
  intro x hx y hy hxy
  let U := chart ρ ⁻¹' Ioo x y
  have hu : MeasurableSet U := measurableSet_Ioo.preimage (chart_continuous ρ).measurable
  have hp : 0 < area.real U :=
    ENNReal.toReal_pos (strip_positive hr hx.1 hxy hy.2).ne' (measure_ne_top _ _)
  have hd : Disjoint (below ρ x) U := disjoint_left.mpr fun _ h h' => h'.1.not_ge h
  have hl : below ρ x ∪ U ⊆ below ρ y := by
    intro z hz
    rcases hz with h|h
    · exact (show chart ρ z ≤ x from h).trans hxy.le
    · exact h.2.le
  apply div_lt_div_of_pos_right _ pi_pos
  have h := measureReal_mono (μ := area) hl
  rw [measureReal_union hd hu] at h
  exact lt_of_lt_of_le (lt_add_of_pos_right _ hp) h

def oneBelow (ρ x : ℝ) (z : ℝ × ℝ) : ℝ := (below ρ x).indicator 1 z

theorem oneBelow_measurable (ρ x : ℝ) : Measurable (oneBelow ρ x) :=
  measurable_const.indicator (measurable_below ρ x)

theorem oneBelow_norm (ρ x : ℝ) (z : ℝ × ℝ) : ‖oneBelow ρ x z‖ ≤ 1 := by
  by_cases h : z ∈ below ρ x <;> simp [oneBelow,h]

theorem oneBelow_integrable (ρ x : ℝ) : Integrable (oneBelow ρ x) area := by
  have : IsFiniteMeasure area := area_finite
  exact (integrable_const (1:ℝ)).mono' (oneBelow_measurable ρ x).aestronglyMeasurable
    (Eventually.of_forall (oneBelow_norm ρ x))

theorem lawCDF_integral (ρ x : ℝ) : lawCDF ρ x = (∫ z, oneBelow ρ x z ∂area)/π := by
  rw [lawCDF,← integral_indicator_one (measurable_below ρ x)]
  rfl

theorem lawCDF_continuous (hr : 0 ≤ ρ) : Continuous (lawCDF ρ) := by
  have : IsFiniteMeasure area := area_finite
  rw [continuous_iff_continuousAt]
  intro x
  apply tendsto_iff_seq_tendsto.mpr
  intro u hu
  have h : ∀ᵐ z ∂area, Tendsto (fun n => oneBelow ρ (u n) z) atTop (𝓝 (oneBelow ρ x z)) := by
    filter_upwards [chart_ae_ne hr x] with z hz
    apply tendsto_const_nhds.congr'
    rcases lt_or_gt_of_ne hz with h|h
    · filter_upwards [hu.eventually_const_lt h] with n hn
      simp [oneBelow,below,h.le,hn.le]
    · filter_upwards [hu.eventually_lt_const h] with n hn
      simp [oneBelow,below,h.not_ge,hn.not_ge]
  simp only [Function.comp_def,lawCDF_integral]
  exact (tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
    (fun n => (oneBelow_measurable ρ (u n)).aestronglyMeasurable) (integrable_const _)
    (fun n => Eventually.of_forall (oneBelow_norm ρ (u n))) h).div_const π

theorem lower_lt_upper (hr : 0 ≤ ρ) : lower ρ < upper ρ := by
  have h := band_bounds hr (s := 0) le_rfl zero_le_one
  have h' : lower ρ ≤ 4 := by simpa [centre,link,radicand] using h.1
  unfold upper
  nlinarith

theorem quantile_unique (hr : 0 ≤ ρ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ∃! x, x ∈ Icc (lower ρ) (upper ρ) ∧ lawCDF ρ x = t := by
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc (lower_lt_upper hr).le
    (lawCDF_continuous hr).continuousOn (show t ∈ Icc (lawCDF ρ (lower ρ)) (lawCDF ρ (upper ρ))
      by rw [lawCDF_lower hr,lawCDF_upper hr]; exact ht)
  exact ⟨x,⟨hx,he⟩,fun y hy => (lawCDF_strict hr).injOn hy.1 hx (hy.2.trans he.symm)⟩

end PolynomialEigenfunctionZeros

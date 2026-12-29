module

public import PolynomialEigenfunctionZeros.Distribution

/-! Continuous upper and lower tests for spectral ranks. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros
open Filter Topology Set Real MeasureTheory

theorem mixture_area {ρ : ℝ} {f : ℝ → ℝ} (h : Integrable (fun z => f (chart ρ z)) area) :
    mixture ρ f = (∫ z, f (chart ρ z) ∂area)/π := by
  have ha : area = (volume.restrict (Ioc (0:ℝ) 1)).prod (volume.restrict (Ioc (0:ℝ) π)) := by
    rw [area,rectangle,Measure.volume_eq_prod,← Measure.prod_restrict,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc,Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  rw [ha] at h ⊢
  rw [integral_prod _ h]
  unfold mixture angleMean
  simp_rw [intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le pi_pos.le,integral_div]
  rfl

def ramp (a b y : ℝ) := max 0 (min 1 ((b-y)/(b-a)))

theorem ramp_continuous (a b : ℝ) : Continuous (ramp a b) := by
  unfold ramp
  fun_prop

theorem ramp_mem (a b y : ℝ) : ramp a b y ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

variable {a b y : ℝ}

theorem ramp_one (hab : a < b) (hy : y ≤ a) : ramp a b y = 1 := by
  have h := (one_le_div (sub_pos.mpr hab)).mpr (sub_le_sub_left hy b)
  rw [ramp,min_eq_left h,max_eq_right zero_le_one]

theorem ramp_zero (hab : a < b) (hy : b ≤ y) : ramp a b y = 0 :=
  max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr hy) (sub_nonneg.mpr hab.le)))

theorem ramp_sandwich (ρ : ℝ) (hab : a < b) :
    lawCDF ρ a ≤ mixture ρ (ramp a b) ∧ mixture ρ (ramp a b) ≤ lawCDF ρ b := by
  have : IsFiniteMeasure area := area_finite
  have hi : Integrable (fun z => ramp a b (chart ρ z)) area := by
    refine (integrable_const (1:ℝ)).mono' ((ramp_continuous a b).comp
      (chart_continuous ρ)).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (ramp_mem a b (chart ρ z)).1]
    exact (ramp_mem _ _ _).2
  rw [mixture_area hi,lawCDF_integral,lawCDF_integral]
  constructor
  · apply div_le_div_of_nonneg_right _ pi_pos.le
    apply integral_mono (oneBelow_integrable _ _) hi
    intro z
    by_cases h : z ∈ below ρ a
    · simp [oneBelow,h,ramp_one hab (show chart ρ z ≤ a from h)]
    simpa [oneBelow,h] using (ramp_mem a b (chart ρ z)).1
  · apply div_le_div_of_nonneg_right _ pi_pos.le
    apply integral_mono hi (oneBelow_integrable _ _)
    intro z
    by_cases h : z ∈ below ρ b
    · simpa [oneBelow,h] using (ramp_mem a b (chart ρ z)).2
    simp [oneBelow,h,ramp_zero hab (le_of_not_ge (show ¬chart ρ z ≤ b from h))]

variable {d : ℕ} {v : Idx d → ℝ}

theorem scaled_monotone (hd : 0 < d) (hv : StrictMono v) : StrictMono (scaledValue v) :=
  fun _ _ h => div_lt_div_of_pos_right (hv h) (by positivity)

theorem rank_sum (j : Idx d) :
    (∑ i : Idx d, if i < j then (1:ℝ) else 0) = (j.val:ℝ) := by
  have h : Finset.univ.filter (fun i => i < j) = Finset.Iio j := by ext; simp
  rw [Finset.sum_boole,h,Fin.card_Iio]

theorem rank_lower (hd : 0 < d) (hv : StrictMono v) (hab : a < b)
    {j : Idx d} (hj : scaledValue v j ≤ a) :
    (j.val:ℝ)/((d:ℝ)+1) ≤ empirical v (ramp a b) := by
  rw [← rank_sum j,empirical,mean]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro i _
  split_ifs with h
  · exact (ramp_one hab (((scaled_monotone hd hv) h).le.trans hj)).ge
  exact (ramp_mem _ _ _).1

theorem rank_upper (hd : 0 < d) (hv : StrictMono v) (hab : a < b)
    {j : Idx d} (hj : b ≤ scaledValue v j) :
    empirical v (ramp a b) ≤ (j.val:ℝ)/((d:ℝ)+1) := by
  rw [← rank_sum j,empirical,mean]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro i _
  split_ifs with h
  · exact (ramp_mem _ _ _).2
  exact (ramp_zero hab (hj.trans ((scaled_monotone hd hv).monotone (le_of_not_gt h)))).le

end PolynomialEigenfunctionZeros

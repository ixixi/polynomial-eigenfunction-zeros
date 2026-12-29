module

public import PolynomialEigenfunctionZeros.NegativeAxis

/-! The mass of the compactified limit at the point at infinity. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros
open Filter Topology Set MeasureTheory

def step (n : ℕ) := ((n:ℝ)+2)⁻¹

theorem step_pos (n : ℕ) : 0 < step n := by unfold step; positivity

theorem step_le (n : ℕ) : step n ≤ 1/2 := by
  rw [step,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by simp)

theorem step_limit : Tendsto step atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)

theorem branch_limit (ν : CompactLaw) :
    Tendsto (fun n => branch ν (step n)) atTop
      (𝓝 ((ν : Measure Segment).real ({0} : Set Segment)ᶜ)) := by
  rw [← integral_indicator_one (measurableSet_singleton (0:Segment)).compl]
  apply tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
    (fun n => (fraction_continuous (step_pos n)).aestronglyMeasurable)
    (integrable_const _) (fun n => Eventually.of_forall fun z => ?_)
  · refine Eventually.of_forall fun z => ?_
    by_cases hz : z = 0
    · subst z
      simp [fraction]
    · have ht := tendsto_const_nhds (x := z.val) |>.div
        ((step_limit.mul_const (1-z.val)).const_add z.val)
        (show z.val+0*(1-z.val) ≠ 0 by simpa using (positive_coordinate hz).ne')
      simpa [fraction,hz,(positive_coordinate hz).ne',Pi.div_def] using ht
  · rw [Real.norm_eq_abs,abs_of_nonneg (fraction_mem (step_pos n) z).1]
    exact (fraction_mem (step_pos n) z).2

theorem no_escape {ν : CompactLaw} {r L : ℝ} (h : solves r L ν) :
    (ν : Measure Segment) ({0} : Set Segment) = 0 := by
  have hc : Continuous (fun w : ℝ × ℝ => residual w.1 r L w.2) := by unfold residual; fun_prop
  let q := (ν : Measure Segment).real ({0} : Set Segment)ᶜ
  have hl := (hc.tendsto (0,q)).comp (step_limit.prodMk_nhds (branch_limit ν))
  have he : residual 0 r L q = 0 := tendsto_nhds_unique hl
    (tendsto_const_nhds.congr' (Eventually.of_forall fun n =>
      (satisfies_residual h (step_pos n)).symm))
  have hh : (1-q)^3 = (0:ℝ) := by unfold residual at he; linear_combination he
  have hx : 1-q = 0 := by by_contra hh'; exact (pow_ne_zero 3 hh') hh
  unfold q at hx
  rw [measureReal_compl (measurableSet_singleton _)] at hx
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp (by simpa using hx)

end PolynomialEigenfunctionZeros

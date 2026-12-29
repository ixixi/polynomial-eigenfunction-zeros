module

public import PolynomialEigenfunctionZeros.Residues

/-! Vertical boundary tests at arbitrary positive heights. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros
open Filter Topology Set MeasureTheory

def vertical (η : ℝ) : ℂ := (η:ℂ)*Complex.I

theorem vertical_step (n : ℕ) : vertical (step n) = increment n := rfl

theorem vertical_ne {η : ℝ} (hη : 0 < η) : vertical η ≠ 0 :=
  mul_ne_zero (by exact_mod_cast hη.ne') Complex.I_ne_zero

theorem vertical_limit : Tendsto vertical (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have ht : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  unfold vertical
  simpa [Function.comp_def] using
    ((Complex.continuous_ofReal.tendsto _).comp ht).mul_const Complex.I

theorem vertical_residue_bound (a y : ℝ) {η : ℝ} (hη : 0 < η) :
    ‖vertical η * ((a:ℂ) + vertical η - y)⁻¹‖ ≤ 1 := by
  have h := Complex.abs_im_le_norm ((a:ℂ)+vertical η-y)
  have he : |((a:ℂ)+vertical η-y).im| = η := by simp [vertical,abs_of_pos hη]
  rw [he] at h
  rw [← div_eq_mul_inv,norm_div,div_le_one (lt_of_lt_of_le hη h)]
  simpa [vertical,norm_mul,abs_of_pos hη] using h

theorem vertical_residue_limit (μ : RealLaw) (a : ℝ) :
    Tendsto (fun η => vertical η * cauchy μ (a+vertical η)) (𝓝[>] (0:ℝ))
      (𝓝 (((μ : Measure ℝ).real {a}):ℂ)) := by
  let f := fun (η y : ℝ) => vertical η*((a:ℂ)+vertical η-y)⁻¹
  let g := ({a} : Set ℝ).indicator (fun _ => (1:ℂ))
  have hl (y) : Tendsto (fun η => f η y) (𝓝[>] (0:ℝ)) (𝓝 (g y)) := by
    by_cases h : y = a
    · subst y
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with η hη
      simp [g,f,vertical_ne hη]
    have hn : (a:ℂ)+0-y ≠ 0 := by
      rw [add_zero]; exact sub_ne_zero.mpr (by exact_mod_cast Ne.symm h)
    simpa [f,g,h] using vertical_limit.mul
      (((vertical_limit.const_add (a:ℂ)).sub_const (y:ℂ)).inv₀ hn)
  have h := tendsto_integral_filter_of_dominated_convergence (μ := (μ : Measure ℝ))
    (fun _ => (1:ℝ)) (F := f) (f := g)
    (Eventually.of_forall fun _ => by unfold f; fun_prop)
    (by
      filter_upwards [self_mem_nhdsWithin] with η hη
      exact Eventually.of_forall fun y => vertical_residue_bound a y hη)
    (integrable_const _) (Eventually.of_forall hl)
  unfold g f at h
  simp_rw [integral_indicator_const _ (measurableSet_singleton a),Complex.real_smul,
    mul_one,integral_const_mul] at h
  exact h

end PolynomialEigenfunctionZeros

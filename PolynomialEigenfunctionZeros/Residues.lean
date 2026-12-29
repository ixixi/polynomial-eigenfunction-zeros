module

public import PolynomialEigenfunctionZeros.RealLaw

/-! Evaluation of the cubic at a putative atom. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros
open Filter Topology Set MeasureTheory

def increment (n : ℕ) : ℂ := (step n:ℂ)*Complex.I

theorem increment_limit : Tendsto increment atTop (𝓝 0) := by
  unfold increment
  simpa [Function.comp_def] using
    ((Complex.continuous_ofReal.tendsto _).comp step_limit).mul_const Complex.I

theorem increment_ne (n : ℕ) : increment n ≠ 0 :=
  mul_ne_zero (by exact_mod_cast (step_pos n).ne') Complex.I_ne_zero

theorem increment_away (a : ℝ) (n : ℕ) : away (a + increment n + 4) := by
  intro x _ he
  have hi := congrArg Complex.im he
  simp [increment] at hi
  exact (step_pos n).ne' hi

theorem residue_bound (a y : ℝ) (n : ℕ) :
    ‖increment n * ((a:ℂ) + increment n - y)⁻¹‖ ≤ 1 := by
  have h := Complex.abs_im_le_norm ((a:ℂ)+increment n-y)
  have he : |((a:ℂ)+increment n-y).im| = step n := by simp [increment,abs_of_pos (step_pos n)]
  rw [he] at h
  rw [← div_eq_mul_inv,norm_div,div_le_one (lt_of_lt_of_le (step_pos n) h)]
  simpa [increment,norm_mul,abs_of_pos (step_pos n)] using h

theorem residue_limit (μ : RealLaw) (a : ℝ) :
    Tendsto (fun n => increment n * cauchy μ (a+increment n)) atTop
      (𝓝 (((μ : Measure ℝ).real {a}):ℂ)) := by
  let f := fun (n : ℕ) (y : ℝ) => increment n*((a:ℂ)+increment n-y)⁻¹
  let g := ({a} : Set ℝ).indicator (fun _ => (1:ℂ))
  have hl (y) : Tendsto (fun n => f n y) atTop (𝓝 (g y)) := by
    by_cases h : y = a
    · subst y
      simp [g,f,increment_ne]
    have hn : (a:ℂ)+0-y ≠ 0 := by
      rw [add_zero]; exact sub_ne_zero.mpr (by exact_mod_cast Ne.symm h)
    simpa [f,g,h] using increment_limit.mul
      (((increment_limit.const_add (a:ℂ)).sub_const (y:ℂ)).inv₀ hn)
  have h := tendsto_integral_of_dominated_convergence (μ := (μ : Measure ℝ))
    (fun _ => (1:ℝ)) (F := f) (f := g)
    (fun _ => by unfold f; fun_prop) (integrable_const _)
    (fun n => Eventually.of_forall fun y => residue_bound a y n)
    (Eventually.of_forall hl)
  unfold g f at h
  simp_rw [integral_indicator_const _ (measurableSet_singleton a),Complex.real_smul,
    mul_one,integral_const_mul] at h
  exact h

def testResidue (a ρ L w z : ℂ) :=
  -(a+w+4)^2*(a+w)^2*z^3 +
    w*(a+w+4)*(a+w)*(3*(a+w+4)+4*ρ)*z^2 +
    w^2*(a+w)*(ρ^2-3*(a+w+4))*z + w^3*(a+w+4-L)

def leftResidue (ρ L w z : ℂ) :=
  -(w-4)^2*z^3 + (w-4)*(3*w+4*ρ)*z^2 + (w-4)*(ρ^2-3*w)*z + w*(w-L)

def middleResidue (ρ L w z : ℂ) :=
  -(w+4)^2*z^3 + (w+4)*(3*(w+4)+4*ρ)*z^2 + w*(ρ^2-3*(w+4))*z + w*(w+4-L)

theorem test_identity (a ρ L w G : ℂ) :
    testResidue a ρ L w (w*G) = w^3 * cubicEquation (a+w+4) ρ L G := by
  unfold cubicEquation testResidue
  ring

theorem left_identity (ρ L w G : ℂ) :
    leftResidue ρ L w (w*G) = w * cubicEquation ((-4)+w+4) ρ L G := by
  unfold cubicEquation leftResidue
  ring

theorem middle_identity (ρ L w G : ℂ) :
    middleResidue ρ L w (w*G) = w * cubicEquation (0+w+4) ρ L G := by
  unfold cubicEquation middleResidue
  ring

theorem residue_vanish {μ : RealLaw} {ρ L : ℝ} (h : realSolves ρ L μ)
    (a : ℝ) (P : ℂ → ℂ → ℂ) (hp : Continuous (fun z : ℂ × ℂ => P z.1 z.2))
    (k : ℕ) (he : ∀ w G, P w (w*G) = w^k * cubicEquation (a+w+4) ρ L G) :
    P 0 ((μ : Measure ℝ).real {a}) = 0 := by
  have ht := (hp.tendsto _).comp (increment_limit.prodMk_nhds (residue_limit μ a))
  apply tendsto_nhds_unique ht
  apply tendsto_const_nhds.congr'
  refine Eventually.of_forall fun n => ?_
  have hf := h.2 _ (increment_away a n)
  rw [add_sub_cancel_right] at hf
  dsimp only [Function.comp_def]
  rw [he,hf,mul_zero]

theorem atomless {μ : RealLaw} {ρ L : ℝ} (hr : 0 ≤ ρ) (h : realSolves ρ L μ)
    (a : ℝ) : (μ : Measure ℝ) {a} = 0 := by
  apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
  by_contra hn
  have hw := lt_of_le_of_ne measureReal_nonneg (Ne.symm hn)
  have hu : (μ : Measure ℝ).real {a} ≤ 1 := by
    simp
  by_cases h₁ : a = -4
  · subst a
    have he := residue_vanish h (-4) (leftResidue ρ L)
      (by unfold leftResidue; fun_prop) 1 (by
        intro w G
        push_cast
        rw [pow_one,left_identity])
    let w := (μ : Measure ℝ).real {-4}
    have hh : -4*w*(2*w+ρ)^2 = 0 := by
      apply Complex.ofReal_injective
      push_cast
      unfold leftResidue at he
      unfold w
      linear_combination he
    change 0 < w at hw
    exact (show -4*w*(2*w+ρ)^2 ≠ 0 by have := hw; positivity) hh
  by_cases h₂ : a = 0
  · subst a
    have he := residue_vanish h 0 (middleResidue ρ L)
      (by unfold middleResidue; fun_prop) 1 (by
        intro w G
        push_cast
        rw [pow_one,middle_identity])
    let w := (μ : Measure ℝ).real {0}
    have hh : 16*w^2*(3+ρ-w) = 0 := by
      apply Complex.ofReal_injective
      push_cast
      unfold middleResidue at he
      unfold w
      linear_combination he
    change 0 < w at hw
    change w ≤ 1 at hu
    have hz : 0 < 3+ρ-w := by linarith
    exact (show 16*w^2*(3+ρ-w) ≠ 0 by positivity) hh
  have he := residue_vanish h a (testResidue a ρ L)
    (by unfold testResidue; fun_prop) 3 (test_identity a ρ L)
  have h₃ : (a:ℂ)+4 ≠ 0 := by exact_mod_cast (show a+4 ≠ 0 by intro he; apply h₁; linarith)
  have h₄ : (a:ℂ) ≠ 0 := by exact_mod_cast h₂
  simp [testResidue,h₃,h₄] at he
  exact hn ((measureReal_eq_zero_iff (measure_ne_top _ _)).mpr he)

end PolynomialEigenfunctionZeros

module

public import PolynomialEigenfunctionZeros.NoEscape

/-! Recovering all moments without analytic continuation. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros
open Filter Topology Set MeasureTheory Polynomial

def resolvent (k n : ℕ) (z : Segment) := z.val^k / (1-step n*z.val)
def generating (ν : CompactLaw) (k n : ℕ) := ∫ z, resolvent k n z ∂(ν : Measure Segment)
def moment (ν : CompactLaw) (k : ℕ) := ∫ z : Segment, z.val^k ∂(ν : Measure Segment)

theorem resolvent_denom (n : ℕ) (z : Segment) : 1/2 ≤ 1-step n*z.val := by
  have h := mul_le_of_le_one_right (step_pos n).le z.property.2
  linarith [step_le n]

theorem resolvent_continuous (k n : ℕ) : Continuous (resolvent k n) := by
  unfold resolvent
  exact Continuous.div (by fun_prop) (by fun_prop) (fun z =>
    ne_of_gt (lt_of_lt_of_le (by norm_num) (resolvent_denom n z)))

theorem generating_limit (ν : CompactLaw) (k : ℕ) :
    Tendsto (generating ν k) atTop (𝓝 (moment ν k)) := by
  apply tendsto_integral_of_dominated_convergence (fun _ => (2:ℝ))
    (fun n => (resolvent_continuous k n).aestronglyMeasurable)
    (integrable_const _) (fun n => Eventually.of_forall fun z => ?_)
  · refine Eventually.of_forall fun z => ?_
    have ht := (tendsto_const_nhds (x := z.val^k)).div
      (tendsto_const_nhds.sub (step_limit.mul_const z.val))
      (show 1-0*z.val ≠ 0 by simp)
    simpa [resolvent,Pi.div_def] using ht
  · have hd := resolvent_denom n z
    have hp : 0 < 1 - step n*z.val := by linarith
    have h₀ := z.property.1
    rw [resolvent,Real.norm_eq_abs,abs_of_nonneg (by positivity),div_le_iff₀ hp]
    linarith [pow_le_one₀ h₀ z.property.2 (n := k)]

theorem generating_step (ν : CompactLaw) (k n : ℕ) :
    generating ν k n = moment ν k + step n * generating ν (k+1) n := by
  have h₁ : Integrable (fun z : Segment => z.val^k) (ν : Measure Segment) :=
    segment_integrable ν (by fun_prop)
  have h₂ := segment_integrable ν (resolvent_continuous (k+1) n)
  unfold generating moment
  rw [← integral_const_mul,← integral_add h₁ (h₂.const_mul (step n))]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  have hp : 0 < 1-step n*z.val := by linarith [resolvent_denom n z]
  unfold resolvent
  field_simp
  ring

theorem generating_first (ν : CompactLaw) (n : ℕ) :
    branch ν ((1-step n)⁻¹) = (1-step n)*generating ν 1 n := by
  unfold branch generating
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  have h : 0 < 1-step n := by linarith [step_le n]
  have he : z.val+(1-step n)⁻¹*(1-z.val) = (1-step n*z.val)/(1-step n) := by
    field_simp
    ring
  dsimp only [fraction,resolvent]
  rw [he,pow_one,div_div_eq_mul_div]
  ring

variable {μ ν : CompactLaw} {ρ L : ℝ}

theorem generating_unique (hr : 0 ≤ ρ) (hμ : solves ρ L μ) (hν : solves ρ L ν)
    (k : ℕ) : generating μ (k+1) = generating ν (k+1) := by
  induction k with
  | zero =>
    funext n
    have h : 0 < 1-step n := by linarith [step_le n]
    have he := branch_unique hr hμ hν (inv_pos.mpr h)
    rw [generating_first,generating_first] at he
    exact mul_left_cancel₀ h.ne' he
  | succ k ih =>
    have hm := tendsto_nhds_unique ((ih ▸ generating_limit μ (k+1)) :
      Tendsto (generating ν (k+1)) atTop (𝓝 (moment μ (k+1)))) (generating_limit ν _)
    funext n
    have he := congrFun ih n
    rw [generating_step,generating_step ν,hm] at he
    exact mul_left_cancel₀ (step_pos n).ne' (add_left_cancel he)

theorem moment_unique (hr : 0 ≤ ρ) (hμ : solves ρ L μ) (hν : solves ρ L ν)
    (k : ℕ) : moment μ k = moment ν k := by
  cases k with
  | zero => simp [moment]
  | succ k =>
    have h := generating_limit μ (k+1)
    rw [generating_unique hr hμ hν k] at h
    exact tendsto_nhds_unique h (generating_limit ν _)

theorem polynomial_integral_unique (hr : 0 ≤ ρ) (hμ : solves ρ L μ) (hν : solves ρ L ν)
    (p : ℝ[X]) :
    (∫ z : Segment, eval z.val p ∂(μ : Measure Segment)) =
    (∫ z : Segment, eval z.val p ∂(ν : Measure Segment)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have hc (p : ℝ[X]) : Continuous (fun z : Segment => eval z.val p) :=
      p.continuous.comp continuous_subtype_val
    simp_rw [eval_add]
    rw [integral_add (segment_integrable μ (hc p)) (segment_integrable μ (hc q)),
      integral_add (segment_integrable ν (hc p)) (segment_integrable ν (hc q)),hp,hq]
  | monomial k c =>
    simp_rw [eval_monomial,integral_const_mul]
    exact congrArg (c * ·) (moment_unique hr hμ hν k)

theorem integral_approximation (ν : CompactLaw) {f : C(Segment, ℝ)}
    {p : ℝ[X]} {ε : ℝ} (h : ‖p.toContinuousMapOn Segment - f‖ < ε) :
    |(∫ z : Segment, eval z.val p ∂(ν : Measure Segment)) -
      ∫ z, f z ∂(ν : Measure Segment)| ≤ ε := by
  have hp : Continuous (fun z : Segment => eval z.val p) := p.continuous.comp continuous_subtype_val
  rw [← integral_sub (segment_integrable ν hp) (segment_integrable ν f.continuous)]
  have hi := norm_integral_le_of_norm_le_const (μ := (ν : Measure Segment))
    (f := fun z => eval z.val p - f z) (C := ε)
    (Eventually.of_forall fun z => ((ContinuousMap.norm_coe_le_norm _ z).trans h.le))
  simpa [Real.norm_eq_abs] using hi

theorem compact_unique (hr : 0 ≤ ρ) (hμ : solves ρ L μ) (hν : solves ρ L ν) : μ = ν := by
  apply Subtype.ext
  change (μ : Measure Segment) = (ν : Measure Segment)
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  by_contra hn
  let a := ∫ z, f z ∂(μ : Measure Segment)
  let b := ∫ z, f z ∂(ν : Measure Segment)
  have he : 0 < |a-b| := abs_pos.mpr (sub_ne_zero.mpr hn)
  let F : C(Segment,ℝ) := ⟨f,f.continuous⟩
  obtain ⟨p,hp⟩ := exists_polynomial_near_continuousMap 0 1 F (|a-b|/3) (by positivity)
  have h₁ := integral_approximation μ hp
  have h₂ := integral_approximation ν hp
  rw [polynomial_integral_unique hr hμ hν p] at h₁
  let y := ∫ z : Segment, eval z.val p ∂(ν : Measure Segment)
  change |y-a| ≤ |a-b|/3 at h₁
  change |y-b| ≤ |a-b|/3 at h₂
  have h₃ := abs_sub_le a y b
  rw [abs_sub_comm a y] at h₃
  linarith only [h₁,h₂,h₃,he]

end PolynomialEigenfunctionZeros

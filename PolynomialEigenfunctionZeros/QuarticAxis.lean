module

public import PolynomialEigenfunctionZeros.QuarticRegular

/-! Vertical monotonicity confines every complex zero of every limit to the
real axis. This argument only uses the real factorization at finite degree. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros.Quartic
open Polynomial Filter Topology Set Metric

def realPart (U : ℂ → ℂ) (x : ℝ) := (U x).re

def realAxis (U : ℂ → ℂ) := ∀ x : ℝ, U x = (realPart U x : ℂ)

variable {a κ w L : ℝ} {j : ℕ} {U : ℂ → ℂ}

theorem realPart_deriv (hd : Differentiable ℂ U) :
    deriv (realPart U) = realPart (deriv U) :=
  funext fun x => (hd x).hasDerivAt.real_of_complex.deriv

theorem realPart_smooth (hd : Differentiable ℂ U) :
    Differentiable ℝ (realPart U) :=
  fun x => (hd x).hasDerivAt.real_of_complex.differentiableAt

theorem realAxis.derivative (hr : realAxis U) (hd : Differentiable ℂ U) :
    realAxis (deriv U) := by
  intro x
  have ht := ((hd x).hasDerivAt.real_of_complex).ofReal_comp
  have hh := (hd x).hasDerivAt.comp_ofReal
  have he : (fun x : ℝ => U x) = (fun x : ℝ => (realPart U x : ℂ)) := funext hr
  rw [he] at hh
  exact hh.unique ht

theorem regular.real_equation (h : regular a κ w L U) (hr : realAxis U) (x : ℝ) :
    12*(x*deriv (deriv (realPart U)) x+a*deriv (realPart U) x) =
      (w*potential κ (w*x)-L)*realPart U x := by
  have hd := hr.derivative h.1
  have hdd := hd.derivative h.1.deriv
  have he := h.2.2 x
  rw [hr x,hd x,hdd x] at he
  rw [realPart_deriv h.1,realPart_deriv h.1.deriv]
  unfold potential at he ⊢
  apply Complex.ofReal_injective
  push_cast
  linear_combination -he

theorem regular.real_simple (h : regular a κ w L U) (ha : 0 < a) (hr : realAxis U)
    (x : ℝ) (hx : realPart U x = 0) : deriv (realPart U) x ≠ 0 := by
  have ht := h.simple ha x (by rw [hr x,hx,Complex.ofReal_zero])
  rw [realPart_deriv h.1]
  rw [hr.derivative h.1 x] at ht
  exact_mod_cast ht

theorem Sample.real (u : Sample a j) (w : ℝ) : realAxis (u.fn w) := by
  intro x
  have h : u.fn w x = (Complex.ofReal (Real.exp ((-w/u.h)*x) *
      ∏ i, (1+tilt u.h w (u.r i)*x))) := by
    rw [Sample.fn,product_profile u.factor u.away]
    simp only [Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_prod,Complex.ofReal_add,
      Complex.ofReal_one]
  simp only [realPart,h,Complex.ofReal_re]

theorem vertical_factor (b : ℝ) {z y : ℂ} (hr : y.re = z.re) (hi : |y.im| ≤ |z.im|) :
    ‖1+(b:ℂ)*y‖ ≤ ‖1+(b:ℂ)*z‖ := by
  have hsq : y.im^2 ≤ z.im^2 := sq_le_sq.mpr hi
  apply le_of_sq_le_sq _ (norm_nonneg _)
  simp [Complex.sq_norm,Complex.normSq_apply,hr]
  nlinarith only [mul_le_mul_of_nonneg_left hsq (sq_nonneg b)]

theorem Sample.vertical (u : Sample a j) (w : ℝ) {z y : ℂ}
    (hr : y.re = z.re) (hi : |y.im| ≤ |z.im|) :
    ‖u.fn w y‖ ≤ ‖u.fn w z‖ := by
  simp only [Sample.fn,product_profile u.factor u.away,norm_mul,norm_prod,Complex.norm_exp,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,hr]
  exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    (fun i _ => vertical_factor (tilt u.h w (u.r i)) hr hi)) (Real.exp_pos _).le

variable {u : ℕ → Sample a j} {ws : ℕ → ℝ}

theorem sample_real_limit (hf : TendstoLocallyUniformlyOn (fun n => (u n).fn (ws n)) U atTop univ) :
    realAxis U := by
  intro x
  have ht := hf.tendsto_at (mem_univ (x : ℂ))
  exact tendsto_nhds_unique_of_eventuallyEq ht
    (Complex.continuous_ofReal.continuousAt.tendsto.comp (Complex.continuous_re.continuousAt.tendsto.comp ht))
    (Eventually.of_forall fun n => (u n).real (ws n) x)

theorem sample_real_zeros (hd : Differentiable ℂ U) (ho : U 0 = 1)
    (hf : TendstoLocallyUniformlyOn (fun n => (u n).fn (ws n)) U atTop univ)
    (z : ℂ) (hz : U z = 0) : z.im = 0 := by
  by_contra hne
  have hcl : (z.re:ℂ) ∈ closure ({y | U y = 0} \ {(z.re:ℂ)}) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    let t := min (ε/2) |z.im|
    have ht : 0 < t := lt_min (by positivity) (abs_pos.mpr hne)
    let y : ℂ := z.re+t*Complex.I
    have hr : y.re = z.re := by simp [y]
    have hi : y.im = t := by simp [y]
    have hy : |y.im| ≤ |z.im| := by rw [hi,abs_of_pos ht]; exact min_le_right _ _
    have h₁ : ‖U y‖ ≤ ‖U z‖ := le_of_tendsto_of_tendsto (hf.tendsto_at (mem_univ y)).norm
      (hf.tendsto_at (mem_univ z)).norm (Eventually.of_forall fun n => (u n).vertical _ hr hy)
    rw [hz,norm_zero] at h₁
    refine ⟨y,⟨norm_le_zero_iff.mp h₁,?_⟩,?_⟩
    · intro he
      have he' : y = ↑z.re := he
      rw [he',Complex.ofReal_im] at hi
      exact ht.ne hi
    · rw [dist_comm,dist_eq_norm]
      simp only [y,add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht,
        Complex.norm_I,mul_one]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hu := (show AnalyticOnNhd ℂ U univ from fun x _ => hd.analyticAt x)
    |>.eqOn_zero_of_preconnected_of_mem_closure isPreconnected_univ (mem_univ _) hcl
  have h := hu (mem_univ 0)
  simp [ho] at h

theorem quartic_axes (hu : ∀ z, U z = 0 → z.im = 0) (e : ℕ) (q : ℂ)
    (hq : q^e*U (q^2) = 0) : q.re = 0 ∨ q.im = 0 := by
  rcases mul_eq_zero.mp hq with h|h
  · simp [eq_zero_of_pow_eq_zero h]
  have ht := hu _ h
  rw [sq,Complex.mul_im] at ht
  exact mul_eq_zero.mp (show q.re*q.im = 0 by linarith)

end PolynomialEigenfunctionZeros.Quartic

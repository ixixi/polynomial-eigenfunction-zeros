module

public import PolynomialEigenfunctionZeros.Moments
public import Mathlib.Topology.ContinuousMap.Weierstrass

/-! Continuous tests of the normalized spectral distribution. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros
open Filter Topology Set Real Polynomial

variable {d : ℕ} {ρ : ℝ} {f g : ℝ → ℝ}

def angular (ρ : ℝ) (f : ℝ → ℝ) (s : ℝ) := angleMean (fun u => f (symbol ρ s u))

theorem symbol_range (hr : 0 ≤ ρ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (u : ℝ) :
    symbol ρ s u ∈ Icc (lower ρ) (upper ρ) := by
  have h₀ : 0 ≤ 2*link ρ s := mul_nonneg (by norm_num) (sqrt_nonneg _)
  have h := mul_le_mul_of_nonneg_left (cos_le_one u) h₀
  have h' := mul_le_mul_of_nonneg_left (neg_one_le_cos u) h₀
  obtain ⟨hl,hu⟩ := band_bounds hr hs.1 hs.2
  unfold symbol
  constructor <;> linarith

theorem symbol_slice (ρ s : ℝ) : Continuous (symbol ρ s) :=
  (symbol_continuous ρ).comp (continuous_const.prodMk continuous_id')

theorem angular_continuous (ρ : ℝ) (hf : Continuous f) : Continuous (angular ρ f) := by
  rw [continuous_iff_continuousAt]
  intro s
  apply tendsto_iff_seq_tendsto.mpr
  intro u hu
  apply angle_limit (fun n => hf.comp (symbol_slice ρ (u n))) (hf.comp (symbol_slice ρ s))
  intro φ hφ x _ θ hθ
  exact (hf.tendsto _).comp (((symbol_continuous ρ).tendsto (s,x)).comp
    ((hu.comp hφ.tendsto_atTop).prodMk_nhds hθ))

theorem angular_add (ρ : ℝ) (hf : Continuous f) (hg : Continuous g) (s : ℝ) :
    angular ρ (fun x => f x + g x) s = angular ρ f s + angular ρ g s := by
  unfold angular angleMean
  rw [← add_div]
  exact congrArg (fun x : ℝ => x/π) (intervalIntegral.integral_add (a := 0) (b := π)
    (μ := MeasureTheory.volume) ((hf.comp (symbol_slice ρ s)).intervalIntegrable _ _)
    ((hg.comp (symbol_slice ρ s)).intervalIntegrable _ _))

theorem mixture_add (ρ : ℝ) (hf : Continuous f) (hg : Continuous g) :
    mixture ρ (fun x => f x + g x) = mixture ρ f + mixture ρ g := by
  change (∫ s in (0:ℝ)..1, angular ρ (fun x => f x+g x) s) = _
  simp_rw [angular_add ρ hf hg]
  exact intervalIntegral.integral_add ((angular_continuous ρ hf).intervalIntegrable _ _)
    ((angular_continuous ρ hg).intervalIntegrable _ _)

theorem mixture_smul (ρ c : ℝ) (f : ℝ → ℝ) :
    mixture ρ (fun x => c * f x) = c * mixture ρ f := by
  unfold mixture angleMean
  simp_rw [intervalIntegral.integral_const_mul,mul_div_assoc]
  rw [intervalIntegral.integral_const_mul]

theorem mixture_bound (hr : 0 ≤ ρ) {M : ℝ}
    (h : ∀ x ∈ Icc (lower ρ) (upper ρ), |f x| ≤ M) :
    |mixture ρ f| ≤ M := by
  have h₁ (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : |angular ρ f s| ≤ M := by
    have ha := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := π)
      (f := fun u => f (symbol ρ s u)) (C := M) (fun x _ => by
        rw [Real.norm_eq_abs]; exact h _ (symbol_range hr hs x))
    rw [Real.norm_eq_abs,sub_zero,abs_of_pos pi_pos] at ha
    rw [angular,angleMean,abs_div,abs_of_pos pi_pos]
    exact (div_le_iff₀ pi_pos).mpr ha
  have h₂ := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1)
    (f := angular ρ f) (C := M) (by
      intro x hx
      rw [uIoc_of_le zero_le_one] at hx
      rw [Real.norm_eq_abs]; exact h₁ x ⟨hx.1.le,hx.2⟩)
  rw [Real.norm_eq_abs,sub_zero,abs_one,mul_one] at h₂
  exact h₂

theorem empirical_add (v : Idx d → ℝ) (f g : ℝ → ℝ) :
    empirical v (fun x => f x + g x) = empirical v f + empirical v g := by
  rw [empirical,mean,Finset.sum_add_distrib,add_div]; rfl

theorem empirical_smul (v : Idx d → ℝ) (c : ℝ) (f : ℝ → ℝ) :
    empirical v (fun x => c * f x) = c * empirical v f := by
  rw [empirical,mean,← Finset.mul_sum,mul_div_assoc]; rfl

theorem empirical_bound {v : Idx d → ℝ} {M : ℝ}
    (h : ∀ i, |f (scaledValue v i)| ≤ M) : |empirical v f| ≤ M := by
  rw [empirical,mean,abs_div,abs_of_pos (by positivity : 0 < (d:ℝ)+1)]
  apply (div_le_iff₀ (by positivity : 0 < (d:ℝ)+1)).mpr
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine (Finset.sum_le_card_nsmul _ _ _ (fun i _ => h i)).trans ?_
  simp [Idx,nsmul_eq_mul,mul_comm]

variable {D : ℕ → ℕ} {m e τ : ℕ → ℝ} {v : ∀ n, Idx (D n) → ℝ}

theorem polynomial_test (h : Growth D m e ρ τ) (hv : ∀ n, ordered (D n) (m n) (e n) (τ n) (v n))
    (p : ℝ[X]) :
    Tendsto (fun n => empirical (v n) (fun x => eval x p)) atTop
      (𝓝 (mixture ρ (fun x => eval x p))) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp_rw [eval_add,fun n => empirical_add (v n) (fun x => eval x p) (fun x => eval x q),
      mixture_add ρ p.continuous q.continuous]
    exact hp.add hq
  | monomial l c =>
    simp_rw [eval_monomial,empirical_smul,mixture_smul]
    exact (moments h hv l).const_mul c

theorem spectral_weak (h : Growth D m e ρ τ) (hv : ∀ n, ordered (D n) (m n) (e n) (τ n) (v n))
    (hf : Continuous f) :
    Tendsto (fun n => empirical (v n) f) atTop (𝓝 (mixture ρ f)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn (lower ρ-1) (upper ρ+1)
    f hf.continuousOn (ε/4) (by positivity)
  let q := fun x => eval x p
  let r := fun x => q x + (-1)*f x
  have hr (x) (hx : x ∈ Icc (lower ρ-1) (upper ρ+1)) : |r x| ≤ ε/4 := by
    simpa [r,q,sub_eq_add_neg] using (hp x hx).le
  have hm : |mixture ρ q - mixture ρ f| ≤ ε/4 := by
    have h₁ := mixture_bound (f := r) (ratio_nonnegative h) (M := ε/4) (by
      intro x hx
      exact hr x ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    unfold r at h₁
    rw [mixture_add ρ (show Continuous q from p.continuous) (show Continuous (fun x => (-1)*f x) from continuous_const.mul hf),
      mixture_smul,neg_one_mul,← sub_eq_add_neg] at h₁
    exact h₁
  filter_upwards [no_outliers h hv (show (0:ℝ) < 1 by norm_num),
    (Metric.tendsto_nhds.mp (polynomial_test h hv p)) (ε/4) (by positivity)] with n hn hn'
  have he : |empirical (v n) q - empirical (v n) f| ≤ ε/4 := by
    have h₁ := empirical_bound (v := v n) (f := r) (M := ε/4)
      (fun i => hr _ ⟨(hn i).1.le,(hn i).2.le⟩)
    unfold r at h₁
    rw [empirical_add,empirical_smul,neg_one_mul,← sub_eq_add_neg] at h₁
    exact h₁
  rw [Real.dist_eq] at hn' ⊢
  change |empirical (v n) q - mixture ρ q| < _ at hn'
  rw [abs_le] at hm he
  rw [abs_lt] at hn' ⊢
  constructor <;> linarith

end PolynomialEigenfunctionZeros

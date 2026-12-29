module

public import PolynomialEigenfunctionZeros.Waves
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Averaging over angles selects the closed walks in a matrix power. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros
open Filter Topology Set Matrix Real

def angleMean (f : ℝ → ℝ) := (∫ x in (0:ℝ)..π, f x)/π

theorem angle_limit {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} (hf : ∀ n, Continuous (f n))
    (hg : Continuous g) (h : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ u ∈ Icc (0:ℝ) π,
      ∀ θ : ℕ → ℝ, Tendsto θ atTop (𝓝 u) → Tendsto (fun n => f (φ n) (θ n)) atTop (𝓝 (g u))) :
    Tendsto (fun n => angleMean (f n)) atTop (𝓝 (angleMean g)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hu : ∀ᶠ n in atTop, ∀ x ∈ Icc (0:ℝ) π, |f n x - g x| < ε/2 := by
    by_contra hh
    obtain ⟨φ,hφ,hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp hh)
    push Not at hbad
    choose θ hθ hb using hbad
    obtain ⟨u,hu,ψ,hψ,hlim⟩ := isCompact_Icc.tendsto_subseq hθ
    have h₁ := h (φ ∘ ψ) (hφ.comp hψ) u hu (θ ∘ ψ) hlim
    have h₂ := (hg.tendsto u).comp hlim
    obtain ⟨n,hn⟩ := ((h₁.sub h₂).abs.eventually_lt_const
      (show |g u - g u| < ε/2 by simp; positivity)).exists
    exact (hb (ψ n)).not_gt hn
  filter_upwards [hu] with n hn
  have h₁ := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0:ℝ)) (b := π) (C := ε/2) (f := fun x => f n x-g x) (by
      intro x hx
      rw [Real.norm_eq_abs]
      rw [uIoc_of_le pi_pos.le] at hx
      exact (hn x ⟨hx.1.le,hx.2⟩).le)
  rw [intervalIntegral.integral_sub ((hf n).intervalIntegrable _ _)
    (hg.intervalIntegrable _ _), sub_zero,abs_of_pos pi_pos,Real.norm_eq_abs] at h₁
  rw [Real.dist_eq,angleMean,angleMean,← sub_div,abs_div,abs_of_pos pi_pos]
  exact (div_le_iff₀ pi_pos).mpr h₁ |>.trans_lt (by linarith)

theorem angle_wave {D : ℕ} (p i : Idx D) :
    (∫ x in (0:ℝ)..π, wave p x i) = if i = p then π else 0 := by
  by_cases h : i = p
  · simp [wave,phase,h]
  have hn : (i.val:ℝ)-p.val ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast (show i.val ≠ p.val from fun he => h (Fin.ext he)))
  have hs := Real.sin_int_mul_pi ((i.val:ℤ) - p.val)
  push_cast at hs
  unfold wave phase
  rw [intervalIntegral.integral_comp_mul_left _ hn,integral_cos,hs,mul_zero,sin_zero]
  simp [h]

theorem angle_matrix {D : ℕ} (A : Matrix (Idx D) (Idx D) ℝ) (p : Idx D) :
    angleMean (fun x => (A *ᵥ wave p x) p) = A p p := by
  unfold angleMean Matrix.mulVec dotProduct
  rw [intervalIntegral.integral_finsetSum (fun i _ =>
    (show Continuous (fun x => A p i * wave p x i) by unfold wave phase; fun_prop).intervalIntegrable _ _)]
  simp_rw [intervalIntegral.integral_const_mul,angle_wave]
  simp [mul_ite,pi_ne_zero]

def siteMoment (ρ : ℝ) (l : ℕ) (s : ℝ) := angleMean (fun θ => (symbol ρ s θ)^l)

theorem continuous_symbol_power (ρ s : ℝ) (l : ℕ) : Continuous (fun θ => (symbol ρ s θ)^l) :=
  ((symbol_continuous ρ).comp (continuous_const.prodMk continuous_id')).pow l

theorem siteMoment_continuous (ρ : ℝ) (l : ℕ) : Continuous (siteMoment ρ l) := by
  rw [continuous_iff_continuousAt]
  intro s
  apply tendsto_iff_seq_tendsto.mpr
  intro u hu
  apply angle_limit (fun n => continuous_symbol_power ρ (u n) l)
    (continuous_symbol_power ρ s l)
  intro φ hφ x _ θ hθ
  exact (((symbol_continuous ρ).tendsto (s,x)).comp
    ((hu.comp hφ.tendsto_atTop).prodMk_nhds hθ)).pow l

theorem diagonal_limit {D : ℕ → ℕ} {m e τ : ℕ → ℝ} {ρ s : ℝ} {i : ∀ n, Idx (D n)}
    (g : Growth D m e ρ τ) (hi : Tendsto (fun n => site (D n) (i n).val) atTop (𝓝 s))
    (l : ℕ) : Tendsto (fun n => (scaledJac (D n) (m n) (e n) (τ n) ^ l) (i n) (i n))
      atTop (𝓝 (siteMoment ρ l s)) := by
  let A := fun n => scaledJac (D n) (m n) (e n) (τ n) ^ l
  let f := fun n x => (A n *ᵥ wave (i n) x) (i n)
  have hf : ∀ n, Continuous (f n) := by
    intro n
    unfold f Matrix.mulVec dotProduct wave phase
    fun_prop
  have h : Tendsto (fun n => angleMean (f n)) atTop (𝓝 (siteMoment ρ l s)) := by
    apply angle_limit hf (continuous_symbol_power ρ s l)
    intro φ hφ u _ θ hθ
    exact wave_limit (i := fun n => i (φ n)) (growth_subsequence g hφ.tendsto_atTop)
      (hi.comp hφ.tendsto_atTop) hθ l
  simpa only [f,A,angle_matrix] using h

end PolynomialEigenfunctionZeros

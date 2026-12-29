module
public import PolynomialEigenfunctionZeros.JacobiArray
public import PolynomialEigenfunctionZeros.ArrayFilling
public import PolynomialEigenfunctionZeros.UniformWaves

/-! The boundary and the whole positive ray of recurrence coefficients. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros
open Filter Topology Set

def arrayBlim (ρ s : ℝ) := centre ρ (min s 1)
def arrayAlim (ρ s : ℝ) := link ρ (min s 1)

theorem array_continuous (ρ : ℝ) :
    Continuous (arrayBlim ρ) ∧ Continuous (arrayAlim ρ) ∧ ∀ s, 0 ≤ arrayAlim ρ s := by
  refine ⟨?_,?_,fun _ => Real.sqrt_nonneg _⟩
  · unfold arrayBlim centre; fun_prop
  · unfold arrayAlim link radicand; fun_prop

theorem array_ends (ρ : ℝ) :
    arrayBlim ρ 1 = upper ρ ∧ arrayAlim ρ 1 = 0 ∧ arrayBlim ρ 0 = 4 ∧ arrayAlim ρ 0 = 0 := by
  norm_num [arrayAlim,arrayBlim,link,radicand,centre,upper]
  ring

variable {D k : ℕ → ℕ} {m e τ : ℕ → ℝ} {ρ s : ℝ}

theorem size_ratio (g : Growth D m e ρ τ) :
    Tendsto (fun n => ((D n:ℝ)+1)/(D n:ℝ)) atTop (𝓝 1) := by
  have ht : Tendsto (fun n => (D n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp g.divergent
  have hn (n) : (D n:ℝ) ≠ 0 := (Nat.cast_pos.mpr (g.positive n)).ne'
  simp_rw [add_div,div_self (hn _),one_div]
  simpa [Function.comp_def] using (tendsto_inv_atTop_zero.comp ht).const_add 1

theorem array_uniform (g : Growth D m e ρ τ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ k : ℕ,
      |arrayB ρ (D n) (m n) (e n) (τ n) k - arrayBlim ρ (site (D n) k)| < ε ∧
      |arrayA (D n) (m n) (e n) (τ n) k - arrayAlim ρ (site (D n) k)| < ε := by
  have ht : Tendsto (fun n => (D n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp g.divergent
  have hi : Tendsto (fun n => (D n:ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp ht
  filter_upwards [uniform_diagonals g hε,hi.abs.eventually_lt_const
    (by simpa using hε : |(0:ℝ)| < ε)] with n hn hsmall j
  by_cases hj : j ≤ D n
  · have hs := (site_mem (d := D n) ⟨j, by omega⟩).2
    change site (D n) j ≤ 1 at hs
    obtain ⟨hb,ha,_⟩ := hn ⟨j, by omega⟩
    simpa only [arrayB,arrayA,ite_eq_left hj,arrayBlim,arrayAlim,min_eq_left hs] using And.intro hb ha
  · have hs : 1 ≤ site (D n) j :=
      (one_le_div (Nat.cast_pos.mpr (g.positive n))).mpr (by exact_mod_cast le_of_not_ge hj)
    have he : min (site (D n) j) 1 = min (1:ℝ) 1 := by rw [min_eq_right hs,min_self]
    have hb : arrayBlim ρ (site (D n) j) = upper ρ := by
      rw [← (array_ends ρ).1]; unfold arrayBlim; rw [he]
    have ha : arrayAlim ρ (site (D n) j) = 0 := by
      rw [← (array_ends ρ).2.1]; unfold arrayAlim; rw [he]
    simpa only [arrayB,arrayA,ite_eq_right hj,hb,ha,sub_self,sub_zero,abs_zero] using And.intro hε hsmall

theorem array_moving (g : Growth D m e ρ τ)
    (hk : Tendsto (fun n => site (D n) (k n)) atTop (𝓝 s)) :
    Tendsto (fun n => arrayB ρ (D n) (m n) (e n) (τ n) (k n)) atTop (𝓝 (arrayBlim ρ s)) ∧
    Tendsto (fun n => arrayA (D n) (m n) (e n) (τ n) (k n)) atTop (𝓝 (arrayAlim ρ s)) := by
  have hb := ((array_continuous ρ).1.tendsto s).comp hk
  have ha := ((array_continuous ρ).2.1.tendsto s).comp hk
  constructor
  · apply tendsto_of_tendsto_of_dist hb
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [array_uniform g hε] with n hn
    simpa [Real.dist_eq,abs_sub_comm (arrayBlim _ _) _] using (hn (k n)).1
  · apply tendsto_of_tendsto_of_dist ha
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [array_uniform g hε] with n hn
    simpa [Real.dist_eq,abs_sub_comm (arrayAlim _ _) _] using (hn (k n)).2

theorem array_extremes (hr : 0 ≤ ρ) :
    IsLeast ((fun s => arrayBlim ρ s - 2*arrayAlim ρ s) '' Icc (0:ℝ) 1) (lower ρ) ∧
    IsGreatest ((fun s => arrayBlim ρ s + 2*arrayAlim ρ s) '' Icc (0:ℝ) 1) (upper ρ) := by
  obtain ⟨h₁,h₂⟩ := minimizer_mem hr
  refine ⟨⟨⟨minimizer ρ,⟨h₁,h₂.le⟩,?_⟩,?_⟩,⟨⟨1,right_mem_Icc.mpr zero_le_one,?_⟩,?_⟩⟩
  · simpa only [arrayBlim,arrayAlim,min_eq_left h₂.le] using lower_attained hr
  · rintro _ ⟨x,hx,rfl⟩
    simpa only [arrayBlim,arrayAlim,min_eq_left hx.2] using (band_bounds hr hx.1 hx.2).1
  · simpa only [arrayBlim,arrayAlim,min_self] using upper_attained ρ
  · rintro _ ⟨x,hx,rfl⟩
    simpa only [arrayBlim,arrayAlim,min_eq_left hx.2] using (band_bounds hr hx.1 hx.2).2

end PolynomialEigenfunctionZeros

module

public import PolynomialEigenfunctionZeros.ScaledJacobi
public import PolynomialEigenfunctionZeros.Bands
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Tactic.FunProp

/-! Scaling of Jacobi entries with an admissible signed shift. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros
open Filter Topology

theorem diagonal_shifted {d : ℝ} (hd : 0 < d) (m e τ k : ℝ) :
    diagY d m e τ k / d^3 =
      diagonalScale (m/d) (k/d) d⁻¹ (e/d) + (k/d)*(τ/d^2) := by
  rw [← diagonal_scaled hd]
  unfold diagY
  field_simp
  ring

theorem square_shifted {d : ℝ} (hd : 0 < d) (m e τ k : ℝ) :
    up d (k-1)*downY d m e τ k / (d^3)^2 =
      squareScale (m/d) (k/d) d⁻¹ (e/d) + 4*(k/d)*(τ/d^2)*(1-k/d+d⁻¹)^3 := by
  rw [← square_scaled hd]
  unfold up downY
  field_simp
  ring

set_option maxHeartbeats 500000 in
theorem moving_shift {d m e τ k : ℕ → ℝ} {r s : ℝ} (hd : ∀ n, 0 < d n)
    (hd' : Tendsto d atTop atTop) (he : ∀ n, e n = 0 ∨ e n = 1)
    (ht : Tendsto (fun n => τ n / (d n)^2) atTop (𝓝 0))
    (hm : Tendsto (fun n => m n / d n) atTop (𝓝 r))
    (hk : Tendsto (fun n => k n / d n) atTop (𝓝 s)) :
    Tendsto (fun n => diagY (d n) (m n) (e n) (τ n) (k n) / (d n)^3) atTop (𝓝 (centre r s)) ∧
    Tendsto (fun n => Real.sqrt (up (d n) (k n-1)*downY (d n) (m n) (e n) (τ n) (k n) /
      ((d n)^3)^2)) atTop (𝓝 (link r s)) := by
  have hh : Tendsto (fun n => (d n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hd'
  have hz : Tendsto (fun n => e n/d n) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
    · intro n
      exact div_nonneg (by rcases he n with h|h <;> simp [h]) (hd n).le
    · intro n
      have h₀ : 0 ≤ (d n)⁻¹ := inv_nonneg.mpr (hd n).le
      change e n / d n ≤ (d n)⁻¹
      rcases he n with h|h <;> simp [h, h₀]
  have h := hm.prodMk_nhds (hk.prodMk_nhds (hh.prodMk_nhds hz))
  have hb : Continuous (fun p : ℝ × ℝ × ℝ × ℝ => diagonalScale p.1 p.2.1 p.2.2.1 p.2.2.2) := by
    unfold diagonalScale centre
    fun_prop
  have ha : Continuous (fun p : ℝ × ℝ × ℝ × ℝ => squareScale p.1 p.2.1 p.2.2.1 p.2.2.2) := by
    unfold squareScale
    fun_prop
  have h₁ : diagonalScale r s 0 0 = centre r s := by simp [diagonalScale]
  have h₂ : squareScale r s 0 0 = radicand r s := by unfold squareScale radicand; ring
  constructor
  · simp_rw [fun n => diagonal_shifted (hd n) (m n) (e n) (τ n) (k n)]
    rw [← h₁]
    simpa only [Function.comp_def,mul_zero,add_zero] using
      ((hb.tendsto (r,s,0,0)).comp h).add (hk.mul ht)
  · simp_rw [fun n => square_shifted (hd n) (m n) (e n) (τ n) (k n)]
    rw [link, ← h₂]
    have he := (((tendsto_const_nhds (x := (4:ℝ))).mul hk).mul ht).mul
      ((((tendsto_const_nhds (x := (1:ℝ))).sub hk).add hh).pow 3)
    simpa only [Function.comp_def,mul_zero,zero_mul,add_zero] using
      (((ha.tendsto (r,s,0,0)).comp h).add he).sqrt

theorem jacobi_shift_limit {d m e τ k : ℕ → ℝ} {r s : ℝ} (hd : ∀ n, 0 < d n)
    (hd' : Tendsto d atTop atTop) (he : ∀ n, e n = 0 ∨ e n = 1)
    (ht : Tendsto (fun n => τ n / (d n)^2) atTop (𝓝 0))
    (hm : Tendsto (fun n => m n / d n) atTop (𝓝 r))
    (hk : Tendsto (fun n => k n / d n) atTop (𝓝 s)) :
    Tendsto (fun n => diagY (d n) (m n) (e n) (τ n) (k n) / (d n)^3) atTop (𝓝 (centre r s)) ∧
    Tendsto (fun n => Real.sqrt (up (d n) (k n-1)*downY (d n) (m n) (e n) (τ n) (k n)) /
      (d n)^3) atTop (𝓝 (link r s)) := by
  obtain ⟨hb,ha⟩ := moving_shift hd hd' he ht hm hk
  refine ⟨hb, ha.congr' (Eventually.of_forall (fun n => ?_))⟩
  have hn := hd n
  rw [Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq (by positivity)]

end PolynomialEigenfunctionZeros

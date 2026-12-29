module

public import PolynomialEigenfunctionZeros.Operator
public import PolynomialEigenfunctionZeros.Bands
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Tactic.FunProp

/-! Scaling of Jacobi entries along arbitrary moving sites. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros
open Filter Topology

def diagonalScale (r s h z : ℝ) :=
  centre r s + s*(4*z*r+12*z+h*(r+10*s-6)+h*(10*z-2*h))

def squareScale (r s h z : ℝ) :=
  8*s*(2*s-h+2*z)*(3+r+2*h+z-s)*(1-s+h)^3

theorem diagonal_scaled {d : ℝ} (hd : 0 < d) (m e k : ℝ) :
    diagY d m e 0 k / d^3 = diagonalScale (m/d) (k/d) d⁻¹ (e/d) := by
  unfold diagY beta up diagonalScale centre
  field_simp
  ring

theorem square_scaled {d : ℝ} (hd : 0 < d) (m e k : ℝ) :
    up d (k-1)*downY d m e 0 k / (d^3)^2 = squareScale (m/d) (k/d) d⁻¹ (e/d) := by
  unfold up downY squareScale
  field_simp
  ring

set_option maxHeartbeats 320000 in
theorem moving_entries {d m e k : ℕ → ℝ} {r s : ℝ} (hd : ∀ n, 0 < d n)
    (hd' : Tendsto d atTop atTop) (he : ∀ n, e n = 0 ∨ e n = 1)
    (hm : Tendsto (fun n => m n / d n) atTop (𝓝 r))
    (hk : Tendsto (fun n => k n / d n) atTop (𝓝 s)) :
    Tendsto (fun n => diagY (d n) (m n) (e n) 0 (k n) / (d n)^3) atTop (𝓝 (centre r s)) ∧
    Tendsto (fun n => Real.sqrt (up (d n) (k n-1)*downY (d n) (m n) (e n) 0 (k n) /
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
  · simp_rw [fun n => diagonal_scaled (hd n) (m n) (e n) (k n)]
    rw [← h₁]
    simpa only [Function.comp_def] using (hb.tendsto (r,s,0,0)).comp h
  · simp_rw [fun n => square_scaled (hd n) (m n) (e n) (k n)]
    rw [link, ← h₂]
    simpa only [Function.comp_def] using ((ha.tendsto (r,s,0,0)).comp h).sqrt

end PolynomialEigenfunctionZeros

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! Exact global extrema of the slowly varying Jacobi symbol. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros

def centre (r s : ℝ) := 4+(r^2-12)*s+(24+4*r)*s^2-8*s^3
def radicand (r s : ℝ) := 16*s^2*(1-s)^3*(3+r-s)
def link (r s : ℝ) := Real.sqrt (radicand r s)
def upper (r : ℝ) := r^2+4*r+8
def cubic (r : ℝ) := r^2*(9-r)/27
def lower (r : ℝ) := if r ≤ 6 then cubic r else 4
def minimizer (r : ℝ) := if r ≤ 6 then (6-r)*(r+3)/(15*r+54) else 0

theorem link_sq {r s : ℝ} (hr : 0 ≤ r) (hs : s ≤ 1) :
    link r s ^ 2 = radicand r s := by
  have : 0 ≤ 1-s := by linarith
  have : 0 ≤ 3+r-s := by linarith
  apply Real.sq_sqrt
  unfold radicand
  positivity

theorem link_pos {r s : ℝ} (hr : 0 ≤ r) (hs : 0 < s) (ht : s < 1) :
    0 < link r s := by
  have h₁ : 0 < 1-s := by linarith
  have h₂ : 0 < 3+r-s := by linarith
  unfold link radicand
  positivity

theorem upper_factor (r s : ℝ) :
    (centre r s-upper r)^2 - 4*radicand r s =
    (r+2)^2*(1-s)^2*((r+2)^2 + (8*r+32)*s) := by
  unfold centre upper radicand
  ring

theorem flat_factor (r s : ℝ) :
    (centre r s-4)^2 - 4*radicand r s = s^2*(r+2)^3*(r+8*s-6) := by
  unfold centre radicand
  ring

theorem cubic_factor (r s : ℝ) :
    729*((centre r s-cubic r)^2 - 4*radicand r s) =
    ((r-6)^2+24*r*s)*(r^2-3*r-18+(15*r+54)*s)^2 := by
  unfold centre cubic radicand
  ring

theorem centre_le_upper {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : s ≤ 1) :
    centre r s ≤ upper r := by
  have h : 0 ≤ 1-s := by linarith
  have hp : 0 ≤ 4*r+16-8*s := by linarith
  have hx : 0 ≤ (1-s)*((r+2)^2+s*(4*r+16-8*s)) := by positivity
  unfold centre upper
  linarith

theorem flat_le_centre {r s : ℝ} (hr : 4 ≤ r) (hs : 0 ≤ s) (ht : s ≤ 1) :
    4 ≤ centre r s := by
  have h : 0 ≤ r^2-12 := by nlinarith
  have hp : 0 ≤ 24+4*r-8*s := by linarith
  unfold centre
  linarith only [mul_nonneg h hs, mul_nonneg hp (sq_nonneg s)]

theorem cubic_le_centre {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : s ≤ 1) :
    cubic r ≤ centre r s := by
  rcases le_or_gt 4 r with h|h
  · apply le_trans _ (flat_le_centre h hs ht)
    unfold cubic
    linarith only [show 0 ≤ (r-6)^2*(r+3) by positivity]
  unfold cubic centre
  have hr₁ : 0 ≤ 4*r*s^2 := by positivity
  have hs₁ : 0 ≤ 8*(1-s)*s^2 := mul_nonneg (by linarith) (sq_nonneg _)
  rcases le_or_gt 3 r with h'|h'
  · have hv : 0 ≤ (4-r)*(20+5*r-r^2) :=
      mul_nonneg (by linarith) (by nlinarith)
    have hr₂ : 0 ≤ (r^2-9)*s := mul_nonneg (by nlinarith) hs
    linarith only [hv, hr₁, hr₂, hs₁, sq_nonneg (8*s-1), hs]
  have hv : 0 ≤ (3-r)*(18+6*r-r^2) :=
    mul_nonneg (by linarith) (by nlinarith)
  have hr₂ : 0 ≤ r^2*s := by positivity
  rcases le_or_gt s (1/2) with hu|hu
  · have hu' : 0 ≤ (4-8*s)*s^2 := mul_nonneg (by linarith) (sq_nonneg _)
    linarith only [hv, hr₁, hr₂, hu', sq_nonneg (10*s-3)]
  · have hu' : 0 ≤ (2*s-1)*(8*s-2) := mul_nonneg (by linarith) (by linarith)
    linarith only [hv, hr₁, hr₂, hs₁, hu']

private theorem sqrt_bound {x a : ℝ} (hx : 0 ≤ x) (h : 0 ≤ x^2-4*a^2) :
    2*a ≤ x := by nlinarith

theorem band_bounds {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : s ≤ 1) :
    lower r ≤ centre r s - 2*link r s ∧ centre r s + 2*link r s ≤ upper r := by
  constructor
  · rw [le_sub_comm]
    apply sqrt_bound
    · unfold lower
      split
      · exact sub_nonneg.mpr (cubic_le_centre hr hs ht)
      · exact sub_nonneg.mpr (flat_le_centre (by linarith) hs ht)
    rw [link_sq hr ht]
    unfold lower
    split
    · have h := cubic_factor r s
      have hp : 0 ≤ ((r-6)^2+24*r*s)*(r^2-3*r-18+(15*r+54)*s)^2 := by positivity
      linarith only [h, hp]
    · rw [flat_factor]
      have : 0 ≤ r+8*s-6 := by linarith
      positivity
  · rw [add_comm, ← le_sub_iff_add_le]
    apply sqrt_bound (sub_nonneg.mpr (centre_le_upper hr hs ht))
    rw [link_sq hr ht, sub_sq_comm, upper_factor]
    positivity

theorem upper_attained (r : ℝ) : centre r 1 + 2*link r 1 = upper r := by
  simp [centre, link, radicand, upper]
  ring

theorem minimizer_mem {r : ℝ} (hr : 0 ≤ r) : 0 ≤ minimizer r ∧ minimizer r < 1 := by
  unfold minimizer
  split
  · have h : 0 < 15*r+54 := by positivity
    constructor
    · exact div_nonneg (mul_nonneg (by linarith) (by positivity)) h.le
    · rw [div_lt_iff₀ h]
      nlinarith
  · norm_num

theorem minimizer_pos_iff {r : ℝ} (hr : 0 ≤ r) : 0 < minimizer r ↔ r < 6 := by
  unfold minimizer
  split
  · rw [lt_div_iff₀ (by positivity : 0 < 15*r+54), zero_mul,
        mul_pos_iff_of_pos_right (by positivity : 0 < r+3), sub_pos]
  · simp [not_lt.mpr (by linarith : 6 ≤ r)]

theorem lower_attained {r : ℝ} (hr : 0 ≤ r) :
    centre r (minimizer r) - 2*link r (minimizer r) = lower r := by
  by_cases h : r ≤ 6
  · have hm := minimizer_mem hr
    have h₀ : r^2-3*r-18+(15*r+54)*minimizer r = 0 := by
      rw [minimizer, ite_eq_left h]
      have hp : 0 < 15*r+54 := by positivity
      field_simp
      ring
    have hf := cubic_factor r (minimizer r)
    rw [h₀, ← link_sq hr hm.2.le] at hf
    have hx := cubic_le_centre hr hm.1 hm.2.le
    have ha : 0 ≤ link r (minimizer r) := Real.sqrt_nonneg _
    rw [lower, ite_eq_left h]
    nlinarith
  · simp [minimizer, lower, h, centre, link, radicand]

end PolynomialEigenfunctionZeros

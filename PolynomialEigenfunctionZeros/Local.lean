module

public import Mathlib.Algebra.Polynomial.Div
public import PolynomialEigenfunctionZeros.Operator
public import Mathlib.Tactic.LinearCombination

/-! Multiplicities via the indicial equation, without any division by the degree. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros
open Polynomial

private def step (k x : ℝ) (p : ℝ[X]) := C k * p + (X-C x)*derivative p

private theorem eval_step (k x : ℝ) (p : ℝ[X]) :
    eval x (step k x p) = k * eval x p := by simp [step]

private theorem step_deriv (k : ℕ) (x : ℝ) (p : ℝ[X]) :
    (X-C x) * derivative ((X-C x)^k*p) = (X-C x)^k * step k x p := by
  rw [derivative_mul, derivative_X_sub_C_pow]
  unfold step
  cases k with
  | zero => simp
  | succ k =>
    rw [Nat.succ_sub_one, pow_succ]
    ring

private theorem next_step (k n : ℕ) (x : ℝ) (f p : ℝ[X])
    (h : (X-C x)^n * f = (X-C x)^k*p) :
    (X-C x)^(n+1) * derivative f = (X-C x)^k * step ((k : ℝ)-n) x p := by
  have hd := congrArg (fun g => (X-C x)*derivative g) h
  change (X-C x)*derivative _ = (X-C x)*derivative _ at hd
  rw [step_deriv, step_deriv] at hd
  unfold step at hd ⊢
  rw [map_sub, pow_succ]
  linear_combination hd - C (n : ℝ) * h

set_option maxHeartbeats 1000000 in
theorem indicial {D m e t x μ : ℝ} {f : ℝ[X]} (hf : f ≠ 0) (hop : op D m e t f = C μ * f)
    (w a b : ℝ[X]) (ha : third X*w = (X-C x)^2*a)
    (hb : second (C D) (C m) X*w = (X-C x)*b) :
    let k : ℝ := rootMultiplicity x f
    k*((k-1)*(k-2)*eval x a + (k-1)*eval x b + first D m e t x*eval x w) = 0 := by
  let k := rootMultiplicity x f
  obtain ⟨g,hg,hne⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd f hf x
  have hgn : eval x g ≠ 0 := fun h => hne (dvd_iff_isRoot.mpr h)
  let z : ℝ[X] := X-C x
  let p := step k x g
  let q := step ((k : ℝ)-1) x p
  let r := step ((k : ℝ)-2) x q
  have hd : z*derivative f = z^k*p := by
    rw [hg]
    exact step_deriv _ _ _
  have hdd : z^2*derivative (derivative f) = z^k*q := by
    simpa only [Nat.cast_one] using next_step k 1 x (derivative f) p (by rw [pow_one]; exact hd)
  have hddd : z^3*derivative (derivative (derivative f)) = z^k*r := by
    simpa only [Nat.cast_ofNat] using next_step k 2 x (derivative (derivative f)) q hdd
  let c := first (C D) (C m) (C e) (C t) X
  have hcut : a*r + b*q + w*c*p + z*w*C D^3*X*g = z*w*C μ*g := by
    apply mul_left_cancel₀ (pow_ne_zero k (X_sub_C_ne_zero x))
    change z^k*_ = z^k*_
    change third X*w = z^2*a at ha
    change second (C D) (C m) X*w = z*b at hb
    unfold op at hop
    dsimp only [c]
    change f = z^k*g at hg
    linear_combination z*w*hop - z*derivative (derivative (derivative f))*ha -
      z*derivative (derivative f)*hb - a*hddd - b*hdd -
      w*first (C D) (C m) (C e) (C t) X*hd - z*w*(C D^3*X-C μ)*hg
  have hh := congrArg (eval x) hcut
  simp only [z, r, q, p, c, first, eval_step, eval_add, eval_mul, eval_sub, eval_X, eval_C,
    eval_ofNat, eval_pow, eval_neg, eval_one, sub_self, zero_mul, add_zero] at hh
  apply mul_right_cancel₀ hgn
  change ((k : ℝ)*_)*_ = _
  unfold first
  linarith only [hh]

theorem no_triple {D m e t x μ : ℝ} {f : ℝ[X]} (hf : f ≠ 0)
    (hop : op D m e t f = C μ*f) (hx : x ≠ 0) (hx4 : x ≠ 4) :
    rootMultiplicity x f ≤ 2 := by
  have h := indicial (x := x) hf hop ((X-C x)^2) (third X)
    ((X-C x)*second (C D) (C m) X) (by ring) (by ring)
  simp only [third, eval_pow, eval_sub, eval_X, eval_C, eval_mul, eval_neg, eval_ofNat, sub_self,
    zero_mul, mul_zero, add_zero, zero_pow (by decide : 2 ≠ 0)] at h
  by_contra! hh
  have hk : 2 < (rootMultiplicity x f : ℝ) := by exact_mod_cast hh
  have hk₀ : (rootMultiplicity x f : ℝ) ≠ 0 := by linarith
  have hk₁ : (rootMultiplicity x f : ℝ) - 1 ≠ 0 := by linarith
  have hk₂ : (rootMultiplicity x f : ℝ) - 2 ≠ 0 := by linarith
  exact (mul_ne_zero hk₀ (mul_ne_zero (mul_ne_zero hk₁ hk₂)
    (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hx))
      (pow_ne_zero _ (sub_ne_zero.mpr hx4))))) h

theorem eval_zero_ne {D m e t μ : ℝ} {f : ℝ[X]} (hf : f ≠ 0)
    (hop : op D m e t f = C μ*f) (hm : 0 ≤ m) : eval 0 f ≠ 0 := by
  have h := indicial (x := 0) hf hop 1 (-((X-4)^2))
    ((X-4)*(3*(C D-1)*X+4*C m+10))
    (by simp [third]) (by simp [second]; ring)
  intro hh
  have hk : 1 ≤ (rootMultiplicity 0 f : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt ((rootMultiplicity_pos hf).mpr hh)
  apply (downX_neg hm hk).ne
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_neg, eval_X, eval_C, eval_one, eval_ofNat] at h
  unfold first at h
  unfold downX
  linarith only [h]

theorem eval_four_ne {D m e t μ : ℝ} {f : ℝ[X]} (hf : f ≠ 0)
    (hop : op D m e t f = C μ*f) (hm : 0 ≤ m) (he : e = 0 ∨ e = 1) (ht : 0 ≤ t)
    (hd : f.natDegree ≤ D) : eval 4 f ≠ 0 := by
  have h := indicial (x := 4) hf hop 1 (-(X^2))
    (X*(3*(C D-1)*X+4*C m+10))
    (by rw [C_ofNat]; unfold third; ring) (by rw [C_ofNat]; unfold second; ring)
  intro hh
  have hk : 1 ≤ (rootMultiplicity 4 f : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt ((rootMultiplicity_pos hf).mpr hh)
  have hd' := natDegree_le_of_dvd (pow_rootMultiplicity_dvd f 4) hf
  rw [natDegree_pow, natDegree_X_sub_C, mul_one] at hd'
  have hkd : (rootMultiplicity 4 f : ℝ) ≤ D := (Nat.cast_le.mpr hd').trans hd
  have he' : 0 ≤ e := by rcases he with rfl|rfl <;> norm_num
  apply (downY_pos hm he' ht hk hkd).ne'
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_neg, eval_X, eval_C, eval_one, eval_ofNat] at h
  unfold first at h
  unfold downY
  rcases he with rfl|rfl <;> linarith only [h]

end PolynomialEigenfunctionZeros

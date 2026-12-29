module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! The two tridiagonal presentations of the deformed operator. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros
open Polynomial

def up (D k : ℝ) := (D - k) ^ 3

def beta (D m e k : ℝ) :=
  12*D^2 - 12*D*k + 6*D + m^2 + 4*m*k + m + 8*k^2 - 2*k + 2 + e*(12*D+4*m+10)

def downX (m k : ℝ) := -4*k*(m+2*k)*(m+2*k-1)

def downY (D m e t k : ℝ) := 8*k*(2*k-1+2*e)*(3*D+m+2+e-k) + 4*t*k

def diagY (D m e t k : ℝ) :=
  k*(beta D m e k+t) + 4*(k+1)*up D k - 4*k*up D (k-1)

theorem up_pos {D k : ℝ} (h : k < D) : 0 < up D k :=
  pow_pos (sub_pos.mpr h) _

theorem downX_neg {m k : ℝ} (hm : 0 ≤ m) (hk : 1 ≤ k) : downX m k < 0 := by
  unfold downX
  exact mul_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) (by linarith)) (by linarith))
    (by linarith)

theorem downY_pos {D m e t k : ℝ} (hm : 0 ≤ m) (he : 0 ≤ e) (ht : 0 ≤ t)
    (hk : 1 ≤ k) (h : k ≤ D) : 0 < downY D m e t k := by
  have h₁ : 0 < k := by linarith
  have h₂ : 0 < 2*k-1+2*e := by linarith
  have h₃ : 0 < 3*D+m+2+e-k := by linarith
  unfold downY
  positivity

theorem boundary (D m e t : ℝ) : up D D = 0 ∧ downX m 0 = 0 ∧ downY D m e t 0 = 0 := by
  simp [up, downX, downY]

def third {R : Type*} [CommRing R] (x : R) := -(x^2)*(x-4)^2

def second {R : Type*} [CommRing R] (D m x : R) :=
  x*(x-4)*(3*(D-1)*x + 4*m + 10)

def first {R : Type*} [CommRing R] (D m e t x : R) :=
  (-3*D^2 + 3*D - 1)*x^2 +
    (12*D^2 - 6*D + m^2 + 5*m + 8 + e*(12*D+4*m+10) + t)*x - 4*(m+1)*(m+2)

/-- The variable is X. In particular y is represented by the polynomial X - 4. -/
def op (D m e t : ℝ) (f : ℝ[X]) : ℝ[X] :=
  third X * derivative (derivative (derivative f)) +
  second (C D) (C m) X * derivative (derivative f) +
  first (C D) (C m) (C e) (C t) X * derivative f + C D^3*X*f

theorem op_add (D m e t : ℝ) (f g : ℝ[X]) :
    op D m e t (f + g) = op D m e t f + op D m e t g := by
  simp only [op, map_add]
  ring

theorem op_C_mul (D m e t c : ℝ) (f : ℝ[X]) :
    op D m e t (C c * f) = C c * op D m e t f := by
  simp only [op, derivative_C_mul]
  ring

private theorem dpow (p : ℝ[X]) (hp : derivative p = 1) (k : ℕ) :
    derivative (p^k) = C (k : ℝ) * p^(k-1) := by
  rw [derivative_pow, hp, mul_one]

private theorem dy : derivative (X - 4 : ℝ[X]) = 1 := by
  rw [map_sub, derivative_X, derivative_ofNat, sub_zero]

set_option maxHeartbeats 2000000 in
theorem op_X_pow (D m e t : ℝ) (k : ℕ) :
    op D m e t (X^k) =
    C (up D k)*X^(k+1) + C (k*(beta D m e k+t))*X^k + C (downX m k)*X^(k-1) := by
  simp only [op, dpow X derivative_X, derivative_C_mul]
  rcases k with _ | (_ | (_ | k)) <;>
    simp only [Nat.succ_sub_one, Nat.zero_sub, Nat.cast_succ, Nat.cast_zero, third, second, first, beta, up,
       downX, map_sub, map_mul, map_add, map_pow, map_neg, map_zero, map_one, C_ofNat] <;> ring

set_option maxHeartbeats 4000000 in
theorem op_y_pow (D m e t : ℝ) (he : e = 0 ∨ e = 1) (k : ℕ) :
    op D m e t ((X-4)^k) =
    C (up D k)*(X-4)^(k+1) + C (diagY D m e t k)*(X-4)^k +
    C (downY D m e t k)*(X-4)^(k-1) := by
  simp only [op, dpow _ dy, derivative_C_mul]
  rcases he with rfl | rfl <;> rcases k with _ | (_ | (_ | k)) <;>
    simp only [Nat.succ_sub_one, Nat.zero_sub, Nat.cast_succ, Nat.cast_zero, third, second, first, beta, up,
       downY, diagY, map_sub, map_mul, map_add, map_pow, map_zero, map_one, C_ofNat] <;>
    ring

end PolynomialEigenfunctionZeros

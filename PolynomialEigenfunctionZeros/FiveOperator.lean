module

public import PolynomialEigenfunctionZeros.RealZeros

/-! Tridiagonal forms of the five-parameter family. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros
open Polynomial

def fiveUp {R : Type*} [CommRing R] (D c d k : R) :=
  (D-k)*(D-k-1+c)*(D-k-1+d)

def fiveDownX (a b k : ℝ) := -16*k*(k-1+a)*(k-1+b)

def fiveDownY (D a b c d T k : ℝ) :=
  4*k*(T + 4*(k-1)*(3*D+c+d-2+a+b-k))

def fiveDiagX (D a b c d T k : ℝ) :=
  k*(8*(k-1)*(k-2) + (4*(1+a+b)-4*(3*D-5+c+d))*(k-1) -
     4*(fiveUp D c d 1-fiveUp D c d 0)+T+4*a*b)

def fiveDiagY (D a b c d T k : ℝ) :=
  fiveDiagX D a b c d T k + 4*(k+1)*fiveUp D c d k - 4*k*fiveUp D c d (k-1)

theorem fiveUp_pos {D c d k : ℝ} (hc : 0 < c) (hd : 0 < d) (h : k + 1 ≤ D) :
    0 < fiveUp D c d k :=
  mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)

theorem fiveDownX_neg {a b k : ℝ} (ha : 0 < a) (hb : 0 < b) (hk : 1 ≤ k) :
    fiveDownX a b k < 0 :=
  mul_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) (by linarith)) (by linarith))
    (by linarith)

theorem fiveDownY_pos {D a b c d T k : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (ht : 0 < T) (hk : 1 ≤ k) (h : k ≤ D) : 0 < fiveDownY D a b c d T k := by
  have h₁ : 0 < k := by linarith
  have h₂ : 0 ≤ k-1 := by linarith
  have h₃ : 0 < 3*D+c+d-2+a+b-k := by linarith
  unfold fiveDownY
  positivity

def fiveSecond {R : Type*} [CommRing R] (D a b c d x : R) :=
  x*(x-4)*((3*D-5+c+d)*x+4*(1+a+b))

def fiveFirst {R : Type*} [CommRing R] (D a b c d T x : R) :=
  (fiveUp D c d 1-fiveUp D c d 0)*(x*(x-4))+(T+4*a*b)*x-16*a*b

def fiveOp (D a b c d T : ℝ) (f : ℝ[X]) : ℝ[X] :=
  third X * derivative (derivative (derivative f)) +
  fiveSecond (C D) (C a) (C b) (C c) (C d) X * derivative (derivative f) +
  fiveFirst (C D) (C a) (C b) (C c) (C d) (C T) X * derivative f +
  C (fiveUp D c d 0)*X*f

theorem fiveOp_add (D a b c d T : ℝ) (f g : ℝ[X]) :
    fiveOp D a b c d T (f + g) = fiveOp D a b c d T f + fiveOp D a b c d T g := by
  simp only [fiveOp, map_add]
  ring

theorem fiveOp_C_mul (D a b c d T r : ℝ) (f : ℝ[X]) :
    fiveOp D a b c d T (C r * f) = C r * fiveOp D a b c d T f := by
  simp only [fiveOp, derivative_C_mul]
  ring

private theorem dpow (p : ℝ[X]) (hp : derivative p = 1) (k : ℕ) :
    derivative (p^k) = C (k : ℝ) * p^(k-1) := by
  rw [derivative_pow, hp, mul_one]

private theorem dy : derivative (X - 4 : ℝ[X]) = 1 := by
  rw [map_sub, derivative_X, derivative_ofNat, sub_zero]

set_option maxHeartbeats 6500000 in
theorem fiveOp_X_pow (D a b c d T : ℝ) (k : ℕ) :
    fiveOp D a b c d T (X^k) =
    C (fiveUp D c d k)*X^(k+1) + C (fiveDiagX D a b c d T k)*X^k + C (fiveDownX a b k)*X^(k-1) := by
  simp only [fiveOp, dpow X derivative_X, derivative_C_mul]
  rcases k with _ | (_ | (_ | k)) <;>
    simp only [Nat.succ_sub_one, Nat.zero_sub, Nat.cast_succ, Nat.cast_zero, third, fiveSecond, fiveFirst, fiveDiagX, fiveUp,
       fiveDownX, map_sub, map_mul, map_add, map_neg, map_zero, map_one, C_ofNat] <;> ring

set_option maxHeartbeats 8000000 in
theorem fiveOp_y_pow (D a b c d T : ℝ) (k : ℕ) :
    fiveOp D a b c d T ((X-4)^k) =
    C (fiveUp D c d k)*(X-4)^(k+1) + C (fiveDiagY D a b c d T k)*(X-4)^k +
    C (fiveDownY D a b c d T k)*(X-4)^(k-1) := by
  simp only [fiveOp, dpow _ dy, derivative_C_mul]
  rcases k with _ | (_ | (_ | k)) <;>
    simp only [Nat.succ_sub_one, Nat.zero_sub, Nat.cast_succ, Nat.cast_zero, third, fiveSecond, fiveFirst, fiveDiagX, fiveUp,
       fiveDownY, fiveDiagY, map_sub, map_mul, map_add, map_zero, map_one, C_ofNat] <;>
    ring

end PolynomialEigenfunctionZeros

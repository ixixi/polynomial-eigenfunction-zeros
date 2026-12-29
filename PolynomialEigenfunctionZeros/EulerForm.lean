module

public import PolynomialEigenfunctionZeros.Operator
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Analysis.Convex.Hull

/-! The Euler factorization and the two extreme coefficient polynomials. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros
open Polynomial

def euler (f : ℝ[X]) := X * derivative f

def eulerShift (a : ℝ) (f : ℝ[X]) := euler f + C a * f

def eulerComplement (d : ℝ) (f : ℝ[X]) := C d * f - euler f

def betaEuler (d m e : ℝ) (f : ℝ[X]) :=
  C (beta d m e 0) * f + C (-12*d+4*m-2) * euler f + 8 * euler (euler f)

def eulerDescent (m : ℝ) (f : ℝ[X]) :=
  euler (eulerShift (m/2) (eulerShift ((m-1)/2) f))

theorem euler_pow (k : ℕ) : euler (X^k) = C (k:ℝ) * X^k := by
  cases k with
  | zero => simp [euler]
  | succ k => rw [euler, derivative_X_pow, Nat.succ_sub_one, pow_succ]; ring

theorem betaEuler_pow (d m e : ℝ) (k : ℕ) : betaEuler d m e (X^k) = C (beta d m e k) * X^k := by
  have h (c : ℝ) (q : ℝ[X]) : euler (C c * q) = C c * euler q := by
    rw [euler,derivative_C_mul,euler]; ring
  simp only [betaEuler,euler_pow,h,beta,map_add,map_sub,map_mul,map_pow,map_neg,map_zero,C_ofNat]
  ring

theorem euler_dvd (m : ℝ) (f : ℝ[X]) : X ∣ eulerDescent m f :=
  ⟨_, rfl⟩

theorem euler_drops_constants (m c : ℝ) : eulerDescent m (C c) = 0 := by
  simp [eulerDescent,eulerShift,euler,derivative_mul]

set_option maxHeartbeats 1400000 in
theorem euler_factorization (d m e t : ℝ) (f : ℝ[X]) :
    X * op d m e t f =
      X^2 * eulerComplement d (eulerComplement d (eulerComplement d f)) +
      X * euler (betaEuler d m e f + C t * f) - 16 * eulerDescent m f := by
  have h (x : ℝ) : C (x / 2) = C x * C (2:ℝ)⁻¹ := by rw [div_eq_mul_inv, map_mul]
  have hi : (2:ℝ[X]) * C (2:ℝ)⁻¹ = 1 := by
    rw [← C_ofNat (R := ℝ) 2, ← map_mul]; norm_num
  simp only [op,third,second,first,eulerDescent,eulerComplement,betaEuler,eulerShift,euler,
    map_add,map_sub,derivative_mul,derivative_X,derivative_C,derivative_one,derivative_ofNat, map_zero]
  simp only [beta,h,map_add,map_sub,map_mul,
    map_neg,map_pow,map_zero,map_one,C_ofNat]
  linear_combination (norm := ring)
    (4*C m^2*X*derivative f*(2*C (2:ℝ)⁻¹+1)
      -4*C m*X*derivative f*(2*C (2:ℝ)⁻¹+1)
      +16*C m*X*(derivative f+X*derivative (derivative f))
      -8*X*(derivative f+X*derivative (derivative f))) * hi

theorem opposite_coefficients {D : ℕ} (hd : 0 < D) :
    (C (D:ℝ)^3 * X).leadingCoeff = (D:ℝ)^3 ∧
    (third (X : ℝ[X])).leadingCoeff = -1 ∧
    (C (D:ℝ)^3 * X).leadingCoeff * (third (X : ℝ[X])).leadingCoeff < 0 := by
  have h : (third (X : ℝ[X])).leadingCoeff = -1 := by
    unfold third
    rw [leadingCoeff_mul,leadingCoeff_neg,leadingCoeff_pow,leadingCoeff_pow,
        ← C_ofNat (R := ℝ) 4,leadingCoeff_X_sub_C,leadingCoeff_X]
    norm_num
  have hz : (C (D:ℝ)^3 * X).leadingCoeff = (D:ℝ)^3 := by
    rw [leadingCoeff_mul,leadingCoeff_pow,leadingCoeff_C,leadingCoeff_X,mul_one]
  exact ⟨hz,h,by rw [hz,h,mul_neg_one]; exact neg_neg_of_pos (by positivity)⟩

theorem comparisonInterval (D : ℕ) (h : 3 ≤ D) :
    min D 3 = 3 ∧ convexHull ℝ {x : ℝ | third x = 0} = Set.Icc 0 4 := by
  have hA : {x : ℝ | third x = 0} = {0, 4} := by
    ext x
    simp [third, sub_eq_zero]
  rw [hA, convexHull_pair, segment_eq_Icc (by norm_num : (0 : ℝ) ≤ 4)]
  exact ⟨min_eq_right h, rfl⟩

end PolynomialEigenfunctionZeros

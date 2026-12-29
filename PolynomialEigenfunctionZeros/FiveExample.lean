module

public import PolynomialEigenfunctionZeros.FiveSharp

/-! The one-zero example and the deformation threshold. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros
open Polynomial

theorem one_zero_formula (a b T r : ℝ) :
    fiveOp 1 a b 1 1 T (X-C r) =
      C (T+4+4*a*b-r)*X-C (16*a*b) := by
  apply Polynomial.funext
  intro x
  simp only [fiveOp,derivative_X_sub_C,derivative_one,derivative_zero,mul_zero,zero_add,
    fiveFirst,fiveUp,eval_mul,eval_add,eval_sub,eval_X,eval_C,eval_one,eval_zero,eval_ofNat]
  ring

def oneZeroQuadratic (a b T x : ℝ) := x^2-(T+4+4*a*b)*x+16*a*b

theorem one_zero_threshold (a b T : ℝ) : oneZeroQuadratic a b T 4 = -(4*T) := by
  unfold oneZeroQuadratic
  ring

theorem one_zero_eigenvalue (a b T r μ : ℝ) :
    fiveOp 1 a b 1 1 T (X-C r) = C μ*(X-C r) ↔
      (∀ x, oneZeroQuadratic a b T x = (x-μ)*(x-r)) := by
  rw [one_zero_formula]
  unfold oneZeroQuadratic
  constructor
  · intro h x
    have h₀ := congrArg (eval x) h
    simp only [eval_sub,eval_mul,eval_C,eval_X] at h₀
    linarith only [h₀]
  · intro h
    apply Polynomial.funext
    intro x
    simp only [eval_sub,eval_mul,eval_C,eval_X]
    linarith only [h x]

end PolynomialEigenfunctionZeros

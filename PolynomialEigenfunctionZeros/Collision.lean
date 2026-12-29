module

public import PolynomialEigenfunctionZeros.Operator
public import Mathlib.Tactic.LinearCombination

/-! Excluding collisions inside the positive half-line in the X coordinate. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros
open Polynomial

def rootProduct : List ℝ → ℝ[X]
  | [] => 1
  | a :: l => (X-C a)*rootProduct l

def laguerre (n : ℝ) (p : ℝ[X]) (x : ℝ) : ℝ :=
  (n-1)*(eval x (derivative p))^2 - n*eval x p * eval x (derivative (derivative p))

theorem laguerre_step (n a x : ℝ) (g : ℝ[X]) :
    n * laguerre (n+1) ((X-C a)*g) x =
    (n*eval x g - (x-a)*eval x (derivative g))^2 + (n+1)*(x-a)^2*laguerre n g x := by
  simp only [laguerre, derivative_mul, derivative_X_sub_C, one_mul, derivative_add, eval_add,
    eval_mul, eval_sub, eval_X, eval_C]
  ring

theorem laguerre_nonneg (l : List ℝ) (x : ℝ) :
    0 ≤ laguerre l.length (rootProduct l) x := by
  induction l with
  | nil => simp [laguerre, rootProduct]
  | cons a l ih =>
    rcases l with _ | ⟨b,l⟩
    · simp [laguerre, rootProduct]
    · let n : ℝ := (b::l).length
      have hn : 0 < n := by simp [n]; positivity
      rw [List.length_cons, Nat.cast_add, Nat.cast_one, rootProduct]
      apply nonneg_of_mul_nonneg_right _ hn
      rw [laguerre_step]
      exact add_nonneg (sq_nonneg _) (mul_nonneg (by positivity) ih)

def thirdDx (x : ℝ) := -2*x*(x-4)*(2*x-4)
def secondDx (D m x : ℝ) :=
  (2*x-4)*(3*(D-1)*x+4*m+10) + 3*(D-1)*x*(x-4)

def obstruction (D m e t x : ℝ) :=
  let f := 3*(D-1)*x+4*m+10
  D*f^2-3*(D-2)*(2*x-4)*f + 3*(D-2)*(3*(D-1)*x*(x-4)+first D m e t x)

theorem obstruction_expansion (v m e t x : ℝ) :
    obstruction (v+3) m e t x =
    (15*v+33)*x^2 +
    (36*v^3+294*v^2+732*v+594+(24*v^2+111*v+135)*m+3*(v+1)*m^2+
      e*(36*v^2+174*v+138+12*(v+1)*m))*x +
    (4*v+36)*m^2+(92*v+252)*m+196*v+396+3*(v+1)*t*x := by
  unfold obstruction first
  ring

theorem obstruction_pos {D m e t x : ℝ} (hD : 3 ≤ D) (hm : 0 ≤ m) (he : 0 ≤ e)
    (ht : 0 ≤ t) (hx : 0 < x) : 0 < obstruction D m e t x := by
  have hv : 0 ≤ D-3 := by linarith
  rw [← sub_add_cancel D 3, obstruction_expansion]
  positivity

theorem obstruction_identity (D m e t x : ℝ) :
    third x*obstruction D m e t x =
    -(D*second D m x^2)-3*(D-2)*thirdDx x*second D m x+
    3*(D-2)*third x*(secondDx D m x + first D m e t x) := by
  unfold third obstruction second thirdDx secondDx
  ring

private theorem jet_identity (n A B A' T h p q : ℝ)
    (h₀ : 3*A*p+B*h = 0) (h₁ : 6*A*q + 3*(A'+B)*p + T*h = 0) :
    18*A^2*((n-1)*p^2 - n*h*q) =
    (-((n+2)*B^2) - 3*n*A'*B + 3*n*A*T)*h^2 := by
  linear_combination (2*(n-1)*(3*A*p-B*h)+3*n*(A'+B)*h)*h₀ - 3*n*A*h*h₁

set_option maxHeartbeats 1200000 in
theorem double_jets {D m e t x μ : ℝ} {g : ℝ[X]}
    (h : op D m e t ((X-C x)^2*g) = C μ*((X-C x)^2*g)) :
    3*third x*eval x (derivative g) + second D m x*eval x g = 0 ∧
    6*third x*eval x (derivative (derivative g)) +
    3*(thirdDx x+second D m x)*eval x (derivative g) +
    (secondDx D m x+first D m e t x)*eval x g = 0 := by
  have h₀ := congrArg (eval x) h
  have h₁ := congrArg (fun f => eval x (derivative f)) h
  simp only [op, third, second, first, sq, derivative_mul,
    derivative_add, derivative_neg, map_sub, derivative_C, derivative_X, derivative_ofNat,
    derivative_one, derivative_zero, zero_mul, mul_zero, one_mul, mul_one, eval_add, eval_sub,
    eval_mul, eval_X, eval_C, eval_one, eval_zero, eval_ofNat, eval_neg, sub_self, add_zero,
    zero_add] at h₀ h₁
  constructor
  · unfold third second
    linarith only [h₀]
  · unfold third second thirdDx secondDx first
    linarith only [h₁]

theorem no_double {m e t x μ : ℝ} (hm : 0 ≤ m) (he : 0 ≤ e)
    (ht : 0 ≤ t) (hx : 0 < x) (hx4 : x ≠ 4) (l : List ℝ)
    (hg : eval x (rootProduct l) ≠ 0) :
    let f := (X-C x)^2*rootProduct l
    op (l.length+2) m e t f ≠ C μ*f := by
  intro f hf
  obtain ⟨h₀,h₁⟩ := double_jets hf
  rcases l with _ | ⟨b,l⟩
  · have hb : second 2 m x ≠ 0 := by
      unfold second
      exact mul_ne_zero (mul_ne_zero hx.ne' (sub_ne_zero.mpr hx4))
        (by have : 0 < 3*((2 : ℝ)-1)*x+4*m+10 := by linarith
            exact this.ne')
    simp [rootProduct, hb] at h₀
  · let n : ℝ := (b::l).length
    have hn : 1 ≤ n := by simp [n]
    have hident := jet_identity n _ _ _ _ _ _ _ h₀ h₁
    have heq : 18*(third x)^2 * laguerre n (rootProduct (b::l)) x =
        third x * obstruction (n+2) m e t x * (eval x (rootProduct (b::l)))^2 := by
      rw [obstruction_identity, show n+2-2=n by ring]
      exact hident
    have hnneg : 0 ≤ 18*(third x)^2 * laguerre n (rootProduct (b::l)) x :=
      mul_nonneg (by positivity) (laguerre_nonneg _ _)
    have ha : third x < 0 := by
      unfold third
      exact mul_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_pos hx))
        (sq_pos_of_ne_zero (sub_ne_zero.mpr hx4))
    have hneg := mul_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos ha (obstruction_pos (by linarith : 3 ≤ n+2) hm he ht hx))
      (sq_pos_of_ne_zero hg)
    exact hneg.not_ge (heq ▸ hnneg)

end PolynomialEigenfunctionZeros

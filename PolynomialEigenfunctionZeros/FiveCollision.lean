module

public import PolynomialEigenfunctionZeros.FiveFinite

/-! A positive obstruction valid even for the empty list of residual zeros. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros
open Polynomial

def fiveSecondDx (D A B G H x : ℝ) :=
  (2*x-4)*((3*D-5+G+H)*x+4*(1+A+B)) + (3*D-5+G+H)*x*(x-4)

def fiveW (n a b : ℝ) :=
  n*((a-b)^2+a*b+5*a+5*b+4) + 2*(1+a+b)^2

def fiveObstruction (n A B G H T x : ℝ) :=
  16*fiveW n A B +
  (36*n^3 + (84+24*(A+B+G+H))*n^2 +
    n*(3*T+12*(A*B+G*H)+8*(A+B)*(G+H)+32*(A+B+G+H)+56) +
    16*(1+A+B)*(1+G+H))*x + fiveW n G H*x^2

theorem fiveObstruction_pos {n A B G H T x : ℝ} (hn : 0 ≤ n)
    (hA : 0 < A) (hB : 0 < B) (hG : 0 < G) (hH : 0 < H) (hT : 0 < T) (hx : 0 < x) :
    0 < fiveObstruction n A B G H T x := by
  unfold fiveObstruction fiveW
  positivity

set_option maxHeartbeats 4000000 in
theorem fiveObstruction_identity (n A B G H T x : ℝ) :
    third x*fiveObstruction n A B G H T x =
    -((n+2)*fiveSecond (n+2) A B G H x^2) -
      3*n*thirdDx x*fiveSecond (n+2) A B G H x +
      3*n*third x*(fiveSecondDx (n+2) A B G H x + fiveFirst (n+2) A B G H T x) := by
  unfold third thirdDx fiveSecond fiveSecondDx fiveFirst fiveUp fiveObstruction fiveW
  ring

private theorem jet_identity (n A B A' T h p q : ℝ)
    (h₀ : 3*A*p+B*h = 0) (h₁ : 6*A*q + 3*(A'+B)*p + T*h = 0) :
    18*A^2*((n-1)*p^2 - n*h*q) =
    (-((n+2)*B^2) - 3*n*A'*B + 3*n*A*T)*h^2 := by
  linear_combination (2*(n-1)*(3*A*p-B*h)+3*n*(A'+B)*h)*h₀ - 3*n*A*h*h₁

set_option maxHeartbeats 4000000 in
theorem fiveDouble_jets {D A B G H T x μ : ℝ} {g : ℝ[X]}
    (h : fiveOp D A B G H T ((X-C x)^2*g) = C μ*((X-C x)^2*g)) :
    3*third x*eval x (derivative g) + fiveSecond D A B G H x*eval x g = 0 ∧
    6*third x*eval x (derivative (derivative g)) +
    3*(thirdDx x+fiveSecond D A B G H x)*eval x (derivative g) +
    (fiveSecondDx D A B G H x+fiveFirst D A B G H T x)*eval x g = 0 := by
  have h₀ := congrArg (eval x) h
  have h₁ := congrArg (fun f => eval x (derivative f)) h
  simp only [fiveOp, third, fiveSecond, fiveFirst, fiveUp, sq, derivative_mul,
    derivative_add, derivative_neg, map_sub, derivative_C, derivative_X, derivative_ofNat,
    derivative_one, derivative_zero, zero_mul, mul_zero, one_mul, mul_one, eval_add, eval_sub,
    eval_mul, eval_X, eval_C, eval_one, eval_zero, eval_ofNat, eval_neg, sub_self, add_zero,
    zero_add] at h₀ h₁
  constructor
  · unfold third fiveSecond
    linarith only [h₀]
  · unfold third fiveSecond thirdDx fiveSecondDx fiveFirst fiveUp
    linarith only [h₁]

theorem fiveNo_double {A B G H T x μ : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hG : 0 < G) (hH : 0 < H) (hT : 0 < T)
    (hx : 0 < x) (hx4 : x ≠ 4) (l : List ℝ)
    (hg : eval x (rootProduct l) ≠ 0) :
    let f := (X-C x)^2*rootProduct l
    fiveOp (l.length+2) A B G H T f ≠ C μ*f := by
  intro f hf
  obtain ⟨h₀,h₁⟩ := fiveDouble_jets hf
  let n : ℝ := l.length
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hident := jet_identity n _ _ _ _ _ _ _ h₀ h₁
  have heq : 18*(third x)^2 * laguerre n (rootProduct l) x =
      third x * fiveObstruction n A B G H T x * (eval x (rootProduct l))^2 := by
    rw [fiveObstruction_identity]
    exact hident
  have hnneg : 0 ≤ 18*(third x)^2 * laguerre n (rootProduct l) x :=
    mul_nonneg (by positivity) (laguerre_nonneg _ _)
  have ha : third x < 0 := by
    unfold third
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_pos hx))
      (sq_pos_of_ne_zero (sub_ne_zero.mpr hx4))
  have hneg := mul_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos ha (fiveObstruction_pos hn hA hB hG hH hT hx)) (sq_pos_of_ne_zero hg)
  exact hneg.not_ge (heq ▸ hnneg)

theorem fiveNo_collision {D : ℕ} {A B G H T x μ : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hG : 0 < G) (hH : 0 < H) (hT : 0 < T)
    (hx : 0 < x) (hx4 : x ≠ 4) (l : List ℝ) (hg : eval x (rootProduct l) ≠ 0) :
    let f := (X-C x)^2*rootProduct l
    f.natDegree = D → fiveOp D A B G H T f ≠ C μ*f := by
  intro f hd hf
  unfold f at hd
  rw [natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero _)) (rootProduct_monic l).ne_zero,
    natDegree_pow, natDegree_X_sub_C, mul_one, rootProduct_degree, add_comm] at hd
  rw [← hd, Nat.cast_add, Nat.cast_ofNat] at hf
  exact fiveNo_double hA hB hG hH hT hx hx4 l hg hf

end PolynomialEigenfunctionZeros

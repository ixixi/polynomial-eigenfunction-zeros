module

public import PolynomialEigenfunctionZeros.FiveCollision

/-! A local test for a third-order equation with arbitrary polynomial coefficients. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros
open Polynomial

/-- Sum over pairs of distinct positions, counting repeated values separately. -/
def distancePairs : List ℝ → ℝ
  | [] => 0
  | v :: vs => (vs.map (fun w => (v - w)^2)).sum + distancePairs vs

theorem distancePairs_nonneg (vs : List ℝ) : 0 ≤ distancePairs vs := by
  induction vs with
  | nil => simp [distancePairs]
  | cons v vs ih =>
    refine add_nonneg (List.sum_nonneg ?_) ih
    intro y hy
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hy
    exact sq_nonneg _

private theorem distance_row (v : ℝ) (vs : List ℝ) :
    (vs.map (fun w => (v - w)^2)).sum =
      vs.length*v^2 - 2*v*vs.sum + (vs.map (· ^ 2)).sum := by
  induction vs with
  | nil => simp
  | cons w vs ih =>
    simp only [List.map_cons,List.sum_cons,ih,List.length_cons,Nat.cast_add,Nat.cast_one]
    ring

theorem distancePairs_eq (vs : List ℝ) : distancePairs vs =
    vs.length*(vs.map (· ^ 2)).sum - vs.sum^2 := by
  induction vs with
  | nil => simp [distancePairs]
  | cons w vs ih =>
    simp only [distancePairs,distance_row,ih,List.map_cons,List.sum_cons,
      List.length_cons,Nat.cast_add,Nat.cast_one]
    ring

private theorem reciprocal_jets (l : List ℝ) (x : ℝ) (hg : eval x (rootProduct l) ≠ 0) :
    let g := rootProduct l
    let vs := l.map (fun u => (x-u)⁻¹)
    eval x (derivative g) = eval x g * vs.sum ∧
    eval x (derivative (derivative g)) =
      eval x g * (vs.sum^2 - (vs.map (· ^ 2)).sum) := by
  induction l with
  | nil => simp [rootProduct]
  | cons a l ih =>
    simp only [rootProduct,eval_mul,eval_sub,eval_X,eval_C,mul_ne_zero_iff] at hg
    obtain ⟨h₁,h₂⟩ := ih hg.2
    let g := rootProduct l
    let vs := l.map (fun u => (x-u)⁻¹)
    have hx := mul_inv_cancel₀ hg.1
    simp only [rootProduct,derivative_mul,derivative_add,derivative_X_sub_C,one_mul,
      eval_add,eval_mul,eval_sub,eval_X,eval_C,List.map_cons,List.sum_cons,h₁,h₂]
    constructor
    · linear_combination -eval x g * hx
    · linear_combination -2*eval x g*vs.sum * hx

private theorem rootProduct_multiset (l : List ℝ) :
    rootProduct l = ((l : Multiset ℝ).map (X-C ·)).prod := by
  induction l with
  | nil => simp [rootProduct]
  | cons a l ih => simp [rootProduct,ih]

/-- The normalized Laguerre expression is exactly the sum of squared
differences of reciprocal distances for any nonzero leading coefficient. -/
theorem laguerre_squares {g : ℝ[X]} (hg : g.Splits) {x : ℝ} (hx : eval x g ≠ 0) :
    laguerre g.natDegree g x / (eval x g)^2 =
      distancePairs (g.roots.toList.map (fun u => (x-u)⁻¹)) := by
  let l := g.roots.toList
  let c := g.leadingCoeff
  have hp : g = C c * rootProduct l := by
    rw [rootProduct_multiset]
    unfold l c
    rw [Multiset.coe_toList]
    exact hg.eq_prod_roots
  have hl : l.length = g.natDegree :=
    (Multiset.length_toList _).trans (splits_iff_card_roots.mp hg)
  apply (div_eq_iff (pow_ne_zero 2 hx)).mpr
  have hn : eval x (rootProduct l) ≠ 0 := by
    rw [hp,eval_mul] at hx
    exact (mul_ne_zero_iff.mp hx).2
  obtain ⟨h₁,h₂⟩ := reciprocal_jets l x hn
  change _ = distancePairs (l.map _) * _
  rw [← hl,hp,distancePairs_eq,List.length_map]
  simp only [laguerre,derivative_C_mul,eval_mul,eval_C,h₁,h₂]
  ring

set_option maxHeartbeats 1500000 in
theorem double_root_criterion_splits (A B Q V : ℝ[X]) (x : ℝ) (g₀ : ℝ[X])
    (hs : g₀.Splits) (hg : eval x g₀ ≠ 0) :
    let f := (X-C x)^2*g₀
    let n : ℝ := g₀.natDegree
    A*derivative (derivative (derivative f)) + B*derivative (derivative f) +
      Q*derivative f + V*f = 0 →
    0 ≤ -((n+2)*(eval x B)^2) - 3*n*eval x (derivative A)*eval x B +
      3*n*eval x A*(eval x (derivative B)+eval x Q) := by
  intro f n h
  have h₀ := congrArg (eval x) h
  have h₁ := congrArg (fun p => eval x (derivative p)) h
  simp only [f,sq,derivative_mul,derivative_add,derivative_X_sub_C,
    derivative_one,derivative_zero,zero_mul,mul_zero,one_mul,mul_one,eval_add,
    eval_mul,eval_X,eval_C,eval_one,eval_zero,eval_sub,sub_self,add_zero,zero_add] at h₀ h₁
  let a := eval x A
  let b := eval x B
  let c := eval x (derivative A)
  let d := eval x (derivative B)+eval x Q
  let g := eval x g₀
  let p := eval x (derivative g₀)
  let q := eval x (derivative (derivative g₀))
  have h₂ : 3*a*p+b*g = 0 := by
    unfold a b p g
    linarith only [h₀]
  have h₃ : 6*a*q + 3*(c+b)*p + d*g = 0 := by
    unfold a b c d p q g
    linarith only [h₁]
  have he : (-((n+2)*b^2) - 3*n*c*b + 3*n*a*d)*g^2 =
      18*a^2*((n-1)*p^2 - n*g*q) := by
    linear_combination -(2*(n-1)*(3*a*p-b*g)+3*n*(c+b)*g)*h₂ + 3*n*a*g*h₃
  apply nonneg_of_mul_nonneg_left _ (sq_pos_of_ne_zero hg)
  rw [he]
  have h := (div_eq_iff (pow_ne_zero 2 hg)).mp (laguerre_squares hs hg)
  have hnn : 0 ≤ laguerre g₀.natDegree g₀ x := by
    rw [h]
    exact mul_nonneg (distancePairs_nonneg _) (sq_nonneg _)
  exact mul_nonneg (by positivity) hnn

theorem double_root_criterion (A B Q V : ℝ[X]) (x : ℝ) (l : List ℝ)
    (hg : eval x (rootProduct l) ≠ 0) :
    let f := (X-C x)^2*rootProduct l
    let n : ℝ := l.length
    A*derivative (derivative (derivative f)) + B*derivative (derivative f) +
      Q*derivative f + V*f = 0 →
    0 ≤ -((n+2)*(eval x B)^2) - 3*n*eval x (derivative A)*eval x B +
      3*n*eval x A*(eval x (derivative B)+eval x Q) := by
  have hs : (rootProduct l).Splits := by
    clear hg
    induction l with
    | nil => simp [rootProduct]
    | cons a l ih => exact (Splits.X_sub_C _).mul ih
  simpa only [rootProduct_degree] using double_root_criterion_splits A B Q V x (rootProduct l) hs hg

end PolynomialEigenfunctionZeros

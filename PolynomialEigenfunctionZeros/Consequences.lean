module

public import PolynomialEigenfunctionZeros.Collision
public import PolynomialEigenfunctionZeros.Positive
public import PolynomialEigenfunctionZeros.Scaling

/-! Statements in terms of the original polynomial space and actual Jacobi entries. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros
open Polynomial Filter Topology

theorem preserves_degree_bound {D : ℕ} {f : ℝ[X]} (hd : f.natDegree ≤ D) (m e t : ℝ) :
    (op D m e t f).natDegree ≤ D := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [f.as_sum_range_C_mul_X_pow' (show f.natDegree < D+1 by omega), op_sum, finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro i hi
  have hi' := Finset.mem_range.mp hi
  rw [op_C_mul, op_X_pow]
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, show N ≠ i by omega,
    show N ≠ i-1 by omega, ite_false, mul_zero, add_zero]
  by_cases h : N=i+1
  · rw [show i=D by omega, (boundary D m e t).1, zero_mul, mul_zero]
  · rw [ite_eq_right h, mul_zero, mul_zero]

theorem rootProduct_monic (l : List ℝ) : (rootProduct l).Monic := by
  induction l with
  | nil => simp [rootProduct]
  | cons a l ih => exact (monic_X_sub_C a).mul ih

theorem rootProduct_degree (l : List ℝ) : (rootProduct l).natDegree = l.length := by
  induction l with
  | nil => simp [rootProduct]
  | cons a l ih =>
    rw [rootProduct, natDegree_mul (X_sub_C_ne_zero _) (rootProduct_monic l).ne_zero,
      natDegree_X_sub_C, ih, List.length_cons, add_comm]

theorem no_collision {D : ℕ} {m e t x μ : ℝ} (hm : 0 ≤ m) (he : 0 ≤ e) (ht : 0 ≤ t)
    (hx : 0 < x) (hx4 : x ≠ 4) (l : List ℝ) (hg : eval x (rootProduct l) ≠ 0) :
    let f := (X-C x)^2*rootProduct l
    op D m e t f ≠ C μ*f := by
  intro f hf
  have hf₀ : f ≠ 0 := mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)) (rootProduct_monic l).ne_zero
  have hd := eigen_degree hf₀ hf
  unfold f at hd
  rw [natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero _)) (rootProduct_monic l).ne_zero,
    natDegree_pow, natDegree_X_sub_C, mul_one, rootProduct_degree, add_comm] at hd
  rw [← hd, Nat.cast_add, Nat.cast_ofNat] at hf
  exact no_double hm he ht hx hx4 l hg hf

theorem jacobi_limit {d m e k : ℕ → ℝ} {r s : ℝ} (hd : ∀ n, 0 < d n)
    (hd' : Tendsto d atTop atTop) (he : ∀ n, e n = 0 ∨ e n = 1)
    (hm : Tendsto (fun n => m n / d n) atTop (𝓝 r))
    (hk : Tendsto (fun n => k n / d n) atTop (𝓝 s)) :
    Tendsto (fun n => diagY (d n) (m n) (e n) 0 (k n) / (d n)^3) atTop (𝓝 (centre r s)) ∧
    Tendsto (fun n => Real.sqrt (up (d n) (k n-1)*downY (d n) (m n) (e n) 0 (k n)) /
      (d n)^3) atTop (𝓝 (link r s)) := by
  obtain ⟨hb,ha⟩ := moving_entries hd hd' he hm hk
  refine ⟨hb, ha.congr' (Eventually.of_forall (fun n => ?_))⟩
  have hn := hd n
  rw [Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq (by positivity)]

end PolynomialEigenfunctionZeros

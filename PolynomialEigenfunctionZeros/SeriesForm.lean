module

public import PolynomialEigenfunctionZeros.Large

/-! Termination and normalization at a non-positive integer numerator parameter. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros
open Polynomial Filter Topology

theorem negative_rising (n k : ℕ) :
    rising (-(n:ℝ)) k = (-1:ℝ)^k * n.descFactorial k := by
  induction k generalizing n with
  | zero => simp [rising]
  | succ k ih =>
    cases n with
    | zero => simp [rising]
    | succ n =>
      rw [rising,Nat.succ_descFactorial_succ, Nat.cast_mul, Nat.cast_succ,
        show -((n:ℝ)+1)+1 = -n by ring, ih, pow_succ]
      ring

theorem negative_rising_ratio (n k : ℕ) :
    rising (-(n:ℝ)) k / k.factorial = (-1:ℝ)^k * n.choose k := by
  rw [negative_rising,Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul]
  field_simp

def terminatingTerm (n : ℕ) (a b h : ℝ) (k : ℕ) :=
  rising (-(n:ℝ)) k / k.factorial / rising b k / rising a k / h^k

def terminatingSeries (n : ℕ) (a b h : ℝ) :=
  ∑ k ∈ Finset.range (n+1), C (terminatingTerm n a b h k)*X^k

theorem terminating_zero (a b h : ℝ) {n k : ℕ} (hk : n < k) :
    terminatingTerm n a b h k = 0 := by
  simp [terminatingTerm,negative_rising_ratio,Nat.choose_eq_zero_of_lt hk]

theorem terminating_coeff (n : ℕ) (a b h : ℝ) (k : ℕ) :
    (terminatingSeries n a b h).coeff k = terminatingTerm n a b h k := by
  by_cases hk : k ≤ n
  · simp [terminatingSeries,finsetSum_coeff,hk]
  · simp [terminatingSeries,finsetSum_coeff,hk,terminating_zero a b h (not_le.mp hk)]

theorem profile_terminating (n : ℕ) (a b : ℝ) {h : ℝ} (hh : h ≠ 0) (k : ℕ) :
    (profile a b h n).coeff k / (profile a b h n).coeff 0 =
      (terminatingSeries n a b h).coeff k := by
  rw [profile_coeff,profile_coeff,terminating_coeff]
  by_cases hk : k ≤ n
  · have hp : (-h)^n = (-h)^(n-k)*((-1:ℝ)^k*h^k) := by
      rw [← mul_pow,neg_one_mul,← pow_add,Nat.sub_add_cancel hk]
    rw [terminatingTerm,negative_rising_ratio]
    simp only [Nat.sub_zero,Nat.choose_zero_right,Nat.cast_one,mul_one,rising,div_one]
    rw [hp]
    have hm : (-1:ℝ)^k * (-1:ℝ)^k = 1 := by rw [← mul_pow]; norm_num
    have hz : (-h)^(n-k) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr hh)
    rw [div_right_comm,div_right_comm (a := _ / _)]
    field_simp
    ring_nf
    rw [pow_mul,sq,hm,mul_one]
  · simp [terminating_zero a b h (not_le.mp hk),Nat.choose_eq_zero_of_lt (not_le.mp hk)]

theorem series_limits {m e : ℝ} {D j : ℕ} {t μ : ℕ → ℝ} {f : ℕ → ℝ[X]} (hm : 0 ≤ m) (hj : j ≤ D)
    (ht : ∀ n, 0 < t n) (ht' : Tendsto t atTop atTop)
    (hμ : Tendsto (fun n => μ n / t n) atTop (𝓝 (j:ℝ)))
    (hf : ∀ n, f n ≠ 0) (hop : ∀ n, op D m e (t n) (f n) = C (μ n)*f n)
    (k : ℕ) (hk : k ≤ D) :
    Tendsto (fun n => (f n).coeff k / (f n).coeff 0 / (t n)^k) atTop
      (𝓝 ((terminatingSeries j (1+m/2) ((m+1)/2) 16).coeff k)) ∧
    Tendsto (fun n => (f n).coeff (D-k) / (f n).coeff D / (t n)^k) atTop
      (𝓝 ((terminatingSeries (D-j) 1 1 1).coeff k)) := by
  rw [← profile_terminating _ _ _ (by norm_num : (16:ℝ) ≠ 0),
      ← profile_terminating _ _ _ (by norm_num : (1:ℝ) ≠ 0)]
  exact both_limits hm hj ht ht' hμ hf hop k hk

end PolynomialEigenfunctionZeros

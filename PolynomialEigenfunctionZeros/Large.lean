module

public import PolynomialEigenfunctionZeros.Rows

/-! Limits at the two ends of the coefficient vector. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros
open Polynomial Filter Topology

def normalized (t : ℝ) (F : ℕ → ℝ) (k : ℕ) := F k / F 0 / t^k

private theorem normalized_row {t μ d r U A : ℝ} {F : ℕ → ℝ} {k : ℕ}
    (ht : 0 < t) (hu : U ≠ 0) (hf : F 0 ≠ 0) (ha : k = 0 → A = 0)
    (hF : U*F (k+1) = (μ-(d+r*t))*F k - A*F (k-1)) :
    normalized t F (k+1) = ((μ/t-d*t⁻¹-r)*normalized t F k -
      A*(t⁻¹)^2*normalized t F (k-1)) / U := by
  unfold normalized
  rw [(eq_div_iff hu).mpr ((mul_comm _ _).trans hF)]
  cases k with
  | zero =>
    simp only [ha rfl, pow_zero, zero_mul, sub_zero]
    field_simp
    ring
  | succ k =>
    simp only [Nat.succ_sub_one, pow_succ]
    field_simp
    ring

variable {D : ℕ} {t μ : ℕ → ℝ}

theorem normalized_limit {J : ℝ} {U A d r : ℕ → ℝ} {F : ℕ → ℕ → ℝ} {p : ℝ[X]}
    (ht : ∀ n, 0 < t n) (ht' : Tendsto t atTop atTop)
    (hμ : Tendsto (fun n => μ n / t n) atTop (𝓝 J))
    (hu : ∀ k, k < D → U k ≠ 0) (ha : A 0 = 0) (hf : ∀ n, F n 0 ≠ 0)
    (hF : ∀ n k, k < D → U k * F n (k+1) =
      (μ n - (d k+r k*t n))*F n k - A k*F n (k-1))
    (hp : p.coeff 0 ≠ 0)
    (hP : ∀ k, k < D → U k * p.coeff (k+1) = (J-r k)*p.coeff k)
    (k : ℕ) (hk : k ≤ D) :
    Tendsto (fun n => normalized (t n) (F n) k) atTop (𝓝 (p.coeff k / p.coeff 0)) := by
  have hi : Tendsto (fun n => (t n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp ht'
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero =>
      simp only [normalized, pow_zero, div_one, fun n => div_self (hf n), div_self hp]
      exact tendsto_const_nhds
    | succ k =>
      have hd : Tendsto (fun n => μ n/t n - d k * (t n)⁻¹ - r k) atTop
          (𝓝 (J-d k * 0-r k)) :=
        (hμ.sub (tendsto_const_nhds.mul hi)).sub tendsto_const_nhds
      have hl := ((hd.mul (ih k (by omega) (by omega))).sub
        ((tendsto_const_nhds (x := A k) |>.mul (hi.pow 2)).mul
          (ih (k-1) (by omega) (by omega)))).div_const (U k)
      simp only [mul_zero, sub_zero, zero_pow (by decide : 2 ≠ 0), zero_mul] at hl
      have he : (J-r k)*(p.coeff k / p.coeff 0)/U k = p.coeff (k+1) / p.coeff 0 := by
        rw [← mul_div_assoc, ← hP k hk]
        have := hu k hk
        field_simp
      rw [he] at hl
      exact hl.congr' (Eventually.of_forall fun n =>
        (normalized_row (ht n) (hu k hk) (hf n) (by rintro rfl; exact ha) (hF n k hk)).symm)

theorem both_limits {m e : ℝ} {j : ℕ} {f : ℕ → ℝ[X]} (hm : 0 ≤ m) (hj : j ≤ D)
    (ht : ∀ n, 0 < t n) (ht' : Tendsto t atTop atTop)
    (hμ : Tendsto (fun n => μ n / t n) atTop (𝓝 (j:ℝ)))
    (hf : ∀ n, f n ≠ 0) (hop : ∀ n, op D m e (t n) (f n) = C (μ n)*f n)
    (k : ℕ) (hk : k ≤ D) :
    Tendsto (fun n => (f n).coeff k / (f n).coeff 0 / (t n)^k) atTop
      (𝓝 ((innerProfile m j).coeff k / (innerProfile m j).coeff 0)) ∧
    Tendsto (fun n => (f n).coeff (D-k) / (f n).coeff D / (t n)^k) atTop
      (𝓝 ((outerProfile (D-j)).coeff k / (outerProfile (D-j)).coeff 0)) := by
  have h₀ : ∀ n, (f n).coeff 0 ≠ 0 := by
    intro n
    rw [coeff_zero_eq_eval_zero]
    exact eval_zero_ne (hf n) (hop n) hm
  have htop : ∀ n, (f n).coeff D ≠ 0 := by
    intro n
    rw [← eigen_degree (hf n) (hop n), coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (hf n)
  have hp := both_profiles hm j (D-j)
  constructor
  · refine normalized_limit (D := D) (U := fun i => downX m (i+1)) (A := lowerBack D)
      (d := fun i => diagX D m e 0 i) (r := fun i => (i:ℝ)) (F := fun n => (f n).coeff)
      ht ht' hμ (fun i _ => (downX_neg hm (by simp)).ne) rfl h₀ ?_
      (profile_const_nonzero hp.1) (fun i _ => inner_rec_all hm j i) k hk
    intro n i hi
    rw [row_eq (hf n) (hop n) hi.le]
    unfold diagX
    ring
  · refine normalized_limit (D := D) (U := fun i => ((i:ℝ)+1)^3) (A := upperBack D m)
      (d := fun i => diagX D m e 0 (D-(i:ℝ))) (r := fun i => D-(i:ℝ))
      (F := fun n i => (f n).coeff (D-i)) ht ht' hμ (by intros; positivity) rfl htop ?_
      (profile_const_nonzero hp.2) ?_ k hk
    · intro n i hi
      rw [reverse_row_eq (hf n) (hop n) hi]
      unfold diagX
      ring
    · intro i _
      rw [outer_rec_all, Nat.cast_sub hj]
      ring

end PolynomialEigenfunctionZeros

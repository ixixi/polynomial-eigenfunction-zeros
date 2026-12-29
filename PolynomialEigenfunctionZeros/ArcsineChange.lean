module

public import PolynomialEigenfunctionZeros.ArrayArcsine

/-! The inverse-square-root change of variables, including collapsed bands. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros
open Set MeasureTheory Real

theorem arcsine_change (b : ℝ) {a : ℝ} (ha : 0 ≤ a) (f : ℝ → ℝ) :
    arcsineTest b a f = angleMean (fun u => f (b + 2*a*cos u)) := by
  rcases ha.eq_or_lt with h|h
  · subst a
    simp only [arcsineTest, ite_true, angleMean, mul_zero, zero_mul, add_zero,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    rw [mul_comm, mul_div_cancel_right₀ _ pi_pos.ne']
  let w := fun u => b + 2*a*cos u
  have h₂ : 0 < 2*a := by positivity
  have hz : ∀ x ∉ w '' Ioo 0 π, f x * (√((b+2*a-x)*(x-(b-2*a))))⁻¹ = 0 := by
    intro x hx
    have hn : (b+2*a-x)*(x-(b-2*a)) ≤ 0 := by
      by_contra! hp
      have hl : b-2*a < x := by
        by_contra! hh
        exact hp.not_ge (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))
      have hr := pos_of_mul_pos_left hp (sub_nonneg.mpr hl.le)
      have hlt : (x-b)/(2*a) < 1 := (div_lt_iff₀ h₂).mpr (by linarith)
      have hgt : -1 < (x-b)/(2*a) := (lt_div_iff₀ h₂).mpr (by linarith)
      refine hx ⟨arccos ((x-b)/(2*a)),⟨arccos_pos.mpr hlt,arccos_lt_pi.mpr hgt⟩,?_⟩
      unfold w
      rw [cos_arccos hgt.le hlt.le,mul_div_cancel₀ _ h₂.ne']
      ring
    rw [sqrt_eq_zero_of_nonpos hn,inv_zero,mul_zero]
  have hd : ∀ u ∈ Ioo 0 π, HasDerivWithinAt w (2*a*(-sin u)) (Ioo 0 π) u := fun u _ =>
    (((hasDerivAt_cos u).const_mul (2*a)).const_add b).hasDerivWithinAt
  have hin : StrictAntiOn w (Ioo 0 π) := fun _ hu _ hv hlt =>
    add_lt_add_right (mul_lt_mul_of_pos_left
      (strictAntiOn_cos (Ioo_subset_Icc_self hu) (Ioo_subset_Icc_self hv) hlt) h₂) _
  change arcsineTest b a f = angleMean (fun u => f (w u))
  rw [arcsineTest,ite_eq_right h.ne',angleMean,← setIntegral_eq_integral_of_forall_compl_eq_zero hz,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hin.injOn,
    intervalIntegral.integral_of_le pi_pos.le,integral_Ioc_eq_integral_Ioo]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioo
  intro u hu
  have hv := sin_pos_of_pos_of_lt_pi hu.1 hu.2
  have hj : (b+2*a-w u)*(w u-(b-2*a)) = (2*a*(-sin u))^2 := by
    unfold w
    linear_combination -4*a^2 * sin_sq_add_cos_sq u
  dsimp only
  rw [smul_eq_mul,mul_left_comm,hj,sqrt_sq_eq_abs,
    mul_inv_cancel₀ (abs_ne_zero.mpr (mul_ne_zero h₂.ne' (neg_ne_zero.mpr hv.ne'))),mul_one]

end PolynomialEigenfunctionZeros

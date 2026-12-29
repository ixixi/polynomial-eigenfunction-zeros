module

public import PolynomialEigenfunctionZeros.QuarticExistence

/-! Exponential decay on the positive axis. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros.Quartic
open Filter Topology Set

variable {a κ L : ℝ} {f g : ℝ → ℝ}

theorem State.decay_slope (h : State a κ L f) (ha : 0 < a) :
    ∀ᶠ x in atTop, f x*deriv f x + f x^2 ≤ 0 := by
  let K := fun x => f x*deriv f x + f x^2
  have ht : ∀ᶠ x in atTop, DifferentiableAt ℝ K x ∧ 0 ≤ deriv K x := by
    filter_upwards [potential_large κ L,h.tail,eventually_gt_atTop 0] with x hp ht hx
    have hd := ((h.d x).hasDerivAt.fun_mul (h.dd x).hasDerivAt).fun_add
      ((h.d x).hasDerivAt.pow 2)
    have hh : f x^2 ≤ f x*deriv (deriv f) x := by
      apply (mul_le_mul_iff_right₀ (show 0 < 12*x by positivity)).mp
      linarith only [congrArg (fun t => t*f x) (h.eq x),
        mul_le_mul_of_nonneg_right hp (sq_nonneg (f x)),mul_nonpos_of_nonneg_of_nonpos ha.le ht]
    refine ⟨hd.differentiableAt,?_⟩
    unfold K
    erw [hd.deriv]
    norm_num
    linarith [sq_nonneg (deriv f x+f x)]
  obtain ⟨B,hB⟩ := eventually_atTop.1 ht
  have hm : MonotoneOn K (Ici B) :=
    monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun x hx => (hB _ hx).1.continuousAt.continuousWithinAt)
      (fun x hx => (hB _ (interior_subset hx)).1.differentiableWithinAt)
      (fun x hx => (hB _ (interior_subset hx)).2)
  filter_upwards [eventually_ge_atTop B] with x hx
  apply ge_of_tendsto (show Tendsto (fun y => f y^2) atTop (𝓝 0) by simpa using (h.decay ha).pow 2)
  filter_upwards [h.tail,eventually_ge_atTop x] with y hy hxy
  exact (hm hx (hx.trans hxy) hxy).trans (by unfold K; linarith)

theorem State.exp_bound (h : State a κ L f) (ha : 0 < a) :
    ∃ C : ℝ, ∀ᶠ x in atTop, |f x| ≤ C*Real.exp (-x) := by
  have ht : ∀ᶠ x in atTop, DifferentiableAt ℝ (fun t => (Real.exp t*f t)^2) x ∧
      deriv (fun t => (Real.exp t*f t)^2) x ≤ 0 := by
    filter_upwards [h.decay_slope ha] with x hx
    have hd := ((Real.hasDerivAt_exp x).fun_mul (h.d x).hasDerivAt).pow 2
    refine ⟨hd.differentiableAt,?_⟩
    erw [hd.deriv]
    norm_num
    linarith only [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (Real.exp x)) hx]
  obtain ⟨B,hB⟩ := eventual_decrease ht
  refine ⟨|Real.exp B*f B|,?_⟩
  filter_upwards [eventually_ge_atTop B] with x hx
  rw [Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos x),mul_comm]
  simpa only [abs_mul,abs_of_pos (Real.exp_pos _)] using
    (sq_le_sq.mp (hB (show B ∈ Ici B from le_rfl) hx hx))

theorem State.weighted_decay (h : State a κ L f) (ha : 0 < a) (b : ℝ) :
    Tendsto (fun x => x^b*f x) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := h.exp_bound ha
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun x => norm_nonneg _)
    (show ∀ᶠ x in atTop, ‖x^b*f x‖ ≤ C*(x^b*Real.exp (-x)) from ?_)
  · simpa using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero b 1 one_pos).const_mul C
  filter_upwards [hC,eventually_gt_atTop 0] with x hx hp
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.rpow_pos_of_pos hp b),mul_left_comm C]
  exact mul_le_mul_of_nonneg_left hx (Real.rpow_nonneg hp.le _)

theorem State.deriv_product {b M : ℝ} (h : State a κ L f) (k : State b κ M g) (hb : 0 < b) :
    Tendsto (fun x => x*deriv f x*g x) atTop (𝓝 0) := by
  apply (h.flux_product (k.weighted_decay hb (1-a))).congr'
  filter_upwards [eventually_gt_atTop 0] with x hx
  unfold flux
  rw [show x^a*deriv f x*(x^(1-a)*g x) = (x^a*x^(1-a))*deriv f x*g x by ring,
    ← Real.rpow_add hx,add_sub_cancel,Real.rpow_one]

end PolynomialEigenfunctionZeros.Quartic

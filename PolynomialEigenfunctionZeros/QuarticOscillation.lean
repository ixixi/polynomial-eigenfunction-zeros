module

public import PolynomialEigenfunctionZeros.QuarticAxis

/-! An elementary oscillation argument common to the finer scale and
the negative real axis. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros.Quartic
open Polynomial Filter Topology Set

theorem riccati_impossible {g : ℝ → ℝ} {a : ℝ}
    (hd : ∀ᶠ x in atTop, DifferentiableAt ℝ g x ∧
      x*deriv g x ≤ (1-a)*g x-g x^2-x/12) : False := by
  have hh : ∀ᶠ x in atTop, DifferentiableAt ℝ g x ∧
      deriv g x ≤ -1/24 ∧ x*deriv g x ≤ -(g x)^2/2 := by
    filter_upwards [hd,eventually_gt_atTop (12*(1-a)^2)] with x hx hb
    have hp : 0 < x := by nlinarith [sq_nonneg (1-a)]
    refine ⟨hx.1, (mul_le_mul_iff_right₀ hp).mp ?_,?_⟩ <;>
      linarith [hx.2,sq_nonneg (g x-(1-a)),sq_nonneg (g x)]
  obtain ⟨B,hB⟩ := eventually_atTop.1 hh
  have hu : ∀ᶠ x in atTop, g x < -8 := by
    filter_upwards [eventually_gt_atTop B,eventually_gt_atTop (B+24*(g B+8))] with x hx hx'
    have hg : DifferentiableOn ℝ g (Icc B x) :=
      fun t ht => (hB t ht.1).1.differentiableWithinAt
    obtain ⟨c,hc,he⟩ := exists_deriv_eq_slope g hx hg.continuousOn (hg.mono Ioo_subset_Icc_self)
    have ht := (hB c hc.1.le).2.1
    rw [he,div_le_iff₀ (sub_pos.mpr hx)] at ht
    linarith
  obtain ⟨R,hR⟩ := eventually_atTop.1 (hh.and (hu.and (eventually_gt_atTop 0)))
  have hp := (hR R le_rfl).2.2
  have hne (x) (hx : R ≤ x) : g x < 0 := by linarith [(hR x hx).2.1]
  have hg : DifferentiableOn ℝ g⁻¹ (Icc R (2*R)) :=
    fun t ht => ((hR t ht.1).1.1.hasDerivAt.inv (hne t ht.1).ne).differentiableAt.differentiableWithinAt
  obtain ⟨c,hc,he⟩ := exists_deriv_eq_slope g⁻¹ (by linarith : R < 2*R)
    hg.continuousOn (hg.mono Ioo_subset_Icc_self)
  have hgd := (hR c hc.1.le).1.1.hasDerivAt.inv (hne c hc.1.le).ne
  rw [hgd.deriv,Pi.inv_apply,Pi.inv_apply] at he
  have hq : 0 < (g c)^2 := sq_pos_of_ne_zero (hne c hc.1.le).ne
  have hb : 1 ≤ 4*R*(-deriv g c/g c^2) := by
    rw [← mul_div_assoc,le_div_iff₀ hq]
    linarith [(hR c hc.1.le).1.2.2,
      mul_le_mul_of_nonpos_right hc.2.le
        ((hR c hc.1.le).1.2.1.trans (by norm_num : (-1:ℝ)/24 ≤ 0))]
  rw [he,← mul_div_assoc,le_div_iff₀ (by linarith : 0 < 2*R-R)] at hb
  have ht : 1 ≤ 4*((g (2*R))⁻¹-(g R)⁻¹) := by
    apply (mul_le_mul_iff_right₀ hp).mp
    linarith
  have hu' : -1/8 < (g R)⁻¹ := by
    rw [← one_div,lt_div_iff_of_neg (hne R le_rfl)]
    linarith [(hR R le_rfl).2.1]
  linarith [inv_lt_zero.mpr (hne (2*R) (by linarith))]

theorem arbitrarily_large_zeros {f c : ℝ → ℝ} {a : ℝ}
    (hd : Differentiable ℝ f) (hdd : Differentiable ℝ (deriv f))
    (he : ∀ x, 12*(x*deriv (deriv f) x+a*deriv f x) = c x*f x)
    (hc : ∀ᶠ x in atTop, c x ≤ -1) (R : ℝ) : ∃ x > R, f x = 0 := by
  by_contra! h
  let g := fun x => x*deriv f x/f x
  apply riccati_impossible (g := g) (a := a)
  filter_upwards [hc,eventually_gt_atTop R,eventually_gt_atTop 0] with x hc hx hp
  have hf := h x hx
  have hg := ((hasDerivAt_id' x).fun_mul (hdd x).hasDerivAt).fun_div (hd x).hasDerivAt hf
  refine ⟨hg.differentiableAt,?_⟩
  have hq : x*deriv g x = (1-a)*g x-g x^2 + x*c x/12 := by
    unfold g
    rw [hg.deriv]
    field_simp
    linear_combination f x * he x
  rw [hq]
  linarith [mul_le_mul_of_nonneg_left hc hp.le]

variable {a κ w L : ℝ} {U : ℂ → ℂ}

theorem bessel_zeros (h : regular a κ 0 1 U) (hr : realAxis U)
    (R : ℝ) : ∃ x > R, realPart U x = 0 := by
  apply arbitrarily_large_zeros (a := a) (c := fun _ => -1) (realPart_smooth h.1)
  · rw [realPart_deriv h.1]; exact realPart_smooth h.1.deriv
  · intro x
    simpa using h.real_equation hr x
  · exact Eventually.of_forall fun _ => le_rfl

theorem negative_zeros (h : regular a κ 1 L U) (hr : realAxis U)
    (R : ℝ) : ∃ x > R, U (-↑x) = 0 := by
  let g := fun x => realPart U (-x)
  have hd := realPart_smooth h.1
  have hdd : Differentiable ℝ (deriv (realPart U)) := by
    rw [realPart_deriv h.1]; exact realPart_smooth h.1.deriv
  have hg (x : ℝ) := (hd (-x)).hasDerivAt.comp x (hasDerivAt_id' x).neg
  have hg' : deriv g = fun x => deriv (realPart U) (-x)*(-1) := funext fun x => (hg x).deriv
  have he (x : ℝ) : 12*(x*deriv (deriv g) x+a*deriv g x) = (L-potential κ (-x))*g x := by
    erw [hg',(((hdd (-x)).hasDerivAt.comp x (hasDerivAt_id' x).neg).mul_const (-1)).deriv]
    unfold g
    dsimp only
    have ht := h.real_equation hr (-x)
    simp only [one_mul] at ht
    linear_combination -ht
  have hc : ∀ᶠ x in atTop, L-potential κ (-x) ≤ -1 := by
    filter_upwards [eventually_gt_atTop 1,eventually_gt_atTop κ,eventually_gt_atTop L] with x hx hk hl
    unfold potential
    nlinarith
  have hg'' : Differentiable ℝ (deriv g) := by rw [hg']; fun_prop
  obtain ⟨x,hx,hz⟩ := arbitrarily_large_zeros (fun x => (hg x).differentiableAt) hg'' he hc R
  change realPart U (-x) = 0 at hz
  exact ⟨x,hx,by rw [← Complex.ofReal_neg,hr,hz,Complex.ofReal_zero]⟩

end PolynomialEigenfunctionZeros.Quartic

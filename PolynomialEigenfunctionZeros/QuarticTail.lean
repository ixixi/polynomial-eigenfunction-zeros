module

public import PolynomialEigenfunctionZeros.QuarticNodes

/-! The last positive node and the boundary condition at infinity. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros.Quartic
open Polynomial Filter Topology Set

variable {a κ L : ℝ} {j : ℕ} {U : ℂ → ℂ} {u : ℕ → Sample a j}

theorem Sample.real_eval (t : Sample a j) (x : ℝ) :
    realPart (t.fn 1) x = Real.exp (-1/t.h*x)*(eval 4 t.p)⁻¹*eval (position t.h 1 x) t.p := by
  have hx : (4:ℂ)+Complex.ofReal (-12*t.h^2*1)*x = ↑(position t.h 1 x) := by
    unfold position; push_cast; ring
  have he : aeval (R := ℝ) (Complex.ofReal (position t.h 1 x)) t.p =
      ↑(eval (position t.h 1 x) t.p : ℝ) :=
    aeval_algebraMap_apply_eq_algebraMap_eval (A := ℂ) _ _
  rw [realPart,Sample.fn,profile,wave,hx,he,← Complex.ofReal_inv,← Complex.ofReal_mul,
    ← Complex.ofReal_exp,← Complex.ofReal_mul,← Complex.ofReal_mul,Complex.ofReal_re]

theorem Sample.real_slope (t : Sample a j) {x : ℝ} (hx : ∀ i, position t.h 1 x ≠ t.r i) :
    deriv (realPart (t.fn 1)) x = realPart (t.fn 1) x*slope t.r t.h 1 x := by
  obtain ⟨_,hd,_,_⟩ := product_jets hx Finset.univ
  rw [← t.factor] at hd
  have hp : HasDerivAt (position t.h 1) (-12*t.h^2*1) x := by
    convert (((hasDerivAt_id' x).const_mul (12*t.h^2*1)).const_sub 4) using 1 <;> try rfl
    ring
  have he := (((hasDerivAt_id' x).const_mul (-1/t.h)).exp.mul_const (eval 4 t.p)⁻¹).fun_mul
    ((t.p.hasDerivAt (position t.h 1 x)).comp x hp)
  rw [funext t.real_eval]
  erw [he.deriv,hd]
  simp only [Function.comp_apply,slope]
  ring

theorem sample_tail (ha : 0 < a)
    (h₀ : Tendsto (fun n => (u n).h) atTop (𝓝 0))
    (hk : Tendsto (fun n => (u n).κ) atTop (𝓝 κ))
    (h : regular a κ 1 L U)
    (hf : TendstoLocallyUniformlyOn (fun n => (u n).fn 1) U atTop univ) :
    ∀ᶠ x in atTop, realPart U x*deriv (realPart U) x ≤ 0 := by
  obtain ⟨R,hR⟩ := energy_ceiling ha h₀ hk
  obtain ⟨C,hC⟩ := left_bound ha h₀ hk hR
  have hc : Continuous (fun t : ℝ × ℝ => floorCost t.1 a t.2) := by
    unfold floorCost constantTerm linearTerm; fun_prop
  let b := floorCost 0 a κ
  have ht : Tendsto (fun n => floorCost (u n).h a (u n).κ) atTop (𝓝 b) :=
    (hc.tendsto _).comp (h₀.prodMk_nhds hk)
  filter_upwards [eventually_gt_atTop C,eventually_gt_atTop 1,eventually_gt_atTop (R-b+1)]
    with x hx hx' hx''
  have hd (n) : Differentiable ℂ ((u n).fn 1) := profile_entire _ _ _
  apply le_of_tendsto ((moving_eval hd h.1 hf tendsto_id (tendsto_const_nhds (x := x))).mul
    (moving_derivative hd h.1 hf tendsto_id (tendsto_const_nhds (x := x))))
  have he : Tendsto (fun n => x*(3*(u n).h^2)) atTop (𝓝 0) := by
    simpa using ((h₀.pow 2).const_mul 3).const_mul x
  filter_upwards [hR,hC,he.eventually_le_const one_pos,eventually_safe ha h₀ hk R,
    ht.eventually_const_le (show b-1 < b by linarith)] with n hn hn' he' hs hb
  have hp := (u n).pos
  have hx₀ : x ∈ Icc 0 (endpoint (u n).h) :=
    ⟨by linarith,(le_div_iff₀ (by positivity : 0 < 3*(u n).h^2)).mpr he'⟩
  have hleft (i) : position (u n).h 1 x < (u n).r i := by
    unfold position
    rcases i with k|k
    · have hlt : scaledZero (u n).h ((u n).r (.inl k)) < x := (hn' k).trans_lt hx
      rw [scaledZero,div_lt_iff₀ (by positivity)] at hlt
      linarith
    · have hlt : 4 < (u n).r (.inr k) := (u n).places (.inr k)
      linarith [mul_pos (sq_pos_of_pos hp) (show 0 < x by linarith)]
  have hneg : slope (u n).r (u n).h 1 x ≤ 0 := by
    by_contra! hw
    have ht' := barrier_above hp hs hn (u n).equation (u n).factor (u n).positive hx₀ hleft hw.le
    nlinarith
  simp only [id_eq,Sample.real_slope (u n) (fun i => (hleft i).ne),← mul_assoc]
  exact mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg _) hneg

def flux (a : ℝ) (f : ℝ → ℝ) (x : ℝ) := x^a*deriv f x

structure State (a κ L : ℝ) (f : ℝ → ℝ) : Prop where
  d : Differentiable ℝ f
  dd : Differentiable ℝ (deriv f)
  eq : ∀ x, 12*(x*deriv (deriv f) x+a*deriv f x) = (potential κ x-L)*f x
  tail : ∀ᶠ x in atTop, f x*deriv f x ≤ 0

theorem regular.state (h : regular a κ 1 L U) (hr : realAxis U)
    (ht : ∀ᶠ x in atTop, realPart U x*deriv (realPart U) x ≤ 0) :
    State a κ L (realPart U) := by
  refine ⟨realPart_smooth h.1,?_,fun x => ?_,ht⟩
  · rw [realPart_deriv h.1]
    exact realPart_smooth h.1.deriv
  · simpa only [one_mul] using h.real_equation hr x

variable {f : ℝ → ℝ}

theorem State.flux_deriv (h : State a κ L f) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (flux a f) (x^a*((potential κ x-L)/(12*x))*f x) x := by
  have hd := (Real.hasDerivAt_rpow_const (p := a) (Or.inl hx.ne')).fun_mul (h.dd x).hasDerivAt
  convert hd using 1 <;> try rfl
  rw [Real.rpow_sub_one hx.ne']
  field_simp
  linear_combination -h.eq x

theorem potential_large (κ L : ℝ) : ∀ᶠ x in atTop, 12*x ≤ potential κ x-L := by
  filter_upwards [eventually_gt_atTop 1,eventually_gt_atTop (-κ),eventually_gt_atTop L] with x hx hk hl
  unfold potential
  nlinarith

theorem eventual_decrease {g : ℝ → ℝ}
    (hg : ∀ᶠ x in atTop, DifferentiableAt ℝ g x ∧ deriv g x ≤ 0) :
    ∃ B, AntitoneOn g (Ici B) := by
  obtain ⟨B,hB⟩ := eventually_atTop.1 hg
  exact ⟨B,antitoneOn_of_deriv_nonpos (convex_Ici _)
    (fun x hx => (hB _ hx).1.continuousAt.continuousWithinAt)
    (fun x hx => (hB _ (interior_subset hx)).1.differentiableWithinAt)
    (fun x hx => (hB _ (interior_subset hx)).2)⟩

theorem State.bounded_flux (h : State a κ L f) :
    ∃ M, ∀ᶠ x in atTop, |flux a f x| ≤ M := by
  have ht : ∀ᶠ x in atTop, DifferentiableAt ℝ (fun y => flux a f y^2) x ∧
      deriv (fun y => flux a f y^2) x ≤ 0 := by
    filter_upwards [h.tail,potential_large κ L,eventually_gt_atTop 0] with x ht hp hx
    have hd := (h.flux_deriv hx).pow 2
    refine ⟨hd.differentiableAt,?_⟩
    erw [hd.deriv]
    unfold flux
    have hv : 0 ≤ (potential κ x-L)/(12*x) := div_nonneg (by linarith) (by positivity)
    convert mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ 2*(x^a)^2*((potential κ x-L)/(12*x)) by positivity) ht using 1
    ring
  obtain ⟨B,hB⟩ := eventual_decrease ht
  exact ⟨|flux a f B|,(eventually_ge_atTop B).mono fun x hx =>
    sq_le_sq.mp (hB (show B ∈ Ici B from le_rfl) hx hx)⟩

theorem State.decay (h : State a κ L f) (ha : 0 < a) : Tendsto f atTop (𝓝 0) := by
  have hsq : ∀ᶠ x in atTop, DifferentiableAt ℝ (fun y => f y^2) x ∧
      deriv (fun y => f y^2) x ≤ 0 := by
    filter_upwards [h.tail] with x hx
    have hd := (h.d x).hasDerivAt.pow 2
    refine ⟨hd.differentiableAt,?_⟩
    erw [hd.deriv]
    norm_num
    linarith
  obtain ⟨A,hA⟩ := eventual_decrease hsq
  let g := fun x => f x*deriv f x
  have hg (x : ℝ) := (h.d x).hasDerivAt.fun_mul (h.dd x).hasDerivAt
  have hc : Continuous g := h.d.continuous.mul h.dd.continuous
  have ht : ∀ᶠ x in atTop, g x ≤ 0 ∧ f x^2 ≤ deriv g x := by
    filter_upwards [h.tail,potential_large κ L,eventually_gt_atTop 0] with x hx hp hx'
    refine ⟨hx,?_⟩
    unfold g
    rw [(hg x).deriv]
    apply (mul_le_mul_iff_right₀ (show 0 < 12*x by positivity)).mp
    linarith only [congrArg (fun t => t*f x) (h.eq x),
      mul_le_mul_of_nonneg_right hp (sq_nonneg (f x)),
      mul_nonpos_of_nonneg_of_nonpos ha.le hx,mul_nonneg hx'.le (sq_nonneg (deriv f x))]
  obtain ⟨B,hB⟩ := eventually_atTop.1 (ht.and (eventually_ge_atTop A))
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [eventually_gt_atTop B,eventually_gt_atTop (B-g B/ε^2)] with x hx hx'
  have hd : DifferentiableOn ℝ g (Ioo B x) := fun y _ => (hg y).differentiableAt.differentiableWithinAt
  obtain ⟨c,hc',he⟩ := exists_deriv_eq_slope g hx hc.continuousOn hd
  have hle : f x^2 ≤ (g x-g B)/(x-B) :=
    ((hA (hB c hc'.1.le).2 (hB x hx.le).2 hc'.2.le).trans (hB c hc'.1.le).1.2).trans_eq he
  rw [le_div_iff₀ (sub_pos.mpr hx)] at hle
  rw [Real.dist_eq,sub_zero]
  have hb : g B/ε^2 > B-x := by linarith
  rw [gt_iff_lt,lt_div_iff₀ (by positivity)] at hb
  apply lt_of_pow_lt_pow_left₀ 2 hε.le
  rw [sq_abs]
  apply (mul_lt_mul_iff_left₀ (sub_pos.mpr hx)).mp
  linarith [(hB x hx.le).1.1]

theorem State.flux_product {g : ℝ → ℝ} (h : State a κ L f)
    (hg : Tendsto g atTop (𝓝 0)) : Tendsto (fun x => flux a f x*g x) atTop (𝓝 0) := by
  obtain ⟨M,hM⟩ := h.bounded_flux
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun x => norm_nonneg _)
    (hM.mono fun x hx => show ‖flux a f x*g x‖ ≤ M*|g x| by
      rw [Real.norm_eq_abs,abs_mul]; exact mul_le_mul_of_nonneg_right hx (abs_nonneg _))
  simpa using hg.abs.const_mul M

end PolynomialEigenfunctionZeros.Quartic

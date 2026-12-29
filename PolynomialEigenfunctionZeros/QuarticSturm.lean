module

public import PolynomialEigenfunctionZeros.QuarticTail

/-! Nodal comparison with the zero-flux condition at the singular endpoint. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros.Quartic
open Filter Topology Set

variable {a κ L M c l b : ℝ} {f g : ℝ → ℝ}

def bracket (a c : ℝ) (f g : ℝ → ℝ) (x : ℝ) :=
  c*(flux a f x*g x-flux a g x*f x)

theorem State.bracket_continuous (h : State a κ L f) (k : State a κ M g) (ha : 0 < a)
    (c : ℝ) : Continuous (bracket a c f g) := by
  unfold bracket flux
  have hx := Real.continuous_rpow_const ha.le
  exact continuous_const.mul
    (((hx.mul h.dd.continuous).mul k.d.continuous).sub
      ((hx.mul k.dd.continuous).mul h.d.continuous))

theorem State.bracket_limit (h : State a κ L f) (k : State a κ M g) (ha : 0 < a)
    (c : ℝ) : Tendsto (bracket a c f g) atTop (𝓝 0) := by
  simpa only [sub_zero,mul_zero] using!
    ((h.flux_product (k.decay ha)).sub (k.flux_product (h.decay ha))).const_mul c

theorem State.bracket_positive (h : State a κ L f) (k : State a κ M g) (hL : L < M)
    {x : ℝ} (hx : 0 < x) (hp : 0 < c*(f x*g x)) :
    0 < deriv (bracket a c f g) x := by
  have hd := (((h.flux_deriv hx).fun_mul (k.d x).hasDerivAt).fun_sub
    ((k.flux_deriv hx).fun_mul (h.d x).hasDerivAt)).const_mul c
  unfold bracket
  rw [hd.deriv]
  unfold flux
  convert mul_pos (mul_pos (Real.rpow_pos_of_pos hx a)
    (div_pos (sub_pos.mpr hL) (by positivity : 0 < 12*x))) hp using 1
  ring

theorem positive_product {D : Set ℝ} (hc : Continuous f) (hd : Continuous g)
    (hs : IsPreconnected D) (hn : D.Nonempty) (hf : ∀ x ∈ D, f x ≠ 0)
    (hg : ∀ x ∈ D, g x ≠ 0) : ∃ c : ℝ, ∀ x ∈ D, 0 < c*(f x*g x) := by
  obtain ⟨x,hx⟩ := hn
  let c := f x*g x
  have hp : 0 < c*(f x*g x) := mul_self_pos.mpr (mul_ne_zero (hf _ hx) (hg _ hx))
  refine ⟨c,fun y hy => ?_⟩
  by_contra! hneg
  have ht : Continuous (fun t => c*(f t*g t)) := continuous_const.mul (hc.mul hd)
  obtain ⟨t,ht,hz⟩ := hs.intermediate_value hy hx ht.continuousOn ⟨hneg,hp.le⟩
  exact mul_ne_zero (left_ne_zero_of_mul hp.ne')
    (mul_ne_zero (hf _ ht) (hg _ ht)) hz

theorem State.bracket_left (h : State a κ L f) (k : State a κ M g) (ha : 0 < a)
    (hl : 0 ≤ l) (hl' : l = 0 ∨ f l = 0)
    (hp : ∀ᶠ x in 𝓝[>] l, 0 < c*(f x*g x)) : 0 ≤ bracket a c f g l := by
  rcases hl' with rfl|hz
  · simp [bracket,flux,Real.zero_rpow ha.ne']
  have hd := ((h.d l).hasDerivAt.fun_mul (k.d l).hasDerivAt).const_mul c
  have ht := hd.tendsto_slope.mono_left (nhdsGT_le_nhdsNE l)
  have hq : 0 ≤ c*(deriv f l*g l+f l*deriv g l) := by
    apply ge_of_tendsto ht
    filter_upwards [hp,self_mem_nhdsWithin] with x hx hx'
    rw [slope_def_field]
    simp only [hz,zero_mul,mul_zero,sub_zero]
    exact div_nonneg hx.le (sub_nonneg.mpr (le_of_lt hx'))
  rw [hz,zero_mul,add_zero] at hq
  unfold bracket flux
  rw [hz]
  convert mul_nonneg (Real.rpow_nonneg hl a) hq using 1
  ring

theorem State.bracket_right (h : State a κ L f) (k : State a κ M g)
    (hb : 0 ≤ b) (hz : f b = 0) (hp : ∀ᶠ x in 𝓝[<] b, 0 < c*(f x*g x)) :
    bracket a c f g b ≤ 0 := by
  have hd := ((h.d b).hasDerivAt.fun_mul (k.d b).hasDerivAt).const_mul c
  have ht := hd.tendsto_slope.mono_left (nhdsLT_le_nhdsNE b)
  have hq : c*(deriv f b*g b+f b*deriv g b) ≤ 0 := by
    apply le_of_tendsto ht
    filter_upwards [hp,self_mem_nhdsWithin] with x hx hx'
    rw [slope_def_field]
    simp only [hz,zero_mul,mul_zero,sub_zero]
    exact div_nonpos_of_nonneg_of_nonpos hx.le (sub_nonpos.mpr (le_of_lt hx'))
  rw [hz,zero_mul,add_zero] at hq
  unfold bracket flux
  rw [hz]
  convert mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hb a) hq using 1
  ring

theorem State.between (h : State a κ L f) (k : State a κ M g) (ha : 0 < a) (hL : L < M)
    (hl : 0 ≤ l) (hl' : l = 0 ∨ f l = 0) (hb : l < b) (hz : f b = 0)
    (hn : ∀ x ∈ Ioo l b, f x ≠ 0) : ∃ x ∈ Ioo l b, g x = 0 := by
  by_contra! hu
  obtain ⟨c,hc⟩ := positive_product h.d.continuous k.d.continuous
    isPreconnected_Ioo (nonempty_Ioo.mpr hb) hn hu
  have h₁ := h.bracket_left k ha hl hl' (c := c)
    (Eventually.mono (Ioo_mem_nhdsGT hb) hc)
  have h₂ := h.bracket_right k (hl.trans hb.le) hz (c := c)
    (Eventually.mono (Ioo_mem_nhdsLT hb) hc)
  have hm : StrictMonoOn (bracket a c f g) (Icc l b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (h.bracket_continuous k ha c).continuousOn
    rw [interior_Icc]
    exact fun x hx => h.bracket_positive k hL (hl.trans_lt hx.1) (hc x hx)
  exact (hm (left_mem_Icc.mpr hb.le) (right_mem_Icc.mpr hb.le) hb).not_ge (h₂.trans h₁)

theorem State.beyond (h : State a κ L f) (k : State a κ M g) (ha : 0 < a) (hL : L < M)
    (hl : 0 ≤ l) (hl' : l = 0 ∨ f l = 0)
    (hn : ∀ x > l, f x ≠ 0) : ∃ x > l, g x = 0 := by
  by_contra! hu
  obtain ⟨c,hc⟩ := positive_product h.d.continuous k.d.continuous
    isPreconnected_Ioi (nonempty_Ioi (a := l)) hn hu
  have h₁ := h.bracket_left k ha hl hl' (c := c) (Eventually.mono self_mem_nhdsWithin hc)
  have hm : StrictMonoOn (bracket a c f g) (Ici l) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) (h.bracket_continuous k ha c).continuousOn
    rw [interior_Ici]
    exact fun x hx => h.bracket_positive k hL (hl.trans_lt hx) (hc x hx)
  have hh : l < l+1 := by linarith
  have h₂ := h₁.trans_lt (hm (show l ∈ Ici l from le_rfl) hh.le hh)
  apply h₂.not_ge
  apply ge_of_tendsto (h.bracket_limit k ha c)
  exact (eventually_gt_atTop (l+1)).mono fun x hx => (hm hh.le (hh.trans hx).le hx).le

theorem State.nodal_comparison (h : State a κ L f) (k : State a κ M g) (ha : 0 < a) (hL : L < M)
    (hl : 0 ≤ l) (hl' : l = 0 ∨ f l = 0) {j : ℕ} {y : Fin j → ℝ}
    (hy : StrictMono y) (hy' : ∀ i, l < y i ∧ f (y i) = 0)
    (hall : ∀ x > l, f x = 0 → x ∈ range y) :
    ∃ z : Fin (j+1) → ℝ, StrictMono z ∧ ∀ i, l < z i ∧ g (z i) = 0 := by
  induction j generalizing l with
  | zero =>
    obtain ⟨t,ht,hz⟩ := h.beyond k ha hL hl hl' (fun x hx hz => by
      obtain ⟨i,_⟩ := hall x hx hz
      exact i.elim0)
    exact ⟨fun _ => t,fun i j h => by omega,fun _ => ⟨ht,hz⟩⟩
  | succ n ih =>
    obtain ⟨x,hx,hz⟩ := h.between k ha hL hl hl' (hy' 0).1 (hy' 0).2 (fun t ht hz => by
      obtain ⟨i,hi⟩ := hall t ht.1 hz
      exact ht.2.not_ge (hi ▸ hy.monotone (Fin.zero_le i)))
    obtain ⟨z,hz',he⟩ := ih (l := y 0) (hl.trans (hy' 0).1.le) (.inr (hy' 0).2)
      (y := fun i => y i.succ) (hy.comp Fin.strictMono_succ)
      (fun i => ⟨hy (Fin.succ_pos i),(hy' i.succ).2⟩) (by
        intro t ht hzt
        obtain ⟨i,hi⟩ := hall t ((hy' 0).1.trans ht) hzt
        cases i using Fin.cases with
        | zero => exact (ht.ne hi).elim
        | succ i => exact ⟨i,hi⟩)
    refine ⟨Fin.cons x z,Fin.strictMono_cons.mpr ⟨fun i => hx.2.trans (he i).1,hz'⟩,?_⟩
    intro i
    cases i using Fin.cases with
    | zero => simpa using And.intro hx.1 hz
    | succ i => simpa using And.intro ((hy' 0).1.trans (he i).1) (he i).2

end PolynomialEigenfunctionZeros.Quartic

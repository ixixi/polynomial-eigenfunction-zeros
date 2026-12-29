module

public import PolynomialEigenfunctionZeros.QuarticRoots

/-! A finite barrier on the far side of the last positive zero. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros.Quartic
open Polynomial Filter Topology Set

variable {ι : Type} [Fintype ι] {h a κ E x y R : ℝ} {p : ℝ[X]} {r : ι → ℝ}

def endpoint (h : ℝ) := 1/(3*h^2)

theorem position_end (hh : 0 < h) : position h 1 (endpoint h) = 0 := by
  unfold position endpoint
  field_simp
  ring

theorem position_anti (hh : 0 < h) (hxy : x ≤ y) : position h 1 y ≤ position h 1 x :=
  sub_le_sub_left (mul_le_mul_of_nonneg_left hxy (by positivity)) _

def safe (h a κ R : ℝ) : Prop :=
  driftZero h a κ < 0 ∧
  9 < 12 + 4*κ*h^2/3 - 2*h^3/3 ∧
  70 < 256/3 + 4*κ*h^2 - 50*h^3 + 12*h^6 ∧
  3*(4 - 12*a*h^3 + R*h^4) < (6+κ*h^2+h^3)*(6+κ*h^2+2*h^3)

theorem eventually_safe {hs ks : ℕ → ℝ} (ha : 0 < a) (h₀ : Tendsto hs atTop (𝓝 0))
    (hk : Tendsto ks atTop (𝓝 κ)) (R : ℝ) : ∀ᶠ n in atTop, safe (hs n) a (ks n) R := by
  let S := {u : ℝ × ℝ | safe u.1 a u.2 R}
  have ho : IsOpen S := by
    unfold S safe driftZero constantTerm
    simp only [ofPred_and]
    repeat' first | apply IsOpen.inter | apply isOpen_lt
                  | fun_prop
  apply (h₀.prodMk_nhds hk).eventually (ho.mem_nhds ?_)
  norm_num [S,safe,driftZero,constantTerm]
  linarith

def floorCost (h a κ : ℝ) := constantTerm h a κ-(linearTerm h a κ)^2

theorem chart_mem (hh : 0 < h) (hx : x ∈ Icc 0 (endpoint h)) :
    h^2*x ∈ Icc (0:ℝ) (1/3) := by
  have h₁ := (le_div_iff₀ (by positivity : 0 < 3*h^2)).mp hx.2
  exact ⟨mul_nonneg (sq_nonneg _) hx.1,by linarith⟩

theorem offset_lower (hh : 0 < h) (hs : safe h a κ R) (hx : x ∈ Icc 0 (endpoint h)) :
    floorCost h a κ + x^2 ≤ offset h a κ x := by
  obtain ⟨hl,hu⟩ := chart_mem hh hx
  have hq : 50 ≤ quadraticTerm h κ (h^2*x) := by
    unfold quadraticTerm
    linarith only [hs.2.2.1,hu,sq_nonneg (h^2*x),mul_nonneg (pow_nonneg hh.le 3) hl]
  unfold floorCost offset
  linarith only [mul_le_mul_of_nonneg_left hq (sq_nonneg x),
    sq_nonneg (x+linearTerm h a κ),sq_nonneg x,sq_nonneg (linearTerm h a κ)]

theorem diffusion_nonpos (hh : 0 < h) (hs : safe h a κ R) (hx : x ∈ Icc 0 (endpoint h)) :
    diffusion h κ 1 x ≤ 0 := by
  obtain ⟨hl,hu⟩ := chart_mem hh hx
  unfold diffusion
  simp only [mul_one]
  apply mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr hx.1) (by linarith))
  linarith only [hs.2.1,hu,sq_nonneg (h^2*x),mul_nonneg (pow_nonneg hh.le 3) hl]

theorem barrier_at_stationary (hh : 0 < h) (hs : safe h a κ R) (he : eigen h a κ E p)
    (hr : p = ∏ i, (X-C (r i))) (hx : x ∈ Icc 0 (endpoint h)) (hleft : ∀ i, position h 1 x < r i)
    (hstat : slope r h 1 x = 0) : floorCost h a κ+x^2 ≤ E := by
  have heq := root_equation hh.ne' he hr (fun i => (hleft i).ne)
  simp only [hstat,residual,zero_pow (by decide : 2 ≠ 0),zero_pow (by decide : 3 ≠ 0),
    zero_sub,mul_zero,zero_mul,sub_zero,zero_add,add_zero,one_mul,mul_one] at heq
  have hm (k : ℕ) : 0 ≤ moment r h 1 x k := by
    rw [moment_sum]
    exact Finset.sum_nonneg fun i _ => pow_nonneg
      (div_nonneg_of_nonpos (by nlinarith [sq_nonneg h]) (sub_nonpos.mpr (hleft i).le)) _
  have hd : 0 ≤ dispersion h 1 x := by unfold dispersion; positivity
  linarith only [heq,offset_lower hh hs hx,mul_nonneg hd (hm 3),
    mul_nonpos_of_nonpos_of_nonneg (diffusion_nonpos hh hs hx) (hm 2)]

theorem slope_end (hh : 0 < h) (hs : safe h a κ R) (hE : E ≤ R)
    (he : eigen h a κ E p) (hr : p = ∏ i, (X-C (r i))) (hrp : ∀ i, 0 < r i) :
    slope r h 1 (endpoint h) < 0 := by
  have hd : 0 < (6+κ*h^2+h^3)*(6+κ*h^2+2*h^3) := by
    by_contra! hc
    have hs₁ : 9 < 12 + 4*κ*h^2/3 - 2*h^3/3 := hs.2.1
    have : 0 < 6+κ*h^2 := by linarith [pow_pos hh 3]
    exact (not_le.mpr (mul_pos (add_pos this (pow_pos hh 3))
      (add_pos this (by positivity)))) hc
  have ht := congrArg (eval 0) he
  obtain ⟨hn,h₁,_,_⟩ := product_jets (fun i => (hrp i).ne) Finset.univ
  rw [← hr] at hn h₁
  simp only [op,third,second,first,eval_add,eval_mul,eval_sub,eval_neg,eval_pow,eval_C,eval_X,
    eval_one,eval_ofNat,h₁,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_mul,neg_zero,add_zero,
    zero_add,zero_sub] at ht
  have heq : slope r h 1 (endpoint h) * ((6+κ*h^2+h^3)*(6+κ*h^2+2*h^3))*h =
      3*(4-12*a*h^3+E*h^4)-(6+κ*h^2+h^3)*(6+κ*h^2+2*h^3) := by
    rw [slope,position_end hh]
    apply mul_left_cancel₀ hn
    unfold mass center at ht
    linear_combination (norm := (field_simp; ring)) 3*h^9 * ht
  exact neg_of_mul_neg_left (neg_of_mul_neg_left
    (show slope r h 1 (endpoint h)*_*h < 0 by
      rw [heq]; linarith only [hs.2.2.2,mul_le_mul_of_nonneg_right hE (by positivity : 0 ≤ h^4)])
      hh.le) hd.le


theorem barrier_above (hh : 0 < h) (hs : safe h a κ R) (hE : E ≤ R)
    (he : eigen h a κ E p) (hr : p = ∏ i, (X-C (r i))) (hrp : ∀ i, 0 < r i)
    (hx : x ∈ Icc 0 (endpoint h)) (hleft : ∀ i, position h 1 x < r i)
    (hw : 0 ≤ slope r h 1 x) : floorCost h a κ + x^2 ≤ E := by
  have hne (i) (z) (hz : z ∈ Icc x (endpoint h)) : position h 1 z-r i ≠ 0 :=
    sub_ne_zero.mpr ((position_anti hh hz.1).trans_lt (hleft i)).ne
  have hc : ContinuousOn (slope r h 1) (Icc x (endpoint h)) := by
    simp only [funext (slope_sum r h 1)]
    refine continuousOn_const.add (continuousOn_finsetSum _ fun i _ =>
      continuousOn_const.div ?_ (hne i))
    unfold position
    fun_prop
  obtain ⟨z,hz,hzero⟩ := intermediate_value_Icc' hx.2 hc
    (show (0:ℝ) ∈ Icc _ _ from ⟨(slope_end hh hs hE he hr hrp).le,hw⟩)
  have hz₁ : 0 ≤ z := hx.1.trans hz.1
  exact (add_le_add_right (pow_le_pow_left₀ hx.1 hz.1 2) _).trans
    (barrier_at_stationary hh hs he hr ⟨hz₁,hz.2⟩
      (fun i => (position_anti hh hz.1).trans_lt (hleft i)) hzero)

def scaledZero (h t : ℝ) := (4-t)/(12*h^2)

theorem scaledZero_barrier (hh : 0 < h) (hs : safe h a κ R) (hE : E ≤ R)
    (he : eigen h a κ E p) (hr : p = ∏ i, (X-C (r i))) (hrp : ∀ i, 0 < r i)
    (i : ι) (hi : r i < 4) : floorCost h a κ+(scaledZero h (r i))^2 ≤ E := by
  classical
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ r ⟨i,Finset.mem_univ i⟩
  let δ := min (r j) (12*h^3)
  have hd : 0 < δ := lt_min (hrp j) (by positivity)
  let x := (4-r j+δ)/(12*h^2)
  have hi₁ : 0 ≤ scaledZero h (r i) := div_nonneg (by linarith) (by positivity)
  have hi₂ : scaledZero h (r i) ≤ x :=
    div_le_div_of_nonneg_right (by linarith [hj i (Finset.mem_univ i)]) (by positivity)
  have hx : x ≤ endpoint h := by
    unfold x endpoint
    field_simp
    linarith [show δ ≤ r j from min_le_left _ _]
  have hpos : position h 1 x = r j-δ := by
    unfold x position; field_simp; ring
  have hleft (k) : position h 1 x < r k := by
    rw [hpos]
    exact lt_of_lt_of_le (by linarith) (hj k (Finset.mem_univ k))
  have hw : 0 ≤ slope r h 1 x := by
    rw [slope_sum]
    have hs₁ := Finset.single_le_sum (f := fun k => (-12*h^2*1)/(position h 1 x-r k))
      (fun k _ => div_nonneg_of_nonpos (by nlinarith [sq_nonneg h])
        (sub_nonpos.mpr (hleft k).le)) (Finset.mem_univ j)
    refine le_trans ?_ (add_le_add_right hs₁ _)
    rw [hpos,show r j-δ-r j = -δ by ring]
    field_simp
    linarith [show δ ≤ 12*h^3 from min_le_right _ _]
  exact (add_le_add_right (pow_le_pow_left₀ hi₁ hi₂ 2) _).trans
    (barrier_above hh hs hE he hr hrp ⟨hi₁.trans hi₂,hx⟩ hleft hw)

theorem energy_floor (hh : 0 < h) (hs : safe h a κ 0)
    (he : eigen h a κ E p) (hr : p = ∏ i, (X-C (r i))) (hrp : ∀ i, 0 < r i)
    (hr₄ : ∀ i, 4 ≠ r i) : min 0 (floorCost h a κ) ≤ E := by
  rcases le_total 0 E with hE|hE
  · exact (min_le_left _ _).trans hE
  apply le_trans (min_le_right _ _)
  by_cases hl : ∃ i, r i < 4
  · obtain ⟨i,hi⟩ := hl
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans (scaledZero_barrier hh hs hE he hr hrp i hi)
  have hleft (i) : position h 1 0 < r i := by
    simpa [position] using (lt_of_le_of_ne (le_of_not_gt (fun h => hl ⟨i,h⟩)) (hr₄ i))
  rcases le_total 0 (slope r h 1 0) with hw|hw
  · simpa using barrier_above hh hs hE he hr hrp
      (show (0:ℝ) ∈ Icc 0 (endpoint h) from ⟨le_rfl,by unfold endpoint; positivity⟩) hleft hw
  unfold floorCost
  linarith only [origin_first hh.ne' he hr hr₄ 1,
    mul_nonneg_of_nonpos_of_nonpos hs.1.le hw,sq_nonneg (linearTerm h a κ)]

end PolynomialEigenfunctionZeros.Quartic

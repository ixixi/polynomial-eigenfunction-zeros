module

public import PolynomialEigenfunctionZeros.DensityAngle

/-! Exact rescaling of the angular integral at the lower edge. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros
open Filter Topology Set MeasureTheory Real

def edgeAmp (r s : ℝ) := 4*√((1-s)^3*(3+r-s))
def edgeSlope (r s : ℝ) := r^2-12+(24+4*r)*s-8*s^2
def edgeRatio (r s : ℝ) := (r+2)^3/(edgeSlope r s + 2*edgeAmp r s)
def edgeWidth (ε k z x : ℝ) :=
  (z-x*(k+8*x)*edgeRatio (6+ε*k) (ε*x))/(2*x*edgeAmp (6+ε*k) (ε*x))

variable {r s ε x k z K : ℝ}

theorem link_amp (hs : 0 ≤ s) (r : ℝ) : link r s = s*edgeAmp r s := by
  unfold link radicand edgeAmp
  rw [show 16*s^2*(1-s)^3*(3+r-s) = (4*s)^2*((1-s)^3*(3+r-s)) by ring,
    sqrt_mul (sq_nonneg _),sqrt_sq (by positivity)]
  ring

theorem edgeSlope_bounds (hr : r ∈ Icc (5:ℝ) 7) (hs : s ∈ Icc (0:ℝ) 1) :
    edgeSlope r s ∈ Icc (13:ℝ) 89 := by
  unfold edgeSlope
  obtain ⟨hr,hR⟩ := hr
  obtain ⟨hs,hS⟩ := hs
  constructor
  · nlinarith
  · nlinarith

theorem edgeAmp_bounds (hr : r ∈ Icc (5:ℝ) 7) (hs : s ∈ Icc (0:ℝ) 1) :
    edgeAmp r s ∈ Icc (0:ℝ) 16 := by
  have h₁ : 0 ≤ 1-s := sub_nonneg.mpr hs.2
  have h₂ : 0 ≤ 3+r-s := by linarith [hs.2,hr.1]
  have h₃ : (1-s)^3*(3+r-s) ≤ 16 := by
    calc
      _ ≤ 1^3*(10:ℝ) := by gcongr <;> linarith [hs.1,hr.2]
      _ ≤ _ := by norm_num
  unfold edgeAmp
  exact ⟨by positivity, by nlinarith [sqrt_le_sqrt h₃,show √(16:ℝ) = 4 by rw [show (16:ℝ) = 4^2 by norm_num,sqrt_sq (by norm_num)]]⟩

theorem edgeAmp_lower (hr : r ∈ Icc (5:ℝ) 7) (hs : s ≤ 1/2) :
    1 ≤ edgeAmp r s := by
  have h₁ : 1/2 ≤ 1-s := by linarith
  have h₂ : 7 ≤ 3+r-s := by linarith [hr.1]
  have h₃ : (1/4:ℝ)^2 ≤ (1-s)^3*(3+r-s) := by
    calc
      _ ≤ (1/2:ℝ)^3*7 := by norm_num
      _ ≤ _ := by gcongr
  have hv := sqrt_le_sqrt h₃
  rw [sqrt_sq (by norm_num)] at hv
  unfold edgeAmp
  linarith

theorem edgeRatio_bounds (hr : r ∈ Icc (5:ℝ) 7) (hs : s ∈ Icc (0:ℝ) 1) :
    edgeRatio r s ∈ Icc (1:ℝ) 60 := by
  obtain ⟨ha,ha'⟩ := edgeAmp_bounds hr hs
  obtain ⟨hb,hb'⟩ := edgeSlope_bounds hr hs
  have hd : 0 < edgeSlope r s + 2*edgeAmp r s := by linarith
  have h₁ : (7:ℝ)^3 ≤ (r+2)^3 := by gcongr; linarith [hr.1]
  have h₂ : (r+2)^3 ≤ (9:ℝ)^3 := by gcongr <;> linarith [hr.1,hr.2]
  rw [edgeRatio,mem_Icc,le_div_iff₀ hd,div_le_iff₀ hd]
  constructor <;> linarith

theorem edgeSlope_identity (hr : r ∈ Icc (5:ℝ) 7) (hs : s ∈ Icc (0:ℝ) 1) :
    edgeSlope r s - 2*edgeAmp r s = (r+8*s-6)*edgeRatio r s := by
  have hd : 0 < edgeSlope r s + 2*edgeAmp r s := by
    linarith [(edgeAmp_bounds hr hs).1,(edgeSlope_bounds hr hs).1]
  have hh : edgeAmp r s ^ 2 = 16*((1-s)^3*(3+r-s)) := by
    have : 0 ≤ 1-s := sub_nonneg.mpr hs.2
    have : 0 ≤ 3+r-s := by linarith [hs.2,hr.1]
    rw [edgeAmp,mul_pow,sq_sqrt (by positivity)]
    ring
  rw [edgeRatio,← mul_div_assoc,eq_div_iff hd.ne',mul_comm,← sq_sub_sq,mul_pow,hh]
  unfold edgeSlope
  ring

theorem bandAngle_scale (he : 0 < ε) (hx : 0 < x) (hs : ε*x < 1)
    (hr : 6+ε*k ∈ Icc (5:ℝ) 7) (z : ℝ) :
    bandAngle (6+ε*k) (4+ε^2*z) (ε*x) = arccos (1-ε*edgeWidth ε k z x) := by
  have hs' := mul_pos he hx
  have ha : 0 < edgeAmp (6+ε*k) (ε*x) := by
    have hh := link_pos (show 0 ≤ 6+ε*k by linarith [hr.1]) hs' hs
    rw [link_amp hs'.le,mul_pos_iff_of_pos_left hs'] at hh
    exact hh
  have hh := edgeSlope_identity hr (show ε*x ∈ Icc (0:ℝ) 1 from ⟨hs'.le,hs.le⟩)
  rw [bandAngle,link_amp hs'.le,edgeWidth]
  congr 1
  unfold centre
  unfold edgeSlope at hh
  field_simp
  linear_combination ε*x*hh

theorem bandAngle_cutoff (he : 0 < ε) (hK : 1 ≤ K) (hk : -K ≤ k) (hz : z ≤ K)
    (hr : 6+ε*k ∈ Icc (5:ℝ) 7) (hx : K ≤ x) (hs : ε*x < 1) :
    bandAngle (6+ε*k) (4+ε^2*z) (ε*x) = 0 := by
  have hx' : 0 < x := by linarith
  have hb := (edgeRatio_bounds hr (show ε*x ∈ Icc (0:ℝ) 1 from
    ⟨(mul_pos he hx').le,hs.le⟩)).1
  have h₁ : z ≤ x*(k+8*x)*edgeRatio (6+ε*k) (ε*x) := by
    apply le_trans (hz.trans hx)
    exact le_mul_of_one_le_right hx'.le
      (by linarith : 1 ≤ k+8*x) |>.trans
        (le_mul_of_one_le_right (mul_nonneg hx'.le (by linarith)) hb)
  have hw : edgeWidth ε k z x ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h₁) (by unfold edgeAmp; positivity)
  rw [bandAngle_scale he hx' hs hr]
  exact arccos_of_one_le (by linarith [mul_nonpos_of_nonneg_of_nonpos he.le hw])

theorem edgeWidth_limit {κ : ℝ} {q : ℝ → ℝ} (hq : Tendsto q (𝓝[>] 0) (𝓝 κ)) (hx : 0 < x)
    (z : ℝ) : Tendsto (fun ε => edgeWidth ε (q ε) z x) (𝓝[>] 0)
      (𝓝 ((z-x*(κ+8*x)*(32/3))/(2*x*12))) := by
  have ht : Tendsto (fun ε => 6+ε*q ε) (𝓝[>] 0) (𝓝 6) := by
    simpa using ((tendsto_id.mono_left nhdsWithin_le_nhds).mul hq).const_add 6
  have hs : Tendsto (fun ε => ε*x) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (show Tendsto (fun y : ℝ => y) (𝓝[>] 0) (𝓝 0) from tendsto_id.mono_left nhdsWithin_le_nhds).mul_const x
  have ha : Tendsto (fun ε => edgeAmp (6+ε*q ε) (ε*x)) (𝓝[>] 0) (𝓝 12) := by
    have hc : Continuous (fun p : ℝ × ℝ => edgeAmp p.1 p.2) := by unfold edgeAmp; fun_prop
    convert (hc.tendsto _).comp (ht.prodMk_nhds hs) using 2
    all_goals norm_num [edgeAmp,show √(9:ℝ) = 3 by rw [show (9:ℝ)=3^2 by norm_num,sqrt_sq (by norm_num)]]
  have hb : Tendsto (fun ε => edgeSlope (6+ε*q ε) (ε*x)) (𝓝[>] 0) (𝓝 24) := by
    have hc : Continuous (fun p : ℝ × ℝ => edgeSlope p.1 p.2) := by unfold edgeSlope; fun_prop
    convert (hc.tendsto _).comp (ht.prodMk_nhds hs) using 2
    all_goals norm_num [edgeSlope]
  have hg : Tendsto (fun ε => edgeRatio (6+ε*q ε) (ε*x)) (𝓝[>] 0) (𝓝 (32/3)) := by
    convert ((ht.add_const 2).pow 3).div (hb.add (ha.const_mul 2)) (by norm_num) using 2
    all_goals norm_num [edgeRatio]
  exact ((((hq.add_const (8*x)).const_mul x).mul hg).const_sub z).div
    (ha.const_mul (2*x)) (by positivity)

def criticalProfile (κ z x : ℝ) := √((z-(32/3)*κ*x-(256/3)*x^2)/(12*x))

theorem bandAngle_limit {κ : ℝ} {q : ℝ → ℝ} (hq : Tendsto q (𝓝[>] 0) (𝓝 κ)) (hx : 0 < x)
    (z : ℝ) : Tendsto (fun ε => bandAngle (6+ε*q ε) (4+ε^2*z) (ε*x)/√ε)
      (𝓝[>] 0) (𝓝 (criticalProfile κ z x)) := by
  have hi : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have ht : Tendsto (fun ε => 6+ε*q ε) (𝓝[>] 0) (𝓝 6) := by
    simpa using (hi.mul hq).const_add 6
  have hl := arccos_scaling hi self_mem_nhdsWithin (edgeWidth_limit hq hx z)
  rw [show 2*((z-x*(κ+8*x)*(32/3))/(2*x*12)) =
    (z-(32/3)*κ*x-(256/3)*x^2)/(12*x) by field_simp; ring] at hl
  apply hl.congr'
  filter_upwards [self_mem_nhdsWithin,ht.eventually
    (eventually_mem_set.mpr (Icc_mem_nhds (by norm_num : (5:ℝ)<6) (by norm_num : (6:ℝ)<7))),
    (hi.mul_const x).eventually (gt_mem_nhds (by simp : (0:ℝ)*x<1))] with ε he hr hs
  rw [bandAngle_scale he hx hs hr]

end PolynomialEigenfunctionZeros

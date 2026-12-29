module

public import PolynomialEigenfunctionZeros.DensityCritical
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! An elementary primitive of the angle at energy four. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros
open Filter Topology Set MeasureTheory Real

def rankKernel (z : ℝ) := (z^2-4*z-8)/(8*√(z+1))
def rankRadical (z : ℝ) := √((8-z)/z)
def rankAngle (z : ℝ) := arccos (rankKernel z)
def rankOffset (z : ℝ) := arctan (rankRadical z/3)
def rankCoordinate (d s : ℝ) := d/(1-s)
def rankPrimitive (d s : ℝ) :=
  (s-1)*rankAngle (rankCoordinate d s) + d*rankOffset (rankCoordinate d s)

variable {z d r s : ℝ}

theorem rankAngle_eq (hr : 0 ≤ r) (hs : s ∈ Ioo (0:ℝ) 1) :
    bandAngle r 4 s = rankAngle (rankCoordinate (r+2) s) := by
  have hs' : 0 < 1-s := sub_pos.mpr hs.2
  have hk : 0 < 3+r-s := by linarith [hs.2]
  have hx : 0 < s := hs.1
  have he : edgeAmp r s = 4*(1-s)^2*√((r+2)/(1-s)+1) := by
    apply (sq_eq_sq₀ (by unfold edgeAmp; positivity) (by positivity)).mp
    rw [edgeAmp,mul_pow,mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity)]
    field_simp
    ring
  rw [bandAngle,rankAngle,rankKernel,rankCoordinate,link_amp hx.le,he]
  congr 1
  unfold centre
  field_simp
  ring

theorem rankKernel_sq (hz : 0 < z) :
    1-rankKernel z^2 = z^3*(8-z)/(64*(z+1)) := by
  rw [rankKernel,div_pow,mul_pow,sq_sqrt (by positivity)]
  field_simp
  ring

theorem rankKernel_cut (hz : 8 ≤ z) : rankAngle z = 0 := by
  apply arccos_of_one_le
  have hp : 0 < z := by linarith
  have h : 1-rankKernel z^2 ≤ 0 := by
    rw [rankKernel_sq hp]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)) (by positivity)
  have h' : 0 ≤ rankKernel z :=
    div_nonneg (by nlinarith) (by positivity)
  nlinarith

theorem rankRadical_pos (hz : 0 < z) (hz' : z < 8) : 0 < rankRadical z :=
  sqrt_pos_of_pos (div_pos (sub_pos.mpr hz') hz)

theorem rankKernel_sine (hz : 0 < z) (hz' : z < 8) :
    √(1-rankKernel z^2) = z^2*rankRadical z/(8*√(z+1)) := by
  have hv := rankRadical_pos hz hz'
  have hh := sub_pos.mpr hz'
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [rankKernel_sq hz,sq_sqrt (by positivity),div_pow,mul_pow,mul_pow,
    sq_sqrt (by positivity),rankRadical,sq_sqrt (by positivity)]
  field_simp
  norm_num

theorem rankKernel_deriv (hz : 0 < z) :
    HasDerivAt rankKernel (3*z^2/(16*(z+1)*√(z+1))) z := by
  have hh := hasDerivAt_id' z
  have h := (((hh.pow 2).sub (hh.const_mul 4)).sub_const 8).div
    (((hh.add_const 1).sqrt (by positivity)).const_mul 8) (by positivity)
  convert h using 1
  · rfl
  norm_num
  field_simp
  rw [sq_sqrt (by positivity)]
  ring

theorem rankAngle_deriv (hz : 0 < z) (hz' : z < 8) :
    HasDerivAt rankAngle (-3/(2*rankRadical z*(z+1))) z := by
  have hp : 0 < 1-rankKernel z^2 := by
    have := sub_pos.mpr hz'
    rw [rankKernel_sq hz]
    positivity
  have h₁ : rankKernel z ≠ -1 := by intro h; norm_num [h] at hp
  have h₂ : rankKernel z ≠ 1 := by intro h; norm_num [h] at hp
  convert (hasDerivAt_arccos h₁ h₂).comp z (rankKernel_deriv hz) using 1
  · rfl
  rw [rankKernel_sine hz hz']
  have := rankRadical_pos hz hz'
  field_simp
  norm_num

theorem rankOffset_deriv (hz : 0 < z) (hz' : z < 8) :
    HasDerivAt rankOffset (-3/(2*z*rankRadical z*(z+1))) z := by
  have hh := hasDerivAt_id' z
  have hp : 0 < (8-z)/z := div_pos (sub_pos.mpr hz') hz
  have he := (((hh.const_sub 8).div hh hz.ne').sqrt hp.ne').div_const 3
  convert he.arctan using 1
  · rfl
  dsimp only [Pi.div_apply, rankRadical]
  rw [div_pow,sq_sqrt hp.le]
  field_simp
  ring

theorem rankCoordinate_deriv (hs : s < 1) (d : ℝ) :
    HasDerivAt (rankCoordinate d) (d/(1-s)^2) s := by
  convert (hasDerivAt_const s d).div ((hasDerivAt_id' s).const_sub 1)
    (sub_ne_zero.mpr hs.ne') using 1
  · rfl
  ring

theorem rankPrimitive_deriv (hd : 0 < d) (hs : s < 1-d/8) :
    HasDerivAt (rankPrimitive d) (rankAngle (rankCoordinate d s)) s := by
  have h : s < 1 := by linarith
  have hn := sub_pos.mpr h
  have hp : 0 < rankCoordinate d s := div_pos hd hn
  have hp' : rankCoordinate d s < 8 := by rw [rankCoordinate,div_lt_iff₀ hn]; linarith
  have hu := rankCoordinate_deriv h d
  have ha := (rankAngle_deriv hp hp').comp s hu
  have hb := (rankOffset_deriv hp hp').comp s hu
  convert (((hasDerivAt_id' s).sub_const 1).mul ha).add (hb.const_mul d) using 1
  · rfl
  dsimp only [Function.comp_def]
  rw [one_mul]
  have hv := rankRadical_pos hp hp'
  have he : rankCoordinate d s * (1-s) = d := div_mul_cancel₀ _ hn.ne'
  field_simp
  all_goals grind

end PolynomialEigenfunctionZeros

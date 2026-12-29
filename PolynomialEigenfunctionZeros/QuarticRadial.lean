module

public import PolynomialEigenfunctionZeros.QuarticParity
public import Mathlib.Topology.MetricSpace.Algebra

/-! The radial equation and its even and odd one-dimensional sectors. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros.Quartic
open Filter Topology Set Polynomial

def radial (U : ℂ → ℂ) (q : ℂ) := U (q^2)

def sector (e : ℕ) (U : ℂ → ℂ) (q : ℂ) := q^e*radial U q

variable {a κ L : ℝ} {U : ℂ → ℂ} {j : ℕ}

theorem radial_first (hd : Differentiable ℂ U) (q : ℂ) :
    HasDerivAt (radial U) (deriv U (q^2)*(2*q)) q := by
  have hh := (hd (q^2)).hasDerivAt.comp q ((hasDerivAt_id' q).pow 2)
  simpa [Function.comp_def,radial] using! hh

theorem radial_second (hd : Differentiable ℂ U) (q : ℂ) :
    HasDerivAt (deriv (radial U))
      (4*q^2*deriv (deriv U) (q^2)+2*deriv U (q^2)) q := by
  rw [show deriv (radial U) = fun t => radial (deriv U) t*(2*t) from
    funext fun t => (radial_first hd t).deriv]
  convert (radial_first hd.deriv q).fun_mul ((hasDerivAt_id' q).const_mul 2) using 1
  unfold radial
  ring

theorem radial_equation (h : regular a κ 1 L U) (q : ℂ) (hq : q ≠ 0) :
    -3*(deriv (deriv (radial U)) q+(2*(a:ℂ)-1)/q*deriv (radial U) q)+
      potential (κ:ℂ) (q^2)*radial U q = L*radial U q := by
  rw [(radial_second h.1 q).deriv,(radial_first h.1 q).deriv,radial]
  have he := h.2.2 (q^2)
  simp only [Complex.ofReal_one,one_mul] at he
  field_simp
  linear_combination he

theorem sector_zero (h : regular a κ 1 L U) : sector 0 U 0 = 1 ∧ deriv (sector 0 U) 0 = 0 := by
  have he : sector 0 U = radial U := by ext q; simp [sector]
  rw [he,(radial_first h.1 0).deriv]
  simp [radial,h.2.1]

theorem sector_one (h : regular a κ 1 L U) : sector 1 U 0 = 0 ∧ deriv (sector 1 U) 0 = 1 := by
  have he : sector 1 U = fun q => q*radial U q := by ext q; simp [sector]
  rw [he,((hasDerivAt_id' 0).fun_mul (radial_first h.1 0)).deriv]
  simp [radial,h.2.1]

theorem sector_equation {e : ℕ} (he : e = 0 ∨ e = 1) (h : regular ((e:ℝ)+1/2) κ 1 L U)
    (q : ℂ) :
    -3*deriv (deriv (sector e U)) q + potential (κ:ℂ) (q^2)*sector e U q = L*sector e U q := by
  have ht := h.2.2 (q^2)
  rcases he with rfl|rfl
  · have he : sector 0 U = radial U := by ext z; simp [sector]
    rw [he,(radial_second h.1 q).deriv,radial]
    norm_num only [Nat.cast_zero,zero_add,Complex.ofReal_div,Complex.ofReal_one,
      Complex.ofReal_ofNat,one_mul] at ht
    linear_combination ht
  · have he : sector 1 U = fun z => z*radial U z := by ext z; simp [sector]
    have hd : deriv (sector 1 U) = fun z => radial U z+z*deriv (radial U) z := by
      funext z
      rw [he,((hasDerivAt_id' z).fun_mul (radial_first h.1 z)).deriv,(radial_first h.1 z).deriv]
      ring
    rw [hd,((radial_first h.1 q).fun_add
      ((hasDerivAt_id' q).fun_mul (radial_second h.1 q))).deriv,he,(radial_first h.1 q).deriv]
    simp only [radial]
    simp only [Nat.cast_one,Complex.ofReal_add,Complex.ofReal_div,Complex.ofReal_one,
      Complex.ofReal_ofNat,one_mul] at ht
    linear_combination q*ht

theorem sector_parity (e : ℕ) (U : ℂ → ℂ) (q : ℂ) :
    sector e U (-q) = (-1)^e*sector e U q := by
  rw [sector,sector,radial,radial,neg_sq,neg_eq_neg_one_mul q,mul_pow,mul_assoc]

theorem sector_limit {F : ℕ → ℂ → ℂ} (e : ℕ) (hu : Continuous U)
    (hf : TendstoLocallyUniformlyOn F U atTop univ) :
    TendstoLocallyUniformlyOn (fun n => sector e (F n)) (sector e U) atTop univ := by
  let Q : ℂ → ℂ := fun z => z^e
  let V : C(ℂ,ℂ) := ⟨Q,by unfold Q; fun_prop⟩
  have hQ : TendstoLocallyUniformlyOn (fun _ : ℕ => Q) Q atTop univ :=
    (ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp
      (show Tendsto (fun _ : ℕ => V) atTop (𝓝 V) from tendsto_const_nhds)).tendstoLocallyUniformlyOn
  have hv := hf.comp (t := univ) (fun q => q^2) (mapsTo_univ _ _) (by fun_prop)
  exact hQ.mul₀ hv V.continuous.continuousOn (hu.comp (by fun_prop)).continuousOn

theorem sector_boundary (h : Level a κ j L U) (ha : 0 < a) (e : ℕ) :
    Tendsto (fun q : ℝ => sector e U q) atTop (𝓝 0) := by
  have ht : Tendsto (fun q : ℝ => q^2) atTop atTop := tendsto_pow_atTop (by decide)
  have he := (h.state.weighted_decay ha ((e:ℝ)/2)).comp ht
  have hu : Tendsto (fun q : ℝ => q^e*realPart U (q^2)) atTop (𝓝 0) := by
    apply he.congr'
    filter_upwards [eventually_gt_atTop 0] with q hq
    dsimp only [Function.comp_apply]
    rw [← Real.rpow_natCast_mul hq.le,show (↑(2:ℕ):ℝ)*(e/2) = e by push_cast; ring,
      Real.rpow_natCast]
  apply (show Tendsto (fun q : ℝ => Complex.ofReal (q^e*realPart U (q^2))) atTop (𝓝 0)
    by simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp hu).congr
  intro q
  rw [sector,radial,← Complex.ofReal_pow q 2,h.real,Complex.ofReal_mul,Complex.ofReal_pow]

end PolynomialEigenfunctionZeros.Quartic

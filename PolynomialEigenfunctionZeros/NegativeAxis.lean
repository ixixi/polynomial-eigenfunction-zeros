module

public import PolynomialEigenfunctionZeros.Stieltjes

/-! The real branch of the cubic on X = -1/b. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros
open Filter Topology Set MeasureTheory

def fraction (b : ℝ) (z : Segment) := z.val / (z.val+b*(1-z.val))
def branch (ν : CompactLaw) (b : ℝ) := ∫ z, fraction b z ∂(ν : Measure Segment)

def residual (b r L q : ℝ) :=
  -(1+4*b)^2*q^3 + (1+4*b)*(3-4*r*b)*q^2 - (1+4*b)*(r^2*b+3)*q + 1+L*b

variable {b r L u v : ℝ} {ν μ : CompactLaw}

theorem fraction_pos (hb : 0 < b) (z : Segment) : 0 < z.val+b*(1-z.val) := by
  by_cases h : z = 0
  · subst z; simpa using hb
  exact add_pos_of_pos_of_nonneg (positive_coordinate h)
    (mul_nonneg hb.le (sub_nonneg.mpr z.property.2))

theorem fraction_mem (hb : 0 < b) (z : Segment) : fraction b z ∈ Icc (0:ℝ) 1 :=
  ⟨div_nonneg z.property.1 (fraction_pos hb z).le,
    (div_le_one (fraction_pos hb z)).mpr (le_add_of_nonneg_right
      (mul_nonneg hb.le (sub_nonneg.mpr z.property.2)))⟩

theorem fraction_continuous (hb : 0 < b) : Continuous (fraction b) := by
  unfold fraction
  exact Continuous.div (by fun_prop) (by fun_prop) (fun z => (fraction_pos hb z).ne')

theorem segment_integrable (ν : CompactLaw) {f : Segment → ℝ} (hf : Continuous f) :
    Integrable f (ν : Measure Segment) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem branch_mem (ν : CompactLaw) (hb : 0 < b) : branch ν b ∈ Icc (0:ℝ) 1 := by
  refine ⟨integral_nonneg (fun z => (fraction_mem hb z).1),?_⟩
  have h := integral_mono (segment_integrable ν (fraction_continuous hb)) (integrable_const 1)
    (fun z => (fraction_mem hb z).2)
  simpa [branch] using h

theorem branch_formula (ν : CompactLaw) (hb : 0 < b) :
    (branch ν b:ℂ) = (-(b:ℂ)⁻¹) * transform ν (-(b:ℂ)⁻¹) := by
  unfold branch transform transformMoment
  rw [← integral_complex_ofReal,← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  have h : (b:ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have he : (-(b:ℂ)⁻¹+1)*z.val-1 = -(b:ℂ)⁻¹*(z.val+b*(1-z.val)) := by
    field_simp
    ring
  simp only [fraction,compactKernel,pow_one,he]
  push_cast
  rw [← mul_div_assoc,mul_div_mul_left _ _ (neg_ne_zero.mpr (inv_ne_zero h))]

theorem satisfies_residual (h : solves r L ν) (hb : 0 < b) :
    residual b r L (branch ν b) = 0 := by
  have hx : away (-(b:ℂ)⁻¹) := by
    intro a ha
    have hh : -(b⁻¹) < a := lt_of_lt_of_le (neg_lt_zero.mpr (inv_pos.mpr hb)) ha
    exact_mod_cast hh.ne
  have hn : (b:ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  apply Complex.ofReal_injective
  unfold residual
  push_cast
  rw [branch_formula ν hb]
  have he : ∀ G : ℂ,
      -(1+4*(b:ℂ))^2*(-(b:ℂ)⁻¹ * G)^3 +
      (1+4*b)*(3-4*r*b)*(-(b:ℂ)⁻¹*G)^2 -
      (1+4*b)*((r:ℂ)^2*b+3)*(-(b:ℂ)⁻¹*G) + 1 + L*b =
      -(b:ℂ) * cubicEquation (-(b:ℂ)⁻¹) r L G := by
    intro G
    unfold cubicEquation
    field_simp
    ring
  rw [he, h _ hx, mul_zero]

def differenceFactor (b r u v : ℝ) :=
  (1-u)^2+(1-u)*(1-v)+(1-v)^2 + 4*b*(u^2+u*v+v^2) + 4*r*b*(u+v) + r^2*b

theorem residual_difference (b r L u v : ℝ) :
    residual b r L u - residual b r L v = -(1+4*b)*(u-v)*differenceFactor b r u v := by
  unfold residual differenceFactor
  ring

theorem difference_positive (hb : 0 < b) (hr : 0 ≤ r)
    (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) :
    0 < differenceFactor b r u v := by
  have h₁ := sub_nonneg.mpr hu.2
  have h₂ := sub_nonneg.mpr hv.2
  have h₃ := hu.1
  have h₄ := hv.1
  unfold differenceFactor
  rcases h₃.eq_or_lt with h|h
  · subst u
    simp only [sub_zero,zero_mul,zero_pow (by decide : 2 ≠ 0),zero_add]
    positivity
  positivity

theorem branch_unique (hr : 0 ≤ r) (hμ : solves r L μ) (hν : solves r L ν)
    (hb : 0 < b) : branch μ b = branch ν b := by
  have h := residual_difference b r L (branch μ b) (branch ν b)
  rw [satisfies_residual hμ hb,satisfies_residual hν hb,sub_zero] at h
  have he := (mul_eq_zero.mp h.symm).resolve_right
    (difference_positive hb hr (branch_mem μ hb) (branch_mem ν hb)).ne'
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (neg_ne_zero.mpr (by positivity)))

end PolynomialEigenfunctionZeros

module

public import PolynomialEigenfunctionZeros.LogDerivative
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! Compactifying the positive X-axis by z = 1/(1+X). -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros
open Filter Topology Set MeasureTheory
open scoped ENNReal

abbrev Segment := unitInterval
abbrev CompactLaw := ProbabilityMeasure Segment

def pack (x : ℝ) : Segment :=
  ⟨1/(1+max x 0),by
    have h := le_max_right x (0:ℝ)
    exact ⟨by positivity,div_le_one_of_le₀ (by linarith) (by positivity)⟩⟩

def unpack (z : Segment) := (z.val)⁻¹-5

theorem unpack_pack {x : ℝ} (hx : 0 ≤ x) : unpack (pack x) = x-4 := by
  simp only [unpack,pack,max_eq_left hx,one_div,inv_inv]
  ring

theorem positive_coordinate {z : Segment} (hz : z ≠ 0) : 0 < z.val :=
  z.property.1.lt_of_ne fun h => hz (Subtype.ext h.symm)

theorem unpack_lower {z : Segment} (hz : z ≠ 0) : -4 ≤ unpack z := by
  have h := (one_le_inv₀ (positive_coordinate hz)).mpr z.property.2
  unfold unpack
  linarith

theorem unpack_measurable : Measurable unpack := by unfold unpack; fun_prop

def compactKernel (x : ℂ) (z : Segment) := (z.val:ℂ)/((x+1)*z.val-1)

theorem kernel_at_zero (x : ℂ) : compactKernel x 0 = 0 := by
  change (0:ℂ)/((x+1)*0-1) = 0
  rw [zero_div]

theorem kernel_denominator {x : ℂ} (hx : away x) (z : Segment) :
    (x+1)*z.val-1 ≠ 0 := by
  by_cases h : z = 0
  · subst z
    change (x+1)*(0:ℂ)-1 ≠ 0
    simp
  have hp := positive_coordinate h
  have hn : (z.val:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  intro he
  apply hx (z.val⁻¹-1) (sub_nonneg.mpr ((one_le_inv₀ hp).mpr z.property.2))
  push_cast
  field_simp
  linear_combination he

theorem compactKernel_continuous {x : ℂ} (hx : away x) : Continuous (compactKernel x) := by
  unfold compactKernel
  exact Continuous.div (by fun_prop) (by fun_prop) (kernel_denominator hx)

theorem kernel_unpack (x : ℂ) {z : Segment} (hz : z ≠ 0) :
    compactKernel x z = (x-((unpack z:ℂ)+4))⁻¹ := by
  have hn : (z.val:ℂ) ≠ 0 := by exact_mod_cast (positive_coordinate hz).ne'
  unfold compactKernel unpack
  push_cast
  rw [show x-((z.val:ℂ)⁻¹-5+4) = ((x+1)*z.val-1)/z.val by field_simp; ring, inv_div]

theorem kernel_pack (x : ℂ) {a : ℝ} (ha : 0 ≤ a) :
    compactKernel x (pack a) = (x-a)⁻¹ := by
  have h : pack a ≠ 0 := by
    have h' : 0 < (pack a).val := by unfold pack; simp; positivity
    exact fun h => h'.ne' (congrArg Subtype.val h)
  rw [kernel_unpack x h, unpack_pack ha, Complex.ofReal_sub, Complex.ofReal_ofNat, sub_add_cancel]

variable {ι : Type} [Fintype ι] {d : ℕ} {α : Type} [MeasurableSpace α]

def atoms (u : ι → α) (hd : 0 < d) (hc : Fintype.card ι = d) : ProbabilityMeasure α :=
  ⟨(d:ℝ≥0∞)⁻¹ • ∑ i, Measure.dirac (u i),⟨by
    rw [Measure.smul_apply,Measure.finsetSum_apply]
    simp [hc,ENNReal.inv_mul_cancel (by exact_mod_cast hd.ne' : (d:ℝ≥0∞) ≠ 0)
      (ENNReal.natCast_ne_top _)]⟩⟩

theorem atoms_integral [MeasurableSingletonClass α] (u : ι → α) (hd : 0 < d)
    (hc : Fintype.card ι = d) (f : α → ℂ) :
    (∫ z, f z ∂(atoms u hd hc : Measure α)) = (∑ i, f (u i))/(d:ℂ) := by
  unfold atoms
  simp only [ProbabilityMeasure.coe_mk,integral_smul_measure,ENNReal.toReal_inv,
    ENNReal.toReal_natCast, Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_natCast]
  rw [integral_finsetSum_measure (fun _ _ => integrable_dirac (by finiteness))]
  simp [div_eq_mul_inv,mul_comm]

def transformMoment (ν : CompactLaw) (x : ℂ) (k : ℕ) :=
  ∫ z, (compactKernel x z)^k ∂(ν : Measure Segment)

def transform (ν : CompactLaw) (x : ℂ) := transformMoment ν x 1

theorem compact_moment_atoms {r : ι → ℝ} (hr : ∀ i, 0 < r i) (hd : 0 < d)
    (hc : Fintype.card ι = d) (x : ℂ) (k : ℕ) :
    transformMoment (atoms (fun i => pack (r i)) hd hc) x k =
    kernelSum x r Finset.univ k/(d:ℂ) := by
  unfold transformMoment
  rw [atoms_integral]
  simp only [fun i => kernel_pack x (hr i).le, kernelSum]

theorem transform_tendsto {μ : ℕ → CompactLaw} {ν : CompactLaw} {x : ℂ}
    (h : Tendsto μ atTop (𝓝 ν)) (hx : away x) (k : ℕ) :
    Tendsto (fun n => transformMoment (μ n) x k) atTop (𝓝 (transformMoment ν x k)) :=
  (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp h
    (BoundedContinuousFunction.mkOfCompact ⟨_,(compactKernel_continuous hx).pow k⟩)

end PolynomialEigenfunctionZeros

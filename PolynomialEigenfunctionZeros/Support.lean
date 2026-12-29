module

public import PolynomialEigenfunctionZeros.Weak
public import Mathlib.MeasureTheory.Integral.Prod

/-! Area of level sets and open strips of the limiting symbol. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros
open Filter Topology Set Real MeasureTheory
open scoped ENNReal

def rectangle : Set (ℝ × ℝ) := Ioo 0 1 ×ˢ Ioo 0 π
def area : Measure (ℝ × ℝ) := volume.restrict rectangle
def chart (ρ : ℝ) (z : ℝ × ℝ) := symbol ρ z.1 z.2

theorem rectangle_open : IsOpen rectangle := isOpen_Ioo.prod isOpen_Ioo

theorem area_univ : area univ = ENNReal.ofReal π := by
  rw [area,Measure.restrict_apply MeasurableSet.univ,univ_inter,rectangle,
    Measure.volume_eq_prod,Measure.prod_prod]
  simp

theorem area_finite : IsFiniteMeasure area :=
  ⟨by rw [area_univ]; exact ENNReal.ofReal_lt_top⟩

theorem chart_continuous (ρ : ℝ) : Continuous (chart ρ) := symbol_continuous ρ

variable {ρ : ℝ}

theorem chart_mem (hr : 0 ≤ ρ) {z : ℝ × ℝ} (hz : z ∈ rectangle) :
    chart ρ z ∈ Icc (lower ρ) (upper ρ) :=
  symbol_range hr ⟨hz.1.1.le,hz.1.2.le⟩ _

theorem level_null (hr : 0 ≤ ρ) (c : ℝ) : area {z | chart ρ z = c} = 0 := by
  have hm : MeasurableSet {z | chart ρ z = c} :=
    (isClosed_eq (chart_continuous ρ) continuous_const).measurableSet
  rw [area,Measure.restrict_apply hm,Measure.volume_eq_prod,
    Measure.prod_apply (hm.inter rectangle_open.measurableSet)]
  have h (s : ℝ) : (Prod.mk s ⁻¹' ({z | chart ρ z = c} ∩ rectangle)).Subsingleton := by
    intro x hx y hy
    have he : chart ρ (s,x) = chart ρ (s,y) := Eq.trans hx.1 (Eq.symm hy.1)
    have ha := link_pos hr hx.2.1.1 hx.2.1.2
    apply strictAntiOn_cos.injOn (show x ∈ Icc 0 π from ⟨hx.2.2.1.le,hx.2.2.2.le⟩)
      (show y ∈ Icc 0 π from ⟨hy.2.2.1.le,hy.2.2.2.le⟩)
    exact mul_left_cancel₀ (by positivity : 2 * link ρ s ≠ 0) (add_left_cancel he)
  simp only [fun s => (h s).countable.measure_zero volume,lintegral_zero]

theorem open_band (hr : 0 ≤ ρ) {c : ℝ} (hc : c ∈ Ioo (lower ρ) (upper ρ)) :
    ∃ z ∈ rectangle, chart ρ z = c := by
  let z := fun t : ℝ => ((1-t)*minimizer ρ+t,(1-t)*π)
  have hz : Continuous z := by unfold z; fun_prop
  have h₀ : chart ρ (z 0) = lower ρ := by
    simpa [chart,z,symbol,sub_eq_add_neg] using lower_attained hr
  have h₁ : chart ρ (z 1) = upper ρ := by
    simpa [chart,z,symbol] using upper_attained ρ
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc zero_le_one
    ((chart_continuous ρ).comp hz).continuousOn
    (show c ∈ Icc (chart ρ (z 0)) (chart ρ (z 1)) by
      rw [h₀,h₁]; exact ⟨hc.1.le,hc.2.le⟩)
  have ht₀ : 0 < t := ht.1.lt_of_ne (fun hh => hc.1.ne (h₀.symm.trans (hh.symm ▸ he)))
  have ht₁ : t < 1 := ht.2.lt_of_ne (fun hh => hc.2.ne (he.symm.trans (hh.symm ▸ h₁)))
  obtain ⟨ha,hb⟩ := minimizer_mem hr
  refine ⟨z t,?_,he⟩
  change ((1-t)*minimizer ρ+t ∈ Ioo (0:ℝ) 1 ∧ (1-t)*π ∈ Ioo (0:ℝ) π)
  exact ⟨⟨by nlinarith,by nlinarith⟩,⟨mul_pos (by linarith) pi_pos,by nlinarith [pi_pos]⟩⟩

theorem strip_positive (hr : 0 ≤ ρ) {x y : ℝ} (hx : lower ρ ≤ x)
    (hxy : x < y) (hy : y ≤ upper ρ) : 0 < area (chart ρ ⁻¹' Ioo x y) := by
  obtain ⟨z,hz,he⟩ := open_band hr
    (show (x+y)/2 ∈ Ioo (lower ρ) (upper ρ) from ⟨by linarith,by linarith⟩)
  have hu : IsOpen (chart ρ ⁻¹' Ioo x y) := isOpen_Ioo.preimage (chart_continuous ρ)
  rw [area,Measure.restrict_apply hu.measurableSet]
  apply (hu.inter rectangle_open).measure_pos volume
  exact ⟨z,⟨show x < chart ρ z by linarith,show chart ρ z < y by linarith⟩,hz⟩

end PolynomialEigenfunctionZeros

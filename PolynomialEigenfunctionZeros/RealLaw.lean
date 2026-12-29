module

public import PolynomialEigenfunctionZeros.PowerIdentification

/-! Passing between the compact coordinate and the actual y-zeros. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros
open Filter Topology Set MeasureTheory

abbrev RealLaw := ProbabilityMeasure ℝ

def cauchy (μ : RealLaw) (y : ℂ) := ∫ u : ℝ, (y-u)⁻¹ ∂(μ : Measure ℝ)

def realSolves (ρ L : ℝ) (μ : RealLaw) :=
  (∀ᵐ y ∂(μ : Measure ℝ), -4 ≤ y) ∧
  ∀ x : ℂ, away x → cubicEquation x ρ L (cauchy μ (x-4)) = 0

def release (ν : CompactLaw) : RealLaw := ν.map unpack

def compress (y : ℝ) := pack (y+4)

theorem compress_continuous : Continuous compress := by
  have hc : Continuous (fun y : ℝ => 1/(1+max (y+4) 0)) := by
    exact continuous_const.div (by fun_prop) (fun y => by have := le_max_right (y+4) 0; positivity)
  exact hc.subtype_mk _

variable {ν : CompactLaw} {ρ L : ℝ} {μ : RealLaw}

theorem finite_ae (h : solves ρ L ν) : ∀ᵐ z ∂(ν : Measure Segment), z ≠ 0 := by
  rw [ae_iff]
  simp only [not_ne_iff]
  exact no_escape h

theorem release_solves (h : solves ρ L ν) : realSolves ρ L (release ν) := by
  constructor
  · rw [release,ProbabilityMeasure.toMeasure_map,ae_map_iff unpack_measurable.aemeasurable
      (show MeasurableSet {y : ℝ | -4 ≤ y} from measurableSet_Ici)]
    exact (finite_ae h).mono fun _ hz => unpack_lower hz
  intro x hx
  have he : cauchy (release ν) (x-4) = transform ν x := by
    rw [cauchy,release,ProbabilityMeasure.toMeasure_map,
      integral_map unpack_measurable.aemeasurable (by fun_prop)]
    apply integral_congr_ae
    filter_upwards [finite_ae h] with z hz
    rw [pow_one,kernel_unpack x hz]
    congr 1
    ring
  rw [he]
  exact h x hx

theorem compress_solves (h : realSolves ρ L μ) : solves ρ L (μ.map compress) := by
  intro x hx
  have he : transform (μ.map compress) x = cauchy μ (x-4) := by
    unfold transform transformMoment
    rw [ProbabilityMeasure.toMeasure_map,
      integral_map compress_continuous.measurable.aemeasurable
        (show Continuous (fun z => compactKernel x z ^ 1) from (compactKernel_continuous hx).pow 1).aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards [h.1] with y hy
    rw [pow_one,compress,kernel_pack x (show 0 ≤ y+4 by linarith)]
    push_cast
    congr 1
    ring
  rw [he]
  exact h.2 x hx

theorem release_compress (h : realSolves ρ L μ) : release (μ.map compress) = μ := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [release,ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map,
    Measure.map_map unpack_measurable compress_continuous.measurable]
  have he : (unpack ∘ compress) =ᵐ[(μ : Measure ℝ)] id := by
    filter_upwards [h.1] with y hy
    rw [Function.comp_apply,compress,unpack_pack (by linarith : 0 ≤ y+4),add_sub_cancel_right,id]
  rw [Measure.map_congr he,Measure.map_id]

theorem real_unique {ξ : RealLaw} (hr : 0 ≤ ρ) (hμ : realSolves ρ L μ)
    (hξ : realSolves ρ L ξ) : μ = ξ := by
  rw [← release_compress hμ,← release_compress hξ,
    compact_unique hr (compress_solves hμ) (compress_solves hξ)]

theorem release_tendsto {μ : ℕ → CompactLaw} (h : solves ρ L ν)
    (hu : Tendsto μ atTop (𝓝 ν)) :
    Tendsto (fun n => release (μ n)) atTop (𝓝 (release ν)) := by
  apply tendsto_of_forall_isOpen_le_liminf_nat'
  intro U hU
  have ho : IsOpen ((unpack ⁻¹' U) \ ({0} : Set Segment)) := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    have hc : ContinuousAt unpack z :=
      (continuous_subtype_val.continuousAt.inv₀ (positive_coordinate hz.2).ne').sub
        continuousAt_const
    exact inter_mem (hc.preimage_mem_nhds (hU.mem_nhds hz.1))
      (isClosed_singleton.isOpen_compl.mem_nhds hz.2)
  have hl := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hu ho
  rw [measure_sdiff_null (no_escape h)] at hl
  simp only [release,ProbabilityMeasure.toMeasure_map,
    Measure.map_apply unpack_measurable hU.measurableSet]
  exact hl.trans (liminf_le_liminf (Eventually.of_forall fun i => measure_mono sdiff_subset))

theorem release_packed {d : ℕ} {a b t₀ : ℝ} {l : Idx d} (p : Observation d a b l t₀) :
    release (packed p) = zeros p := by
  apply ProbabilityMeasure.toMeasure_injective
  ext s hs
  rw [release,ProbabilityMeasure.toMeasure_map,Measure.map_apply unpack_measurable hs]
  simp only [packed,zeros,atoms,ProbabilityMeasure.coe_mk,Measure.smul_apply,
    Measure.finsetSum_apply,Measure.dirac_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have h : pack (p.roots i) ∈ unpack ⁻¹' s ↔ p.roots i - 4 ∈ s := by
    change unpack (pack (p.roots i)) ∈ s ↔ _
    rw [unpack_pack (interval_positive (p.placement i)).le]
  by_cases h' : p.roots i - 4 ∈ s
  · rw [indicator_of_mem (h.mpr h'),indicator_of_mem h']; rfl
  · rw [indicator_of_notMem (mt h.mp h'),indicator_of_notMem h']

end PolynomialEigenfunctionZeros

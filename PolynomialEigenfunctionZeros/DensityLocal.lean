module

public import PolynomialEigenfunctionZeros.DensityClassification

/-! Three different local density profiles at the meeting point of the two intervals. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros
open Filter Topology Set MeasureTheory
open scoped Real

variable {μ : RealLaw} {r t L x : ℝ}

theorem zeroBoundary_four (hr : 0 ≤ r) (h : realSolves r L μ) : zeroBoundary μ 4 = 0 := by
  have hu := residue_limit μ 0
  simp only [measureReal_def,atomless hr h,ENNReal.toReal_zero,Complex.ofReal_zero,zero_add] at hu
  have hl := (zeroBoundary_limit h 4).comp (upper_approach 4)
  apply tendsto_nhds_unique hl
  simpa [Function.comp_def,zeroBranch,mul_assoc] using
    ((increment_limit.const_add (4:ℂ)).mul hu)

def fourScale (r : ℝ) (μ : RealLaw) (x : ℝ) :=
  4*x*π^2*((3*(zeroBoundary μ x).re-(3*x+4*r))^2+(zeroBoundary μ x).im^2)^2

theorem fourScale_limit (hr : 0 ≤ r) (h : realSolves r L μ) :
    Tendsto (fourScale r μ) (𝓝 4) (𝓝 (4096*(r+3)^4*π^2)) := by
  have hc := zeroBoundary_continuous h
  have hc' : Continuous (fourScale r μ) := by unfold fourScale; fun_prop
  convert hc'.tendsto 4 using 2
  rw [fourScale,zeroBoundary_four hr h]
  simp
  ring

theorem fourScale_density (h : realSolves r L μ) (hp : 0 < zeroDensity μ x) :
    (zeroDensity μ x)^2 * (x-4) * fourScale r μ x = edgeQuadratic r L x := by
  have hn : (zeroBoundary μ x).im ≠ 0 := by intro he; simp [zeroDensity,he] at hp
  have hz := boundary_discr h ((pair_alternative
    (zeroCubic_monic (zeroBoundary_root h x))).resolve_left hn)
  have h₁ : x ≠ 0 := by intro he; simp [zeroDensity,he] at hp
  have h₂ : x-4 ≠ 0 := by intro he; simp [zeroDensity,he] at hp
  unfold zeroDensity fourScale
  unfold zeroDiscriminant at hz
  field_simp
  linear_combination hz

theorem density_four_singular (h : RankedLaw r t μ) (hne : quantile r t ≠ 4) :
    Tendsto (fun x : ℝ => Real.sqrt |x-4| * zeroDensity μ x)
      (𝓝[{x | (x-4)*(quantile r t-4) < 0}] 4)
      (𝓝 (Real.sqrt |quantile r t-4|/(4*π*Real.sqrt (r+3)))) := by
  let L := quantile r t
  have hr := h.nonnegative
  have hn : L-4 ≠ 0 := sub_ne_zero.mpr hne
  have hc : Continuous (edgeQuadratic r L) := by unfold edgeQuadratic; fun_prop
  have hs : 0 < 4096*(r+3)^4*π^2 := by positivity
  have hz : (L-4)*edgeQuadratic r L 4 < 0 := by
    rw [edge_at_four]
    linarith only [show 0 < (L-4)^2*(r+3)^3 by positivity]
  have ht := (((hc.tendsto 4).div (fourScale_limit hr h.equation) hs.ne').abs).sqrt
  have he : Real.sqrt |edgeQuadratic r L 4 / (4096*(r+3)^4*π^2)| =
      Real.sqrt |L-4|/(4*π*Real.sqrt (r+3)) := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [Real.sq_sqrt (by positivity),edge_at_four,abs_div,abs_mul,abs_mul,
      abs_of_pos hs,abs_of_pos (by positivity : 0 < (r+3)^3),
      div_pow,Real.sq_sqrt (by positivity),mul_pow,Real.sq_sqrt (by positivity)]
    norm_num
    field_simp
    ring
  rw [he] at ht
  apply (ht.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (((hc.tendsto 4).const_mul (L-4)).eventually (gt_mem_nhds hz)),
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (show (0:ℝ)<4 by norm_num)),
    mem_nhdsWithin_of_mem_nhds ((fourScale_limit hr h.equation).eventually_ne hs.ne')]
    with x hx hh hx' hh'
  have hg : (x-4)*(L-4) < 0 := hx
  have hp : 0 < zeroDensity μ x := by
    rw [zeroDensity_iff_discr h]
    refine ⟨hx',?_⟩
    change -x*(x-4)*edgeQuadratic r L x < 0
    rw [mul_assoc,cut_mul_neg (neg_lt_zero.mpr hx')]
    rcases mul_neg_iff.mp hg with hh'|hh' <;> rcases mul_neg_iff.mp hh with hs'|hs'
    · linarith
    · exact mul_pos hh'.1 hs'.2
    · exact mul_pos_of_neg_of_neg hh'.1 hs'.2
    · linarith
  dsimp only [Pi.div_apply]
  rw [← fourScale_density h.equation hp, mul_div_cancel_right₀ _ hh',abs_mul,
    abs_of_nonneg (sq_nonneg _),Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hp.le,mul_comm]

def flatSlope (r x : ℝ) := (r+2)^3*(27*(r+2)*x-4*r^3)

theorem flatSlope_four (r : ℝ) :
    flatSlope r 4 = 4*(r+2)^3*(6-r)*(r+3)^2 := by unfold flatSlope; ring

theorem density_four_regular (h : RankedLaw r t μ) (hf : quantile r t = 4) (hr' : r < 6) :
    Tendsto (zeroDensity μ) (𝓝[≠] 4)
      (𝓝 (Real.sqrt ((6-r)*(r+2)^3)/(32*π*(r+3)))) := by
  have hr := h.nonnegative
  have hz : 0 < 6-r := sub_pos.mpr hr'
  have hc : Continuous (flatSlope r) := by unfold flatSlope; fun_prop
  have hs : 0 < 4096*(r+3)^4*π^2 := by positivity
  have ht := ((hc.tendsto 4).div (fourScale_limit hr h.equation) hs.ne').sqrt
  have he : Real.sqrt (flatSlope r 4 / (4096*(r+3)^4*π^2)) =
      Real.sqrt ((6-r)*(r+2)^3)/(32*π*(r+3)) := by
    rw [flatSlope_four]
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [Real.sq_sqrt (by positivity),div_pow,Real.sq_sqrt (by positivity)]
    field_simp
    ring
  rw [he] at ht
  apply (ht.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (lt_mem_nhds ((flatRoot_below hr).mpr hr')),mem_nhdsWithin_of_mem_nhds
    ((fourScale_limit hr h.equation).eventually_ne hs.ne')] with x hx hx' hh
  have hn : x-4 ≠ 0 := sub_ne_zero.mpr hx
  have hp : 0 < zeroDensity μ x := by
    rw [zeroDensity_iff_cut h,hf,(cuts_flat hr).1,(cuts_flat hr).2]
    rcases lt_or_gt_of_ne (show x ≠ 4 from hx) with h'|h'
    · exact Or.inl ⟨hx',h'⟩
    exact Or.inr (max_lt h' hx')
  have hq := fourScale_density h.equation hp
  rw [hf,edge_flat] at hq
  have hu : flatSlope r x / fourScale r μ x = zeroDensity μ x ^ 2 := by
    apply (div_eq_iff hh).mpr
    apply mul_right_cancel₀ hn
    unfold flatSlope
    linear_combination -hq
  dsimp only [Pi.div_apply]
  rw [hu, Real.sqrt_sq hp.le]

theorem density_four_critical (h : RankedLaw 6 0 μ) :
    Tendsto (fun x : ℝ => zeroDensity μ x / Real.sqrt (x-4)) (𝓝[>] 4)
      (𝓝 (1/(9*Real.sqrt 3*π))) := by
  have hf : quantile 6 0 = 4 := by rw [quantile_zero (by norm_num),lower_flat le_rfl]
  have hs : 0 < 4096*((6:ℝ)+3)^4*π^2 := by positivity
  have ht := ((tendsto_const_nhds (x := (27*8^4:ℝ))).div
    (fourScale_limit h.nonnegative h.equation) hs.ne').sqrt
  have he : Real.sqrt (27*8^4 / (4096*((6:ℝ)+3)^4*π^2)) = 1/(9*Real.sqrt 3*π) := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [Real.sq_sqrt (by positivity),div_pow,mul_pow,mul_pow,Real.sq_sqrt (by norm_num)]
    field_simp
    ring
  rw [he] at ht
  apply (ht.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    ((fourScale_limit h.nonnegative h.equation).eventually_ne hs.ne')] with x hx hh
  have hx' : 0 < x-4 := sub_pos.mpr hx
  have hp : 0 < zeroDensity μ x := by
    rw [zeroDensity_iff_cut h,hf,(cuts_flat h.nonnegative).2]
    right
    norm_num [flatRoot]
    exact hx
  have hq := fourScale_density h.equation hp
  rw [hf,edge_flat] at hq
  dsimp only [Pi.div_apply]
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [Real.sq_sqrt (div_nonneg (by positivity)
    (show 0 ≤ fourScale 6 μ x by unfold fourScale; have : 0 < x := (by linarith); positivity)),
    div_pow,Real.sq_sqrt hx'.le,div_eq_div_iff hh hx'.ne']
  apply mul_right_cancel₀ hx'.ne'
  linear_combination -hq

end PolynomialEigenfunctionZeros

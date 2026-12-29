module

public import PolynomialEigenfunctionZeros.DensityPoisson
public import Mathlib.MeasureTheory.Measure.WithDensity

/-! Recovering the entire limiting zero measure from the cubic boundary value. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros
open Filter Topology Set MeasureTheory
open scoped Real ENNReal

def zeroDensity (μ : RealLaw) (x : ℝ) := -(zeroBoundary μ x).im / (x*(x-4)) / π

variable {μ : RealLaw} {r L a b : ℝ}

theorem zeroDensity_measurable (h : realSolves r L μ) : Measurable (zeroDensity μ) := by
  exact (((Complex.continuous_im.comp (zeroBoundary_continuous h)).measurable.neg).div
    (by fun_prop)).div_const _

theorem zeroDensity_continuous (h : realSolves r L μ) {x : ℝ} (hx : x ≠ 0) (hx' : x ≠ 4) :
    ContinuousAt (zeroDensity μ) x :=
  ((Complex.continuous_im.comp (zeroBoundary_continuous h)).continuousAt.neg.div
    (show ContinuousAt (fun y : ℝ => y*(y-4)) x by fun_prop)
    (mul_ne_zero hx (sub_ne_zero.mpr hx'))).div_const _

theorem inversion_joint_limit (h : realSolves r L μ) {x : ℝ} (hx : x ≠ 0) (hx' : x ≠ 4)
    {u : ℕ → ℝ} {j : ℕ → ℕ} (hu : Tendsto u atTop (𝓝 x)) (hj : Tendsto j atTop atTop) :
    Tendsto (fun n => inversionAverage (zeroXLaw μ) (j n) (u n)) atTop
      (𝓝 (zeroDensity μ x)) := by
  let z := fun n => (u n:ℂ) + increment (j n)
  have hz : Tendsto z atTop (𝓝 (x:ℂ)) := by
    simpa [z,Function.comp_def] using ((Complex.continuous_ofReal.tendsto _).comp hu).add
      (increment_limit.comp hj)
  have hp : ∀ n, z n ∈ upperRegion := fun n => by
    simpa [z,upperRegion,increment] using step_pos (j n)
  have hd : (x:ℂ)*((x:ℂ)-4) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hx) (sub_ne_zero.mpr (by exact_mod_cast hx'))
  have hw := ((zeroBoundary_limit h x).comp
    (tendsto_nhdsWithin_iff.mpr ⟨hz,Eventually.of_forall hp⟩)).div
      (hz.mul (hz.sub_const 4)) hd
  have hlim := ((Complex.continuous_im.tendsto _).comp hw).neg.div_const Real.pi
  have he : (zeroBoundary μ x / ((x:ℂ)*((x:ℂ)-4))).im =
      (zeroBoundary μ x).im / (x*(x-4)) := by
    rw [← Complex.ofReal_ofNat 4, ← Complex.ofReal_sub, ← Complex.ofReal_mul,
      Complex.div_ofReal_im]
  rw [he,← neg_div] at hlim
  apply hlim.congr'
  refine Eventually.of_forall fun n => ?_
  have ha := upperRegion_away (hp n)
  have hm : z n * (z n - 4) ≠ 0 := mul_ne_zero (by simpa using ha 0 le_rfl)
    (sub_ne_zero.mpr (by simpa using ha 4 (by norm_num)))
  dsimp only [Function.comp_def,zeroBranch,Pi.div_apply]
  rw [mul_div_cancel_left₀ _ hm, inversionAverage,zeroXLaw_cauchy]

theorem zeroDensity_nonnegative (h : realSolves r L μ) (x : ℝ) : 0 ≤ zeroDensity μ x := by
  by_cases hx : x = 0
  · simp [hx,zeroDensity]
  by_cases hx' : x = 4
  · simp [hx',zeroDensity]
  exact ge_of_tendsto (inversion_joint_limit h hx hx' tendsto_const_nhds tendsto_id)
    (Eventually.of_forall fun n => inversionAverage_nonneg _ n x)

theorem inversion_bounded (h : realSolves r L μ) (hs : ∀ x ∈ Icc a b, x ≠ 0 ∧ x ≠ 4) :
    ∃ M : ℝ, ∀ᶠ n in atTop, ∀ x ∈ Icc a b, ‖inversionAverage (zeroXLaw μ) n x‖ ≤ M := by
  by_contra hn
  push Not at hn
  have hu (k : ℕ) : ∃ n : ℕ, k ≤ n ∧
      ∃ x ∈ Icc a b, k < ‖inversionAverage (zeroXLaw μ) n x‖ := by
    obtain ⟨n,⟨x,hx,hv⟩,hn'⟩ :=
      ((hn (k:ℝ)).and_eventually (eventually_ge_atTop k)).exists
    exact ⟨n,hn',x,hx,hv⟩
  choose j hj u hu' hv using hu
  obtain ⟨x,hx,φ,hφ,hlim⟩ := isCompact_Icc.tendsto_subseq hu'
  have hj' := tendsto_atTop_mono hj tendsto_id
  have hh := (inversion_joint_limit h (hs x hx).1 (hs x hx).2 hlim
    (hj'.comp hφ.tendsto_atTop)).norm
  have ht := tendsto_natCast_atTop_atTop (R := ℝ) |>.comp hφ.tendsto_atTop
  have hu'' := ht.eventually (eventually_gt_atTop (‖zeroDensity μ x‖+1))
  obtain ⟨n,hn₁,hn₂⟩ := (hu''.and (hh.eventually
    (gt_mem_nhds (show ‖zeroDensity μ x‖ < ‖zeroDensity μ x‖+1 by linarith)))).exists
  exact (hv (φ n)).not_ge (le_trans (le_of_lt hn₂) (le_of_lt hn₁))

theorem inversion_local (hr : 0 ≤ r) (h : realSolves r L μ)
    (hab : a < b) (hs : ∀ x ∈ Icc a b, x ≠ 0 ∧ x ≠ 4) :
    (zeroXLaw μ : Measure ℝ).real (Ioc a b) = ∫ x in Ioc a b, zeroDensity μ x := by
  obtain ⟨M,hM⟩ := inversion_bounded h hs
  apply tendsto_nhds_unique (inversion_mass (zeroXLaw μ) hab
    (zeroXLaw_atomless hr h _) (zeroXLaw_atomless hr h _))
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => M)
  · refine Eventually.of_forall fun n => ?_
    apply Continuous.aestronglyMeasurable
    apply continuous_iff_continuousAt.mpr
    intro x
    have hp : 0 < ((x:ℂ)+increment n).im := by simpa [increment] using step_pos n
    exact ((Complex.continuous_im.continuousAt.comp ((cauchy_continuous_upper _ hp).comp
      (f := fun y : ℝ => (y:ℂ)+increment n) (by fun_prop))).neg).div_const _
  · filter_upwards [hM] with n hn
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact hn x (Ioc_subset_Icc_self hx)
  · exact integrable_const _
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    obtain ⟨h₁,h₂⟩ := hs x (Ioc_subset_Icc_self hx)
    exact inversion_joint_limit h h₁ h₂ tendsto_const_nhds tendsto_id

theorem measure_ext_off_two {ν ξ : Measure ℝ} [IsLocallyFiniteMeasure ν]
    (hν : ∀ x, ν {x} = 0) (hξ : ∀ x, ξ {x} = 0)
    (h : ∀ a b : ℝ, a < b → (∀ x ∈ Icc a b, x ≠ 0 ∧ x ≠ 4) →
      ν (Ioc a b) = ξ (Ioc a b)) : ν = ξ := by
  have h₀ (a b : ℝ) (hab : a < b) (hs : ∀ x ∈ Ioo a b, x ≠ 0 ∧ x ≠ 4) :
      ν (Ioc a b) = ξ (Ioc a b) := by
    let S := fun n => Ioc (a+step n) (b-step n)
    have hm : Monotone S := by
      intro i j hij
      have hle : step j ≤ step i := by
        unfold step
        rw [inv_le_inv₀ (by positivity) (by positivity)]
        exact add_le_add_left (by exact_mod_cast hij) _
      exact Ioc_subset_Ioc (by linarith) (by linarith)
    have he : Ioo a b = ⋃ n, S n := by
      ext x
      rw [mem_iUnion]
      constructor
      · rintro ⟨hx,hy⟩
        obtain ⟨n,hn,hn'⟩ := ((step_limit.eventually (gt_mem_nhds (sub_pos.mpr hx))).and
          (step_limit.eventually (gt_mem_nhds (sub_pos.mpr hy)))).exists
        exact ⟨n,by exact ⟨by linarith,by linarith⟩⟩
      · rintro ⟨n,hx,hy⟩
        exact ⟨by linarith [step_pos n],by linarith [step_pos n]⟩
    have heq : ν (Ioo a b) = ξ (Ioo a b) := by
      rw [he,hm.measure_iUnion,hm.measure_iUnion]
      apply iSup_congr
      intro n
      by_cases hn : a+step n < b-step n
      · exact h _ _ hn fun x hx =>
          hs x ⟨by linarith [hx.1,step_pos n],by linarith [hx.2,step_pos n]⟩
      · simp [S,Ioc_eq_empty_of_le (le_of_not_gt hn)]
    have hd : Disjoint (Ioo a b) {b} := by simp
    rw [← Ioo_union_right hab,measure_union hd (measurableSet_singleton _),
      measure_union hd (measurableSet_singleton _),hν,hξ,heq]
  have hj {x y z : ℝ} (hxy : x < y) (hyz : y < z) (hp : ν (Ioc x y) = ξ (Ioc x y))
      (hq : ν (Ioc y z) = ξ (Ioc y z)) : ν (Ioc x z) = ξ (Ioc x z) := by
    have hd : Disjoint (Ioc x y) (Ioc y z) := disjoint_left.mpr fun _ h₁ h₂ =>
      h₂.1.not_ge h₁.2
    rw [← Ioc_union_Ioc_eq_Ioc hxy.le hyz.le,measure_union hd measurableSet_Ioc,
      measure_union hd measurableSet_Ioc,hp,hq]
  have h₁ (x y : ℝ) (hxy : x < y) (hxy' : 0 ∉ Ioo x y) : ν (Ioc x y) = ξ (Ioc x y) := by
    by_cases hc : 4 ∈ Ioo x y
    · exact hj hc.1 hc.2 (h₀ _ _ hc.1 fun u hu =>
        ⟨fun h => hxy' (h ▸ (show u ∈ Ioo x y from ⟨hu.1,hu.2.trans hc.2⟩)), hu.2.ne⟩)
        (h₀ _ _ hc.2 fun u hu => ⟨by linarith [hu.1],hu.1.ne'⟩)
    exact h₀ _ _ hxy fun u hu => ⟨fun h => hxy' (h ▸ hu),fun h => hc (h ▸ hu)⟩
  apply Measure.ext_of_Ioc
  intro x y hxy
  by_cases hc : 0 ∈ Ioo x y
  · exact hj hc.1 hc.2 (h₁ _ _ hc.1 (fun h => lt_irrefl _ h.2))
      (h₁ _ _ hc.2 (fun h => lt_irrefl _ h.1))
  exact h₁ _ _ hxy hc

theorem zeroXLaw_density (hr : 0 ≤ r) (h : realSolves r L μ) :
    (zeroXLaw μ : Measure ℝ) = volume.withDensity (fun x => ENNReal.ofReal (zeroDensity μ x)) := by
  apply measure_ext_off_two (zeroXLaw_atomless hr h)
    (fun x => withDensity_absolutelyContinuous _ _ (measure_singleton x))
  intro a b hab hs
  have hc : ContinuousOn (zeroDensity μ) (Icc a b) := fun x hx =>
    (zeroDensity_continuous h (hs x hx).1 (hs x hx).2).continuousWithinAt
  rw [withDensity_apply _ measurableSet_Ioc,
    ← ofReal_integral_eq_lintegral_ofReal (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (Eventually.of_forall (zeroDensity_nonnegative h)),
    ← inversion_local hr h hab hs, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem zeroXLaw_ac (hr : 0 ≤ r) (h : realSolves r L μ) :
    (zeroXLaw μ : Measure ℝ) ≪ volume := by
  rw [zeroXLaw_density hr h]
  exact withDensity_absolutelyContinuous _ _

end PolynomialEigenfunctionZeros

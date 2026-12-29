module

public import PolynomialEigenfunctionZeros.VerticalLimits
public import PolynomialEigenfunctionZeros.DensityInversion

/-! Poisson inversion as a right limit through all real heights. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros
open Filter Topology Set MeasureTheory
open scoped Real

def poissonAverage (ν : RealLaw) (η : ℝ) (x : ℝ) :=
  -(cauchy ν (x+vertical η)).im/π

theorem poissonAverage_eq (ν : RealLaw) {η : ℝ} (hη : 0 < η) (x : ℝ) :
    poissonAverage ν η x =
      ∫ u, inversionKernel η x u ∂(ν : Measure ℝ) := by
  have hi : Integrable (fun u : ℝ => ((x:ℂ)+vertical η-u)⁻¹) (ν : Measure ℝ) := by
    refine Integrable.of_bound (by fun_prop) (1/η) (Eventually.of_forall fun u => ?_)
    rw [norm_inv,← one_div]
    apply one_div_le_one_div_of_le hη
    simpa [vertical] using Complex.im_le_norm ((x:ℂ)+vertical η-u)
  have him := Complex.imCLM.integral_comp_comm hi
  change (∫ u : ℝ, ((x+vertical η-(u:ℂ))⁻¹).im ∂(ν : Measure ℝ)) =
    (cauchy ν (x+vertical η)).im at him
  rw [poissonAverage,← him,← integral_neg,← integral_div]
  apply integral_congr_ae
  refine Eventually.of_forall fun u => ?_
  simp [Complex.inv_im, Complex.normSq_apply, vertical, inversionKernel, sq,neg_div]

theorem poissonAverage_nonneg (ν : RealLaw) {η : ℝ} (hη : 0 < η) (x : ℝ) :
    0 ≤ poissonAverage ν η x := by
  rw [poissonAverage_eq ν hη]
  exact integral_nonneg (fun u => (inversionKernel_pos hη x u).le)

theorem poissonAverage_integral (ν : RealLaw) {a b : ℝ} (hab : a ≤ b) {η : ℝ} (hη : 0 < η) :
    ∫ x in Ioc a b, poissonAverage ν η x =
      ∫ u, (Real.arctan ((b-u)/η)-Real.arctan ((a-u)/η))/π ∂(ν : Measure ℝ) := by
  have hi : Integrable (Function.uncurry (inversionKernel η))
      ((volume.restrict (Ioc a b)).prod (ν : Measure ℝ)) := by
    refine Integrable.of_bound ?_ ((1/η)/π)
      (Eventually.of_forall fun p => inversionKernel_bound hη p.1 p.2)
    unfold Function.uncurry inversionKernel
    apply Continuous.aestronglyMeasurable
    exact (Continuous.div continuous_const (by fun_prop) (fun x => by positivity)).div_const _
  simp_rw [poissonAverage_eq ν hη]
  rw [integral_integral_swap hi]
  simp_rw [inversionKernel_integral hη hab]

theorem poissonAverage_step (ν : RealLaw) (n : ℕ) :
    poissonAverage ν (step n) = inversionAverage ν n := rfl

theorem poisson_angle_limit {a b u : ℝ} (hab : a < b) (ha : u ≠ a) (hb : u ≠ b) :
    Tendsto (fun η => (Real.arctan ((b-u)/η)-Real.arctan ((a-u)/η))/π) (𝓝[>] (0:ℝ))
      (𝓝 ((Ioc a b).indicator (1 : ℝ → ℝ) u)) := by
  have ht := tendsto_inv_nhdsGT_zero (𝕜 := ℝ)
  have hp (c : ℝ) (hc : u < c) :
      Tendsto (fun η => Real.arctan ((c-u)/η)) (𝓝[>] (0:ℝ)) (𝓝 (π/2)) := by
    simp only [div_eq_mul_inv]
    exact (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp
      (ht.const_mul_atTop (sub_pos.mpr hc))
  have hn (c : ℝ) (hc : c < u) :
      Tendsto (fun η => Real.arctan ((c-u)/η)) (𝓝[>] (0:ℝ)) (𝓝 (-(π/2))) := by
    simp only [div_eq_mul_inv]
    exact (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atBot).comp
      (ht.const_mul_atTop_of_neg (sub_neg.mpr hc))
  rcases ha.lt_or_gt with h|h
  · rw [indicator_of_notMem (show u ∉ Ioc a b from fun hh => h.not_gt hh.1)]
    simpa using ((hp b (h.trans hab)).sub (hp a h)).div_const π
  rcases hb.lt_or_gt with k|k
  · rw [indicator_of_mem (show u ∈ Ioc a b from ⟨h,k.le⟩), Pi.one_apply]
    convert ((hp b k).sub (hn a h)).div_const π using 2
    field_simp
    ring
  · simpa [k.not_ge] using ((hn b k).sub (hn a h)).div_const π

theorem poisson_mass (ν : RealLaw) {a b : ℝ} (hab : a < b)
    (ha : (ν : Measure ℝ) {a} = 0) (hb : (ν : Measure ℝ) {b} = 0) :
    Tendsto (fun η => ∫ x in Ioc a b, poissonAverage ν η x) (𝓝[>] (0:ℝ))
      (𝓝 ((ν : Measure ℝ).real (Ioc a b))) := by
  let f := fun η u : ℝ => (Real.arctan ((b-u)/η)-Real.arctan ((a-u)/η))/π
  have ht : Tendsto (fun η => ∫ u, f η u ∂(ν : Measure ℝ)) (𝓝[>] (0:ℝ))
      (𝓝 ((ν : Measure ℝ).real (Ioc a b))) := by
    rw [← integral_indicator_one measurableSet_Ioc]
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ))
    · exact Eventually.of_forall fun _ => by unfold f; fun_prop
    · refine Eventually.of_forall fun η => Eventually.of_forall fun u => ?_
      rw [Real.norm_eq_abs, abs_div, abs_of_pos Real.pi_pos, div_le_one Real.pi_pos, abs_le]
      constructor <;> linarith [Real.arctan_lt_pi_div_two ((a-u)/η),
        Real.arctan_lt_pi_div_two ((b-u)/η), Real.neg_pi_div_two_lt_arctan ((a-u)/η),
        Real.neg_pi_div_two_lt_arctan ((b-u)/η)]
    · exact integrable_const _
    · have h₁ : ∀ᵐ u ∂(ν : Measure ℝ), u ≠ a := by simpa [ae_iff] using ha
      have h₂ : ∀ᵐ u ∂(ν : Measure ℝ), u ≠ b := by simpa [ae_iff] using hb
      filter_upwards [h₁,h₂] with u hu hv
      exact poisson_angle_limit hab hu hv
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with η hη
  exact (poissonAverage_integral ν hab.le hη).symm

variable {μ : RealLaw} {r L a b : ℝ}

theorem poisson_joint_limit (h : realSolves r L μ) {x : ℝ} (hx : x ≠ 0) (hx' : x ≠ 4)
    {ι : Type*} {F : Filter ι} {u j : ι → ℝ} (hu : Tendsto u F (𝓝 x)) (hj : Tendsto j F (𝓝[>] 0)) :
    Tendsto (fun n => poissonAverage (zeroXLaw μ) (j n) (u n)) F
      (𝓝 (zeroDensity μ x)) := by
  let z := fun n => (u n:ℂ) + vertical (j n)
  have hz : Tendsto z F (𝓝 (x:ℂ)) := by
    simpa [z,Function.comp_def] using ((Complex.continuous_ofReal.tendsto _).comp hu).add
      (vertical_limit.comp hj)
  have hp : ∀ᶠ n in F, z n ∈ upperRegion := by
    filter_upwards [hj.eventually self_mem_nhdsWithin] with n hn
    simpa [z,upperRegion,vertical] using (show 0 < j n from hn)
  have hd : (x:ℂ)*((x:ℂ)-4) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hx) (sub_ne_zero.mpr (by exact_mod_cast hx'))
  have hw := ((zeroBoundary_limit h x).comp
    (tendsto_nhdsWithin_iff.mpr ⟨hz,hp⟩)).div
      (hz.mul (hz.sub_const 4)) hd
  have hlim := ((Complex.continuous_im.tendsto _).comp hw).neg.div_const Real.pi
  have he : (zeroBoundary μ x / ((x:ℂ)*((x:ℂ)-4))).im =
      (zeroBoundary μ x).im / (x*(x-4)) := by
    rw [← Complex.ofReal_ofNat 4, ← Complex.ofReal_sub, ← Complex.ofReal_mul,
      Complex.div_ofReal_im]
  rw [he,← neg_div] at hlim
  apply hlim.congr'
  filter_upwards [hp] with n hn
  have ha := upperRegion_away hn
  have hm : z n * (z n - 4) ≠ 0 := mul_ne_zero (by simpa using ha 0 le_rfl)
    (sub_ne_zero.mpr (by simpa using ha 4 (by norm_num)))
  dsimp only [Function.comp_def,zeroBranch,Pi.div_apply]
  rw [mul_div_cancel_left₀ _ hm, poissonAverage,zeroXLaw_cauchy]

theorem poisson_bounded (h : realSolves r L μ) (hs : ∀ x ∈ Icc a b, x ≠ 0 ∧ x ≠ 4) :
    ∃ M : ℝ, ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ x ∈ Icc a b, ‖poissonAverage (zeroXLaw μ) η x‖ ≤ M := by
  by_contra hn
  push Not at hn
  have hu (k : ℕ) : ∃ η : ℝ, η ∈ Ioo (0:ℝ) (step k) ∧
      ∃ x ∈ Icc a b, k < ‖poissonAverage (zeroXLaw μ) η x‖ := by
    have ht : ∀ᶠ η in 𝓝[>] (0:ℝ), η ∈ Ioo (0:ℝ) (step k) :=
      Ioo_mem_nhdsGT (step_pos k)
    obtain ⟨η,⟨x,hx,hv⟩,hη⟩ := ((hn (k:ℝ)).and_eventually ht).exists
    exact ⟨η,hη,x,hx,hv⟩
  choose j hj u hu' hv using hu
  obtain ⟨x,hx,φ,hφ,hlim⟩ := isCompact_Icc.tendsto_subseq hu'
  have hj' : Tendsto j atTop (𝓝[>] (0:ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds step_limit
      (fun i => (hj i).1.le) (fun i => (hj i).2.le),Eventually.of_forall fun i => (hj i).1⟩
  have hh := (poisson_joint_limit h (hs x hx).1 (hs x hx).2 hlim
    (hj'.comp hφ.tendsto_atTop)).norm
  have ht := tendsto_natCast_atTop_atTop (R := ℝ) |>.comp hφ.tendsto_atTop
  have hu'' := ht.eventually (eventually_gt_atTop (‖zeroDensity μ x‖+1))
  obtain ⟨n,hn₁,hn₂⟩ := (hu''.and (hh.eventually
    (gt_mem_nhds (show ‖zeroDensity μ x‖ < ‖zeroDensity μ x‖+1 by linarith)))).exists
  exact (hv (φ n)).not_ge (le_trans (le_of_lt hn₂) (le_of_lt hn₁))

theorem poisson_density_limit (h : realSolves r L μ)
    (hs : ∀ x ∈ Icc a b, x ≠ 0 ∧ x ≠ 4) :
    Tendsto (fun η => ∫ x in Ioc a b, poissonAverage (zeroXLaw μ) η x)
      (𝓝[>] (0:ℝ)) (𝓝 (∫ x in Ioc a b, zeroDensity μ x)) := by
  obtain ⟨M,hM⟩ := poisson_bounded h hs
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => M)
  · filter_upwards [self_mem_nhdsWithin] with η hη
    apply Continuous.aestronglyMeasurable
    apply continuous_iff_continuousAt.mpr
    intro x
    have hp : 0 < ((x:ℂ)+vertical η).im := by simpa [vertical] using (show 0 < η from hη)
    exact ((Complex.continuous_im.continuousAt.comp ((cauchy_continuous_upper _ hp).comp
      (f := fun y : ℝ => (y:ℂ)+vertical η) (by fun_prop))).neg).div_const _
  · filter_upwards [hM] with η hη
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact hη x (Ioc_subset_Icc_self hx)
  · exact integrable_const _
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    obtain ⟨h₁,h₂⟩ := hs x (Ioc_subset_Icc_self hx)
    exact poisson_joint_limit h h₁ h₂ tendsto_const_nhds tendsto_id

theorem poisson_local (hr : 0 ≤ r) (h : realSolves r L μ)
    (hab : a < b) (hs : ∀ x ∈ Icc a b, x ≠ 0 ∧ x ≠ 4) :
    (zeroXLaw μ : Measure ℝ).real (Ioc a b) = ∫ x in Ioc a b, zeroDensity μ x :=
  tendsto_nhds_unique (poisson_mass (zeroXLaw μ) hab
    (zeroXLaw_atomless hr h _) (zeroXLaw_atomless hr h _)) (poisson_density_limit h hs)

end PolynomialEigenfunctionZeros

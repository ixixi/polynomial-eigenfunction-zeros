module

public import PolynomialEigenfunctionZeros.DensityCurve

/-! Boundary limits for a continuous branch of a monic cubic. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros
open Filter Topology Set MeasureTheory

theorem cubic_cluster {ι : Type} {l : Filter ι} [l.NeBot]
    {A B C f : ι → ℂ} {a b c : ℂ} (ha : Tendsto A l (𝓝 a))
    (hb : Tendsto B l (𝓝 b)) (hc : Tendsto C l (𝓝 c))
    (he : ∀ᶠ z in l, f z ^ 3 - A z * f z ^ 2 - B z * f z - C z = 0) :
    ∃ w, MapClusterPt w l f := by
  by_contra hn
  have ht : Tendsto (fun z => ‖f z‖) l atTop := by
    apply tendsto_atTop.mpr
    intro R
    by_contra hh
    have hm : ∃ᶠ z in l, f z ∈ Metric.closedBall 0 R := by
      apply (not_eventually.mp hh).mono
      intro z hz
      simpa using (lt_of_not_ge hz).le
    obtain ⟨w,_,hw⟩ := (isCompact_closedBall _ _).exists_mapClusterPt_of_frequently hm
    exact hn ⟨w,hw⟩
  have hi : Tendsto (fun z => (f z)⁻¹) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa [Function.comp_def] using tendsto_inv_atTop_zero.comp ht
  have hl := (((ha.mul hi).add (hb.mul (hi.pow 2))).add (hc.mul (hi.pow 3)))
  have hx : a*0+b*0^2+c*0^3 = (1:ℂ) := by
    apply tendsto_nhds_unique hl
    apply tendsto_const_nhds.congr'
    filter_upwards [he,ht.eventually (eventually_gt_atTop 0)] with z hz hz'
    have hf : f z ≠ 0 := norm_pos_iff.mp hz'
    field_simp
    linear_combination hz
  simp at hx

def upperRegion : Set ℂ := {z | 0 < z.im}

theorem upperRegion_away {z : ℂ} (hz : z ∈ upperRegion) : away z := by
  intro u _ he
  have : 0 < z.im := hz
  simp [he] at this

theorem upper_approach (x : ℝ) :
    Tendsto (fun n => (x:ℂ)+increment n) atTop (𝓝[upperRegion] (x:ℂ)) := by
  rw [tendsto_nhdsWithin_iff]
  exact ⟨by simpa using increment_limit.const_add (x:ℂ),
    Eventually.of_forall fun n => by simpa [upperRegion,increment] using step_pos n⟩

theorem cauchy_continuous_upper (μ : RealLaw) {w : ℂ} (hw : 0 < w.im) :
    ContinuousAt (cauchy μ) w := by
  apply continuousAt_of_dominated (F := fun z (u : ℝ) => (z - (u:ℂ))⁻¹)
    (bound := fun _ => (w.im/2)⁻¹)
  · exact Eventually.of_forall fun _ => by fun_prop
  · filter_upwards [Complex.continuous_im.continuousAt.eventually
      (lt_mem_nhds (show w.im/2 < w.im by linarith))] with z hz
    refine Eventually.of_forall fun u => ?_
    rw [norm_inv]
    rw [← one_div, ← one_div]
    apply one_div_le_one_div_of_le (by positivity)
    have h : w.im/2 < z.im := hz
    exact le_trans h.le (by simpa using Complex.im_le_norm (z-(u:ℂ)))
  · exact integrable_const _
  · refine Eventually.of_forall fun u => ContinuousAt.inv₀ (by fun_prop) ?_
    intro he
    have h := congrArg Complex.im he
    simp at h
    exact hw.ne' h

theorem zeroBranch_continuous (μ : RealLaw) : ContinuousOn (zeroBranch μ) upperRegion := by
  intro w hw
  apply ContinuousAt.continuousWithinAt
  exact ContinuousAt.mul (show ContinuousAt (fun z : ℂ => z*(z-4)) w by fun_prop) ((cauchy_continuous_upper μ
    (show 0 < (w-4).im by simpa using (show 0 < w.im from hw))).comp (f := fun z : ℂ => z-4)
    (show ContinuousAt (fun z : ℂ => z-4) w by fun_prop))

theorem zeroCubic_finite (r L z : ℂ) :
    {h | zeroCubic r L z h = 0}.Finite := by
  let P : Cubic ℂ := ⟨1,-(3*z+4*r),-(z-4)*(r^2-3*z),-z*(z-4)*(z-L)⟩
  apply (Polynomial.finite_setOfPred_isRoot
    (Cubic.ne_zero_of_a_ne_zero (P := P) one_ne_zero)).subset
  intro h hh
  simp only [mem_ofPred, Polynomial.IsRoot, P, Cubic.toPoly,
    Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_C]
  change zeroCubic r L z h = 0 at hh
  unfold zeroCubic at hh
  linear_combination hh

variable {μ : RealLaw} {r L : ℝ}

theorem zeroBranch_cluster (h : realSolves r L μ) (x : ℝ) :
    ∃ w, MapClusterPt w (𝓝[upperRegion] (x:ℂ)) (zeroBranch μ) := by
  have := (upper_approach x).neBot
  apply cubic_cluster (A := fun z => 3*z+4*(r:ℂ))
    (B := fun z => (z-4)*((r:ℂ)^2-3*z)) (C := fun z => z*(z-4)*(z-(L:ℂ)))
    (Continuous.continuousWithinAt (by fun_prop))
    (Continuous.continuousWithinAt (by fun_prop))
    (Continuous.continuousWithinAt (by fun_prop))
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact zeroBranch_solves h (upperRegion_away hz)

theorem zeroBranch_cluster_root (h : realSolves r L μ) {x : ℝ} {w : ℂ}
    (hw : MapClusterPt w (𝓝[upperRegion] (x:ℂ)) (zeroBranch μ)) :
    zeroCubic r L x w = 0 := by
  obtain ⟨u,hu,hx⟩ := hw.exists_seq_tendsto
  have hc : Continuous (fun z : ℂ × ℂ => zeroCubic r L z.1 z.2) := by
    unfold zeroCubic; fun_prop
  have ht := (hc.tendsto _).comp ((hx.mono_right nhdsWithin_le_nhds).prodMk_nhds hu)
  apply tendsto_nhds_unique ht
  apply tendsto_const_nhds.congr'
  filter_upwards [hx.eventually self_mem_nhdsWithin] with n hn
  exact (zeroBranch_solves h (upperRegion_away hn)).symm

theorem zeroBranch_has_limit (h : realSolves r L μ) (x : ℝ) :
    ∃ w, Tendsto (zeroBranch μ) (𝓝[upperRegion] (x:ℂ)) (𝓝 w) := by
  obtain ⟨w,hw⟩ := zeroBranch_cluster h x
  refine ⟨w,Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  obtain ⟨d,⟨hd,hd'⟩,hn⟩ := ((Ioo_infinite hε).sdiff
    ((zeroCubic_finite r L x).image (fun z => dist z w))).nonempty
  have he : ∀ᶠ z in 𝓝[upperRegion] (x:ℂ), dist (zeroBranch μ z) w ≠ d := by
    by_contra hh
    have hs : ∃ᶠ z in 𝓝[upperRegion] (x:ℂ), zeroBranch μ z ∈ Metric.sphere w d := by
      simpa only [Metric.mem_sphere, not_ne_iff] using not_eventually.mp hh
    obtain ⟨v,hv,hv'⟩ := (isCompact_sphere _ _).exists_mapClusterPt_of_frequently hs
    exact hn ⟨v,zeroBranch_cluster_root h hv',hv⟩
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhdsWithin_iff.mp he
  let U := Metric.ball (x:ℂ) δ ∩ upperRegion
  have hu : U ∈ 𝓝[upperRegion] (x:ℂ) :=
    Metric.mem_nhdsWithin_iff.mpr ⟨δ,hδ,Subset.rfl⟩
  have hconv : Convex ℝ upperRegion := convex_halfSpace_gt Complex.imLm.isLinear 0
  have hi := ((convex_ball (x:ℂ) δ).inter hconv).isPreconnected
  have hf : ContinuousOn (fun z => dist (zeroBranch μ z) w) U :=
    continuous_dist.comp_continuousOn (((zeroBranch_continuous μ).mono
      (show U ⊆ upperRegion from inter_subset_right)).prodMk continuousOn_const)
  obtain ⟨a,ha,ha'⟩ := ((hw.frequently (Metric.ball_mem_nhds _ hd)).and_eventually
    (eventually_mem_set.mpr hu)).exists
  filter_upwards [hu] with b hb
  by_contra hh
  obtain ⟨c,hc,heq⟩ := hi.intermediate_value ha' hb hf
    (show d ∈ Icc (dist (zeroBranch μ a) w) (dist (zeroBranch μ b) w) from
      ⟨(Metric.mem_ball.mp ha).le,hd'.le.trans (le_of_not_gt hh)⟩)
  exact hsub hc heq

def zeroBoundary (μ : RealLaw) (x : ℝ) :=
  limUnder (𝓝[upperRegion] (x:ℂ)) (zeroBranch μ)

theorem zeroBoundary_limit (h : realSolves r L μ) (x : ℝ) :
    Tendsto (zeroBranch μ) (𝓝[upperRegion] (x:ℂ)) (𝓝 (zeroBoundary μ x)) := by
  obtain ⟨w,hw⟩ := zeroBranch_has_limit h x
  have := (upper_approach x).neBot
  rwa [zeroBoundary,hw.limUnder_eq]

theorem zeroBoundary_root (h : realSolves r L μ) (x : ℝ) :
    zeroCubic r L x (zeroBoundary μ x) = 0 := by
  have := (upper_approach x).neBot
  exact zeroBranch_cluster_root h (zeroBoundary_limit h x).mapClusterPt

theorem zeroBoundary_continuous (h : realSolves r L μ) : Continuous (zeroBoundary μ) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  rw [ContinuousAt,Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhdsWithin_iff.mp
    ((zeroBoundary_limit h x) (Metric.ball_mem_nhds _ (half_pos hε)))
  filter_upwards [Complex.continuous_ofReal.continuousAt.preimage_mem_nhds
    (Metric.ball_mem_nhds _ hδ)] with y hy
  have hm : (y:ℂ) ∈ Metric.ball (x:ℂ) δ := hy
  have ht := (zeroBoundary_limit h y).comp (upper_approach y)
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply le_of_tendsto (ht.dist tendsto_const_nhds)
  filter_upwards [(upper_approach y).eventually self_mem_nhdsWithin,
    ((upper_approach y).mono_right nhdsWithin_le_nhds).eventually
      (eventually_mem_set.mpr (Metric.isOpen_ball.mem_nhds hm))] with n hn hm'
  exact (Metric.mem_ball.mp (hsub ⟨hm',hn⟩)).le

end PolynomialEigenfunctionZeros

module

public import PolynomialEigenfunctionZeros.DensityClassification
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Scaling the conjugate pair at infinity. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros
open Filter Topology Set MeasureTheory
open scoped Real

variable {μ : RealLaw} {r t L : ℝ}

theorem quantile_below_upper (hr : 0 ≤ r) (ht : t ∈ Icc (0:ℝ) 1) (ht' : t < 1) :
    quantile r t < upper r := by
  obtain ⟨hb,he⟩ := quantile_spec hr ht
  apply lt_of_le_of_ne hb.2
  intro h
  rw [h,lawCDF_upper hr] at he
  exact ht'.ne' he

theorem rightCut_eventual (hr : 0 ≤ r) (hl : lower r ≤ L) (hu : L < upper r) :
    ∀ᶠ x in atTop, x ∈ rightCut r L := by
  by_cases hf : L = 4
  · rw [hf,(cuts_flat hr).2]
    exact eventually_gt_atTop _
  rcases hl.eq_or_lt with hh|hh
  · have hc : r ≤ 6 := le_of_not_gt fun h' => hf (hh.symm.trans (lower_flat h'.le))
    rw [← hh,lower,ite_eq_left hc,(cuts_cubic hr hc).2]
    exact eventually_gt_atTop _
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hh'⟩ := cuts_interior hr hh hu hf
  rw [hh']
  exact eventually_gt_atTop _

theorem zeroDensity_eventual (h : RankedLaw r t μ) (ht : t < 1) :
    ∀ᶠ x in atTop, 0 < zeroDensity μ x := by
  have hr := h.nonnegative
  filter_upwards [rightCut_eventual hr (quantile_spec hr h.rank).1.1
    (quantile_below_upper hr h.rank ht)] with x hx
  exact (zeroDensity_iff_cut h x).mpr (Or.inr hx)

def tailCoeffA (r y : ℝ) := 4*r*y^2
def tailCoeffB (r y : ℝ) := (r+2)*(r+6)*y - 4*r^2*y^4
def tailCoeffC (r L y : ℝ) := upper r - L - 4*(r^2-L)*y^3
def tailBranch (μ : RealLaw) (s : ℝ) :=
  (zeroBoundary μ (s^3) - (s:ℂ)^3) / (s:ℂ)^2

theorem tailBranch_equation (h : realSolves r L μ) {s : ℝ} (hs : 0 < s) :
    let v := tailBranch μ s
    v^3 - (tailCoeffA r s⁻¹)*v^2 - (tailCoeffB r s⁻¹)*v - tailCoeffC r L s⁻¹ = 0 := by
  have he := zeroBoundary_root h (s^3)
  have hn : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  dsimp only [tailBranch,tailCoeffA,tailCoeffB,tailCoeffC,upper]
  unfold zeroCubic at he
  push_cast at he ⊢
  field_simp
  linear_combination he

theorem tailBranch_nonreal (h : RankedLaw r t μ) (ht : t < 1) :
    ∀ᶠ s : ℝ in atTop, (tailBranch μ s).im ≠ 0 := by
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_pow_atTop (n := 3) (by decide)).eventually (zeroDensity_eventual h ht)]
    with s hs hp
  have hh : (zeroBoundary μ (s^3)).im ≠ 0 := fun he => by simp [zeroDensity,he] at hp
  rw [tailBranch,← Complex.ofReal_pow,← Complex.ofReal_pow,Complex.div_ofReal_im,
    Complex.sub_im,Complex.ofReal_im,sub_zero]
  exact div_ne_zero hh (by positivity)

theorem pair_limit_value {D : ℝ} (hD : 0 < D) {w : ℂ}
    (hb : (0:ℝ) = 3*w.re^2-w.im^2-2*0*w.re)
    (hc : D = (0-2*w.re)*(w.re^2+w.im^2)) :
    |w.im| = Real.sqrt 3 * D^(1/3:ℝ) / 2 := by
  have hu : -2*w.re = D^(1/3:ℝ) := by
    apply (show Odd 3 from ⟨1,rfl⟩).pow_injective
    dsimp
    rw [← Real.rpow_mul_natCast hD.le]
    norm_num
    linear_combination  -hc + 2*w.re*hb
  rw [← hu]
  apply (sq_eq_sq₀ (abs_nonneg _) (by rw [hu]; positivity)).mp
  rw [sq_abs,div_pow,mul_pow,Real.sq_sqrt (by norm_num)]
  linarith

theorem tail_pair_limit (h : RankedLaw r t μ) (ht : t < 1) :
    Tendsto (fun s => |(tailBranch μ s).im|) atTop
      (𝓝 (Real.sqrt 3 * (upper r-quantile r t)^(1/3:ℝ) / 2)) := by
  let L := quantile r t
  have hD : 0 < upper r - L := sub_pos.mpr (quantile_below_upper h.nonnegative h.rank ht)
  have hi := tendsto_inv_atTop_zero (𝕜 := ℝ)
  have ha : Tendsto (fun s : ℝ => tailCoeffA r s⁻¹) atTop (𝓝 0) := by
    simpa [tailCoeffA] using (hi.pow 2).const_mul (4*r)
  have hb : Tendsto (fun s : ℝ => tailCoeffB r s⁻¹) atTop (𝓝 0) := by
    simpa [tailCoeffB] using (hi.const_mul ((r+2)*(r+6))).sub ((hi.pow 4).const_mul (4*r^2))
  have hc : Tendsto (fun s : ℝ => tailCoeffC r L s⁻¹) atTop (𝓝 (upper r-L)) := by
    simpa [tailCoeffC] using ((hi.pow 3).const_mul (4*(r^2-L))).const_sub (upper r-L)
  rw [tendsto_iff_forall_eventually_mem]
  intro S hS
  by_contra hn
  have hu (n : ℕ) : ∃ s : ℝ, (n:ℝ) ≤ s ∧ |(tailBranch μ s).im| ∉ S :=
    frequently_atTop.mp (not_eventually.mp hn) n
  choose u hu' hbad using hu
  have htop : Tendsto u atTop atTop := tendsto_atTop_mono hu' tendsto_natCast_atTop_atTop
  obtain ⟨w,hw⟩ := cubic_cluster (f := tailBranch μ ∘ u)
    (Complex.continuous_ofReal.continuousAt.tendsto.comp (ha.comp htop))
    (Complex.continuous_ofReal.continuousAt.tendsto.comp (hb.comp htop))
    (Complex.continuous_ofReal.continuousAt.tendsto.comp (hc.comp htop))
    ((htop.eventually (eventually_gt_atTop 0)).mono fun _ hs => tailBranch_equation h.equation hs)
  obtain ⟨ψ,hψ,hψ'⟩ := hw.exists_seq_tendsto
  have hv := htop.comp hψ'
  have hcoeff := ((hv.eventually (eventually_gt_atTop 0)).and
    (hv.eventually (tailBranch_nonreal h ht))).mono fun n hn =>
      pair_coefficients (tailBranch_equation h.equation hn.1)
        ((pair_alternative (tailBranch_equation h.equation hn.1)).resolve_left hn.2)
  have hre := (Complex.continuous_re.tendsto _).comp hψ
  have him := (Complex.continuous_im.tendsto _).comp hψ
  have hB := tendsto_nhds_unique_of_eventuallyEq (hb.comp hv)
    ((((hre.pow 2).const_mul 3).sub (him.pow 2)).sub (((ha.comp hv).const_mul 2).mul hre))
    (hcoeff.mono fun _ hh => hh.1)
  have hC := tendsto_nhds_unique_of_eventuallyEq (hc.comp hv)
    (((ha.comp hv).sub (hre.const_mul 2)).mul ((hre.pow 2).add (him.pow 2)))
    (hcoeff.mono fun _ hh => hh.2)
  have hfin := him.abs
  rw [pair_limit_value hD hB hC] at hfin
  obtain ⟨n,hn'⟩ := (hfin.eventually (eventually_mem_set.mpr hS)).exists
  exact hbad (ψ n) hn'

def zeroTailConstant (r L : ℝ) := Real.sqrt 3 * (upper r-L)^(1/3:ℝ) / (2*π)

theorem tail_density_limit (h : RankedLaw r t μ) (ht : t < 1) :
    Tendsto (fun x : ℝ => x^(4/3:ℝ) * zeroDensity μ x) atTop
      (𝓝 (zeroTailConstant r (quantile r t))) := by
  have hs : Tendsto (fun x : ℝ => x^(1/3:ℝ)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  have hi : Tendsto (fun s : ℝ => 1-4/s^3) atTop (𝓝 1) := by
    simpa using ((tendsto_pow_atTop (n := 3) (by decide)).const_div_atTop (4:ℝ)).const_sub 1
  have hz := (((tail_pair_limit h ht).div hi one_ne_zero).div_const π).comp hs
  rw [div_one,div_div] at hz
  apply hz.congr'
  filter_upwards [eventually_gt_atTop 4] with x hx
  let s := x^(1/3:ℝ)
  have hx' : 0 < x := by linarith
  have hs' : 0 < s := by unfold s; positivity
  have he : s^3 = x := by
    unfold s
    rw [← Real.rpow_mul_natCast hx'.le]
    norm_num
  have hf : s^4 = x^(4/3:ℝ) := by
    unfold s
    rw [← Real.rpow_mul_natCast hx'.le]
    norm_num
  change |(tailBranch μ s).im| / (1 - 4 / s^3) / π = _
  rw [← abs_of_nonneg (zeroDensity_nonnegative h.equation x),zeroDensity,
    abs_div,abs_div,abs_neg,abs_mul,abs_of_pos hx',abs_of_pos (sub_pos.mpr hx),
    abs_of_pos Real.pi_pos, tailBranch,← Complex.ofReal_pow,← Complex.ofReal_pow,
    Complex.div_ofReal_im,Complex.sub_im,Complex.ofReal_im,sub_zero,he,abs_div,
    abs_of_pos (by positivity : 0 < s^2),← hf]
  have hne := sub_ne_zero.mpr hx.ne'
  rw [show 1-4/x = (x-4)/x by field_simp]
  field_simp
  ring_nf
  all_goals ring_nf at he; grind

end PolynomialEigenfunctionZeros

module

public import PolynomialEigenfunctionZeros.QuarticRoots
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Topology.UniformSpace.Ascoli

/-! Compactness of the rescaled eigenfunctions. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros.Quartic
open Polynomial Filter Topology Set Metric

theorem entire_subsequence {F : ℕ → ℂ → ℂ} (hd : ∀ n, Differentiable ℂ (F n))
    (hb : ∀ R : ℝ, ∃ M > (0:ℝ), ∀ᶠ n in atTop, ∀ z, ‖z‖ ≤ R → ‖F n z‖ ≤ M) :
    ∃ (U : ℂ → ℂ) (φ : ℕ → ℕ), StrictMono φ ∧
      TendstoLocallyUniformlyOn (F ∘ φ) U atTop univ := by
  let A : ℕ → C(ℂ,ℂ) := fun n => ⟨F n,(hd n).continuous⟩
  choose M hp hM using hb
  have hb' (R : ℝ) : ∃ B > (0:ℝ), ∀ n z, ‖z‖ ≤ R → ‖F n z‖ ≤ B := by
    obtain ⟨N,hN⟩ := eventually_atTop.1 (hM R)
    have hc : ∀ n, ∃ b, ∀ z, ‖z‖ ≤ R → ‖F n z‖ ≤ b := by
      intro n
      obtain ⟨b,hb⟩ := (isCompact_closedBall (0:ℂ) R).bddAbove_image (hd n).continuous.norm.continuousOn
      exact ⟨b,fun z hz => hb ⟨z,by simpa using hz,rfl⟩⟩
    choose b hb using hc
    obtain ⟨c,hc⟩ := ((Finset.range N).finite_toSet.image b).bddAbove
    refine ⟨max c (M R),lt_max_of_lt_right (hp _),fun n z hz => ?_⟩
    rcases lt_or_ge n N with h|h
    · exact le_max_of_le_left ((hb n z hz).trans (hc ⟨n,Finset.mem_range.mpr h,rfl⟩))
    · exact le_max_of_le_right (hN n h z hz)
  choose B hpos hB using hb'
  have he : Equicontinuous (fun i : range A => (i.1 : ℂ → ℂ)) := by
    intro z
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    let R := ‖z‖+2
    refine ⟨min 1 (ε/B R),lt_min one_pos (div_pos hε (hpos R)),fun x hx i => ?_⟩
    obtain ⟨f,n,rfl⟩ := i
    have hderiv (y : ℂ) (hy : y ∈ ball z 1) : ‖deriv (F n) y‖ ≤ B R := by
      rw [← div_one (B R)]
      apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le one_pos (hd n).diffContOnCl
      intro u hu
      apply hB
      have h := dist_triangle u y z
      rw [mem_sphere] at hu
      rw [mem_ball] at hy
      unfold R
      linarith [norm_sub_norm_le u z, show ‖u-z‖ = dist u z by rw [dist_eq_norm]]
    have h1 := (convex_ball z 1).norm_image_sub_le_of_norm_deriv_le
      (fun y _ => hd n y) hderiv (mem_ball_self one_pos) (mem_ball.mpr (lt_min_iff.mp hx).1)
    change dist (F n z) (F n x) < ε
    rw [dist_comm,dist_eq_norm]
    refine h1.trans_lt ?_
    rw [mul_comm,← dist_eq_norm]
    exact (lt_div_iff₀ (hpos R)).mp (lt_min_iff.mp hx).2
  have hcov : ⋃₀ {K : Set ℂ | IsCompact K} = univ :=
    eq_univ_of_forall fun x => mem_sUnion.mpr ⟨{x},isCompact_singleton,rfl⟩
  have : T2Space (UniformOnFun ℂ ℂ {K | IsCompact K}) := UniformOnFun.t2Space_of_covering hcov
  have hcomp : IsCompact (closure (range A)) := by
    apply ArzelaAscoli.isCompact_closure_of_isClosedEmbedding
      (F := fun i : C(ℂ,ℂ) => (i : ℂ → ℂ)) (𝔖 := {K | IsCompact K}) (fun K hK => hK)
      ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isClosedEmbedding
    · exact fun K _ => he.equicontinuousOn K
    · intro K _ x _
      refine ⟨closedBall 0 (B ‖x‖),isCompact_closedBall _ _,?_⟩
      rintro _ ⟨n,rfl⟩
      rw [mem_closedBall,dist_zero_right]
      exact hB _ n x le_rfl
  obtain ⟨U,_,φ,hφ,ht⟩ := hcomp.tendsto_subseq (x := A) (fun n => subset_closure (mem_range_self n))
  exact ⟨U,φ,hφ,(ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp ht).tendstoLocallyUniformlyOn⟩

theorem linear_bound (b : ℝ) (z : ℂ) :
    ‖1+(b:ℂ)*z‖ ≤ Real.exp (b*z.re + b^2*(‖z‖^2/2)) := by
  have hs : ‖1+(b:ℂ)*z‖^2 = 1+2*b*z.re+b^2*‖z‖^2 := by
    simp [Complex.sq_norm,Complex.normSq_apply]
    ring
  apply le_of_sq_le_sq _ (Real.exp_pos _).le
  rw [hs,sq (Real.exp _),← Real.exp_add]
  exact le_trans (by linarith) (Real.add_one_le_exp _)

variable {ι : Type} [Fintype ι] {r : ι → ℝ} {p : ℝ[X]}

def tilt (h w t : ℝ) := (-12*h^2*w)/(4-t)

theorem product_profile (hr : p = ∏ i, (X-C (r i))) (hr₄ : ∀ i, 4 ≠ r i)
    (h w : ℝ) (z : ℂ) :
    profile h w p z = Complex.exp (↑(-w/h)*z)*∏ i, (1+(tilt h w (r i):ℂ)*z) := by
  rw [profile,wave,mul_assoc,hr,eval_prod,map_prod,Complex.ofReal_prod,← Finset.prod_inv_distrib,
    ← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  have hne : (4:ℂ)-r i ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hr₄ i)
  simp only [eval_sub,eval_X,eval_C,map_sub,aeval_X,aeval_C,Complex.coe_algebraMap,tilt]
  push_cast
  field_simp
  ring

theorem product_growth (hr : p = ∏ i, (X-C (r i))) (hr₄ : ∀ i, 4 ≠ r i)
    (h w : ℝ) (z : ℂ) :
    ‖profile h w p z‖ ≤ Real.exp (slope r h w 0*z.re + moment r h w 0 2*(‖z‖^2/2)) := by
  rw [product_profile hr hr₄,norm_mul,Complex.norm_exp,norm_prod,slope_sum,moment_sum]
  simp only [position,mul_zero,sub_zero,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rw [add_mul,add_assoc,Finset.sum_mul,Finset.sum_mul,← Finset.sum_add_distrib,
    Real.exp_add,Real.exp_sum]
  exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    (fun i _ => linear_bound (tilt h w (r i)) z)) (Real.exp_pos _).le

end PolynomialEigenfunctionZeros.Quartic

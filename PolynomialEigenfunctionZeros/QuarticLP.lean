module

public import PolynomialEigenfunctionZeros.QuarticExistence
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! Compact convergence by products of normalized real affine factors. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros.Quartic
open Filter Topology Set

def realProducts : Set C(ℂ,ℂ) :=
  {f | ∃ (ι : Type) (_ : Fintype ι) (β : ι → ℝ), ∀ z : ℂ, f z = ∏ i, (1+(β i:ℂ)*z)}

def binomialExp (b : ℝ) (n : ℕ) : C(ℂ,ℂ) :=
  ⟨fun z => (1+(b:ℂ)*z/n)^n,by fun_prop⟩

theorem binomial_subsequence (b : ℝ) :
    ∃ φ : ℕ → ℕ, Tendsto (binomialExp b ∘ φ) atTop
      (𝓝 (⟨fun z => Complex.exp ((b:ℂ)*z),by fun_prop⟩ : C(ℂ,ℂ))) := by
  let F : ℕ → ℂ → ℂ := fun n => binomialExp b n
  have hd (n : ℕ) : Differentiable ℂ (F n) := by simp only [F,binomialExp,ContinuousMap.coe_mk]; fun_prop
  have hb (R : ℝ) : ∃ M > (0:ℝ), ∀ᶠ n in atTop, ∀ z, ‖z‖ ≤ R → ‖F n z‖ ≤ M := by
    refine ⟨Real.exp (|b| *R),Real.exp_pos _,?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn z hz
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    change ‖(1+(b:ℂ)*z/n)^n‖ ≤ _
    rw [norm_pow,show |b| *R = (n:ℝ)*(|b| *R/n) by field_simp,Real.exp_nat_mul]
    apply pow_le_pow_left₀ (norm_nonneg _)
    refine (norm_add_le _ _).trans ?_
    rw [norm_one,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_natCast,add_comm]
    exact (add_le_add_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hz (abs_nonneg b)) hn'.le) _).trans (Real.add_one_le_exp _)
  obtain ⟨V,φ,hφ,ht⟩ := entire_subsequence hd hb
  have he : V = fun z => Complex.exp ((b:ℂ)*z) := by
    funext z
    exact tendsto_nhds_unique (ht.tendsto_at (mem_univ z))
      ((Complex.tendsto_one_add_div_pow_exp ((b:ℂ)*z)).comp hφ.tendsto_atTop)
  subst V
  exact ⟨φ,ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mpr
    (tendstoLocallyUniformlyOn_univ.mp ht)⟩

variable {a κ L : ℝ} {j : ℕ} {U : ℂ → ℂ}

theorem Sample.closure_products (u : Sample a j) :
    (⟨u.fn 1,(profile_entire _ _ _).continuous⟩ : C(ℂ,ℂ)) ∈ closure realProducts := by
  let b := -1/u.h
  let β := fun i => tilt u.h 1 (u.r i)
  let P : C(ℂ,ℂ) := ⟨fun z => ∏ i, (1+(β i:ℂ)*z),by fun_prop⟩
  obtain ⟨φ,ht⟩ := binomial_subsequence b
  have he : (⟨u.fn 1,(profile_entire _ _ _).continuous⟩ : C(ℂ,ℂ)) =
      (⟨fun z => Complex.exp ((b:ℂ)*z),by fun_prop⟩ : C(ℂ,ℂ))*P := by
    ext z
    exact product_profile u.factor u.away u.h 1 z
  rw [he]
  refine mem_closure_of_tendsto (ht.mul_const P) (Eventually.of_forall fun n => ?_)
  refine ⟨Fin (φ n) ⊕ Slots u.D j,inferInstance,Sum.elim (fun _ => b/(φ n)) β,fun z => ?_⟩
  rw [Fintype.prod_sum_type]
  simp only [ContinuousMap.mul_apply,Function.comp_apply,binomialExp,ContinuousMap.coe_mk,P,
    Sum.elim_inl,Sum.elim_inr,Finset.prod_const,Finset.card_univ,Fintype.card_fin,Complex.ofReal_div,
    Complex.ofReal_natCast]
  rw [div_mul_eq_mul_div]

theorem Level.laguerre_polya (h : Level a κ j L U) (ha : 0 < a) :
    ∃ P : ℕ → C(ℂ,ℂ), (∀ n, P n ∈ realProducts) ∧
      TendstoLocallyUniformlyOn (fun n => ⇑(P n)) U atTop univ := by
  obtain ⟨u,hs,hk⟩ := realized ha κ j
  obtain ⟨M,V,hv,_,hf⟩ := sample_limit (u := u) ha hs (by simp only [hk]; exact tendsto_const_nhds)
  obtain ⟨rfl,rfl⟩ := Level.unique ha h hv
  let A : ℕ → C(ℂ,ℂ) := fun n => ⟨(u n).fn 1,(profile_entire _ _ _).continuous⟩
  let B : C(ℂ,ℂ) := ⟨U,h.ode.1.continuous⟩
  have ht : Tendsto A atTop (𝓝 B) := ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mpr
    (tendstoLocallyUniformlyOn_univ.mp hf)
  have hm : B ∈ closure realProducts := isClosed_closure.mem_of_tendsto ht
    (Eventually.of_forall fun n => (u n).closure_products)
  obtain ⟨P,hp,hlim⟩ := mem_closure_iff_seq_limit.mp hm
  exact ⟨P,hp,(ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp hlim).tendstoLocallyUniformlyOn⟩

end PolynomialEigenfunctionZeros.Quartic

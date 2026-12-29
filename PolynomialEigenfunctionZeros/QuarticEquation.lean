module

public import PolynomialEigenfunctionZeros.QuarticCoefficients
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! The equation satisfied by the normalized eigenpolynomial, and the limit of
the equation under compact convergence. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros.Quartic
open Polynomial Filter Topology Set

def wave (r s c : ℂ) (p : ℝ[X]) (z : ℂ) :=
  Complex.exp (r*z)*c*aeval (4+s*z) p

def profile (h w : ℝ) (p : ℝ[X]) : ℂ → ℂ :=
  wave (↑(-w/h)) (Complex.ofReal (-12*h^2*w)) ((Complex.ofReal (eval 4 p))⁻¹) p

def eigen (h a κ E : ℝ) (p : ℝ[X]) :=
  op (1/h^3) (mass h κ) (parameter a) (shift a) p = C (center h a+E/h^5)*p

theorem wave_derivative (r s c : ℂ) (p : ℝ[X]) (z : ℂ) :
    HasDerivAt (wave r s c p) (r*wave r s c p z+s*wave r s c (derivative p) z) z := by
  have ha := ((hasDerivAt_id' z).const_mul r).cexp.mul_const c
  have hb := (p.hasDerivAt_aeval (4+s*z)).comp z (((hasDerivAt_id' z).const_mul s).const_add 4)
  convert ha.mul hb using 1 <;> first | rfl | (simp [wave]; ring)

theorem profile_entire (h w : ℝ) (p : ℝ[X]) : Differentiable ℂ (profile h w p) :=
  fun z => (wave_derivative _ _ _ _ z).differentiableAt

theorem wave_jets (r s c : ℂ) (p : ℝ[X]) (z : ℂ) :
    let f := wave r s c
    deriv (f p) z = r*f p z+s*f (derivative p) z ∧
    deriv (deriv (f p)) z = r^2*f p z+2*r*s*f (derivative p) z+s^2*f (derivative (derivative p)) z ∧
    deriv (deriv (deriv (f p))) z = r^3*f p z+3*r^2*s*f (derivative p) z+
      3*r*s^2*f (derivative (derivative p)) z+s^3*f (derivative (derivative (derivative p))) z := by
  intro f
  have h1 (q : ℝ[X]) := wave_derivative r s c q z
  have h1' (q : ℝ[X]) : deriv (f q) = fun x => r*f q x + s*f (derivative q) x :=
    funext fun x => (wave_derivative _ _ _ _ x).deriv
  have h2 : deriv (deriv (f p)) = fun x =>
      r^2*f p x+2*r*s*f (derivative p) x+s^2*f (derivative (derivative p)) x := by
    rw [h1']
    funext x
    erw [(((wave_derivative r s c p x).const_mul r).fun_add
       ((wave_derivative r s c (derivative p) x).const_mul s)).deriv]
    dsimp [f]
    ring
  refine ⟨(h1 p).deriv,congrFun h2 z,?_⟩
  erw [h2, ((((h1 p).const_mul (r^2)).fun_add ((h1 (derivative p)).const_mul (2*r*s))).fun_add
    ((h1 (derivative (derivative p))).const_mul (s^2))).deriv]
  dsimp [f]
  ring

variable {h a κ w E : ℝ} {p : ℝ[X]}

theorem profile_origin (h w : ℝ) (hp : eval 4 p ≠ 0) : profile h w p 0 = 1 := by
  have aux : aeval (4:ℂ) p = (Complex.ofReal (eval 4 p)) := by
    rw [← Complex.ofReal_ofNat (n := 4)]
    exact (aeval_algebraMap_apply_eq_algebraMap_eval (A := ℂ) 4 p)
  simp [profile,wave,aux,hp]

theorem profile_equation (hh : h ≠ 0) (he : eigen h a κ E p) (w : ℝ) (z : ℂ) :
    let f := profile h w p
    residual (h:ℂ) a κ w (↑(w*E)) z (f z) (deriv f z)
      (deriv (deriv f) z) (deriv (deriv (deriv f)) z) = 0 := by
  let x := position (h:ℂ) (w:ℂ) z
  have ht := congrArg (aeval (R := ℝ) x) he
  simp only [op,third,second,first,parameter,shift,center,mass,map_mul,map_add,map_neg,
    map_pow,map_sub,map_one,map_ofNat,aeval_X,aeval_C,Complex.coe_algebraMap] at ht
  push_cast at ht
  intro f
  unfold f profile
  obtain ⟨h₁,h₂,h₃⟩ := wave_jets (↑(-w/h)) (Complex.ofReal (-12*h^2*w)) ((Complex.ofReal (eval 4 p))⁻¹) p z
  rw [h₃,h₂,h₁]
  push_cast
  rw [conjugation _ _ _ _ _ _ _ _ _ _ (by exact_mod_cast hh)]
  have hx : (4:ℂ)+-12*(h:ℂ)^2*w*z = x := by unfold x position; ring
  simp only [wave,hx,third,second,first,parameter,shift,center,mass]
  change _ = _
  apply mul_eq_zero_of_right
  unfold x at ht ⊢
  linear_combination Complex.exp (-↑w / ↑h * z)*(↑(eval 4 p) : ℂ)⁻¹ * ht

def regular (a κ w L : ℝ) (f : ℂ → ℂ) : Prop :=
  Differentiable ℂ f ∧ f 0 = 1 ∧ ∀ z : ℂ,
    -12*(z*deriv (deriv f) z+(a:ℂ)*deriv f z) + (w*potential (κ:ℂ) (w*z)-L)*f z = 0

set_option maxHeartbeats 1600000 in
theorem residual_continuous (a z : ℂ) :
    Continuous (fun p : ℂ × ℂ × ℂ × ℂ × ℂ × ℂ × ℂ × ℂ =>
      residual p.1 a p.2.1 p.2.2.1 p.2.2.2.1 z p.2.2.2.2.1 p.2.2.2.2.2.1
        p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2) := by
  unfold residual dispersion diffusion drift driftZero driftOne offset
    constantTerm linearTerm quadraticTerm
  fun_prop

theorem scaled_limit {hs ks ws es : ℕ → ℝ} {ps : ℕ → ℝ[X]} {L : ℝ} {f : ℂ → ℂ}
    (h₀ : Tendsto hs atTop (𝓝 0)) (hk : Tendsto ks atTop (𝓝 κ))
    (hw : Tendsto ws atTop (𝓝 w)) (hL : Tendsto (fun n => ws n * es n) atTop (𝓝 L))
    (he : ∀ᶠ n in atTop, hs n ≠ 0 ∧ eval 4 (ps n) ≠ 0 ∧ eigen (hs n) a (ks n) (es n) (ps n))
    (hf : TendstoLocallyUniformlyOn (fun n => profile (hs n) (ws n) (ps n)) f atTop univ) :
    regular a κ w L f := by
  let F := fun n => profile (hs n) (ws n) (ps n)
  have hd (n) : Differentiable ℂ (F n) := profile_entire _ _ _
  have h₁ := hf.deriv (Eventually.of_forall fun n => (hd n).differentiableOn) isOpen_univ
  have h₂ := h₁.deriv (Eventually.of_forall fun n => (hd n).deriv.differentiableOn) isOpen_univ
  have h₃ := h₂.deriv (Eventually.of_forall fun n => (hd n).deriv.deriv.differentiableOn) isOpen_univ
  refine ⟨differentiableOn_univ.mp (hf.differentiableOn
    (Eventually.of_forall fun n => (hd n).differentiableOn) isOpen_univ),?_,fun z => ?_⟩
  · exact tendsto_nhds_unique_of_eventuallyEq (hf.tendsto_at (mem_univ 0)) tendsto_const_nhds
      (he.mono fun n hn => profile_origin _ _ hn.2.1)
  have hu : Tendsto (fun n => (hs n : ℂ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp h₀
  have ht := hu.prodMk_nhds (((Complex.continuous_ofReal.tendsto κ).comp hk).prodMk_nhds
    (((Complex.continuous_ofReal.tendsto w).comp hw).prodMk_nhds
      (((Complex.continuous_ofReal.tendsto L).comp hL).prodMk_nhds
        ((hf.tendsto_at (mem_univ z)).prodMk_nhds ((h₁.tendsto_at (mem_univ z)).prodMk_nhds
          ((h₂.tendsto_at (mem_univ z)).prodMk_nhds (h₃.tendsto_at (mem_univ z))))))))
  have hr := ((residual_continuous a z).tendsto _).comp ht
  dsimp only [Function.comp_apply] at hr
  rw [limiting_residual] at hr
  exact tendsto_nhds_unique_of_eventuallyEq hr tendsto_const_nhds
    (he.mono fun n hn => profile_equation hn.1 hn.2.2 _ z)

end PolynomialEigenfunctionZeros.Quartic

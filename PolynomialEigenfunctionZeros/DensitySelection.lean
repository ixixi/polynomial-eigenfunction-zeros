module

public import PolynomialEigenfunctionZeros.DensityInversion
public import Mathlib.MeasureTheory.Measure.Support

/-! Sign and selection of the conjugate pair by positive interval mass. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros
open Filter Topology Set MeasureTheory
open scoped Real ENNReal ComplexConjugate

def pairTest (A B : ℝ) (h : ℂ) := 3*h.re^2 - h.im^2 - 2*A*h.re - B

theorem pair_alternative {A B C : ℝ} {v : ℂ}
    (he : v^3 - A*v^2 - B*v - C = 0) : v.im = 0 ∨ pairTest A B v = 0 := by
  have hi := congrArg Complex.im he
  simp only [pow_succ, pow_zero, one_mul, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_im, Complex.ofReal_re, Complex.zero_im] at hi
  apply mul_eq_zero.mp
  unfold pairTest
  linear_combination hi

theorem pair_coefficients {A B C : ℝ} {v : ℂ} (he : v^3 - A*v^2 - B*v - C = 0)
    (hp : pairTest A B v = 0) :
    B = 3*v.re^2 - v.im^2 - 2*A*v.re ∧ C = (A-2*v.re)*(v.re^2+v.im^2) := by
  have hr := congrArg Complex.re he
  simp only [pow_succ, pow_zero, one_mul, Complex.sub_re, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_im, Complex.ofReal_re, Complex.zero_re] at hr
  unfold pairTest at hp
  constructor
  · linear_combination -hp
  · linear_combination -hr + v.re*hp

theorem pair_discriminant {A B C : ℝ} {v : ℂ} (he : v^3 - A*v^2 - B*v - C = 0)
    (hp : pairTest A B v = 0) :
    (⟨1,-A,-B,-C⟩ : Cubic ℝ).discr = -4*v.im^2*((3*v.re-A)^2+v.im^2)^2 := by
  obtain ⟨h₁,h₂⟩ := pair_coefficients he hp
  rw [h₁,h₂]
  unfold Cubic.discr
  dsimp
  ring

theorem pair_factor {A B C : ℝ} {v w : ℂ} (he : v^3 - A*v^2 - B*v - C = 0)
    (hv : v.im ≠ 0) (hw : w^3 - A*w^2 - B*w - C = 0) :
    w = v ∨ w = conj v ∨ w = (A:ℂ)-2*v.re := by
  obtain ⟨h₁,h₂⟩ := pair_coefficients he ((pair_alternative he).resolve_left hv)
  rw [h₁,h₂] at hw
  push_cast at hw
  have hv₁ : v = v.re+v.im*Complex.I := (Complex.re_add_im _).symm
  have hv₂ : conj v = v.re-v.im*Complex.I := by
    apply Complex.ext <;> simp
  suffices (w-v)*((w-conj v)*(w-((A:ℂ)-2*v.re))) = 0 by
    simpa only [mul_eq_zero,sub_eq_zero] using this
  conv_lhs => lhs; rhs; rw [hv₁]
  rw [hv₂]
  linear_combination hw - ((v.im:ℂ)^2*(w-((A:ℂ)-2*v.re))) * Complex.I_sq

theorem zeroCubic_monic {r L x : ℝ} {v : ℂ} (h : zeroCubic r L x v = 0) :
    v^3 - ((3*x+4*r:ℝ):ℂ)*v^2 - (((x-4)*(r^2-3*x):ℝ):ℂ)*v -
      ((x*(x-4)*(x-L):ℝ):ℂ) = 0 := by
  push_cast
  exact h

variable {μ : RealLaw} {r L x : ℝ}

def boundaryTest (r : ℝ) (μ : RealLaw) (x : ℝ) :=
  pairTest (3*x+4*r) ((x-4)*(r^2-3*x)) (zeroBoundary μ x)

theorem boundary_discr (h : realSolves r L μ) (hp : boundaryTest r μ x = 0) :
    zeroDiscriminant r L x = -4*(zeroBoundary μ x).im^2 *
      ((3*(zeroBoundary μ x).re-(3*x+4*r))^2+(zeroBoundary μ x).im^2)^2 := by
  rw [← zero_discr]
  simpa only [neg_mul] using pair_discriminant (zeroCubic_monic (zeroBoundary_root h x)) hp

theorem density_discr_negative (h : realSolves r L μ) (hx : 0 < zeroDensity μ x) :
    zeroDiscriminant r L x < 0 := by
  have hv : (zeroBoundary μ x).im ≠ 0 := by
    intro he; simp [zeroDensity,he] at hx
  have hp := (pair_alternative (zeroCubic_monic (zeroBoundary_root h x))).resolve_left hv
  rw [boundary_discr h hp]
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) (sq_pos_of_ne_zero hv))
    (by positivity)

theorem density_pair_formula (h : realSolves r L μ) (hx : 0 < x)
    (hp : 0 < zeroDensity μ x) :
    ∃ v : ℂ, zeroCubic r L x v = 0 ∧ 0 < v.im ∧
      zeroDensity μ x = v.im / (π*x*|x-4|) ∧
      ∀ u : ℂ, zeroCubic r L x u = 0 → 0 < u.im → u = v := by
  let w := zeroBoundary μ x
  have hw : w.im ≠ 0 := by
    intro he
    change (zeroBoundary μ x).im = 0 at he
    simp [zeroDensity,he] at hp
  have hroot : zeroCubic r L x w = 0 := zeroBoundary_root h x
  have hconj : zeroCubic r L x (conj w) = 0 := by
    simpa [zeroCubic,map_ofNat] using congrArg (fun z : ℂ => conj z) hroot
  have he : zeroDensity μ x = |w.im| / (π*x*|x-4|) := by
    rw [← abs_of_pos hp, zeroDensity,abs_div,abs_div,abs_neg,abs_mul,abs_of_pos hx,
      abs_of_pos Real.pi_pos]
    unfold w
    rw [div_div]
    congr 1
    ring
  have halt : ∀ v : ℂ, zeroCubic r L x v = 0 → 0 < v.im → v = w ∨ v = conj w := by
    intro v hv hv'
    rcases pair_factor (zeroCubic_monic hroot) hw (zeroCubic_monic hv) with h'|h'|h'
    · exact Or.inl h'
    · exact Or.inr h'
    · simp [h'] at hv'
  rcases hw.lt_or_gt with hn|hn
  · refine ⟨conj w,hconj,by simpa,by simpa [abs_of_neg hn] using he,?_⟩
    intro v hv hvpos
    exact (halt v hv hvpos).resolve_left (fun e => hn.not_gt (e ▸ hvpos))
  · refine ⟨w,hroot,hn,by simpa [abs_of_pos hn] using he,?_⟩
    intro v hv hvpos
    apply (halt v hv hvpos).resolve_right
    intro e
    have hv' := hvpos
    simp [e,hn.not_gt] at hv'

theorem density_component (h : realSolves r L μ) {s : Set ℝ} (hs : IsPreconnected s)
    (hd : ∀ x ∈ s, zeroDiscriminant r L x < 0)
    (h₀ : ∃ y ∈ s, 0 < zeroDensity μ y) : ∀ x ∈ s, 0 < zeroDensity μ x := by
  obtain ⟨y,hy,hy'⟩ := h₀
  have hc := zeroBoundary_continuous h
  have ht : Continuous (boundaryTest r μ) := by unfold boundaryTest pairTest; fun_prop
  have hv : (zeroBoundary μ y).im ≠ 0 := fun he => by simp [zeroDensity,he] at hy'
  have hg : boundaryTest r μ y = 0 :=
    (pair_alternative (zeroCubic_monic (zeroBoundary_root h y))).resolve_left hv
  intro x hx
  have hi : (zeroBoundary μ x).im ≠ 0 := by
    intro hh
    obtain ⟨a,ha,h₁,h₂⟩ := isPreconnected_closed_iff.mp hs
      {z | (zeroBoundary μ z).im = 0} {z | boundaryTest r μ z = 0}
      (isClosed_eq (Complex.continuous_im.comp hc) continuous_const)
      (isClosed_eq ht continuous_const)
      (fun z _ => pair_alternative (zeroCubic_monic (zeroBoundary_root h z)))
      ⟨x,hx,hh⟩ ⟨y,hy,hg⟩
    change (zeroBoundary μ a).im = 0 at h₁
    have hn := hd a ha
    simp [boundary_discr h (show boundaryTest r μ a = 0 from h₂),h₁] at hn
  have hn : x*(x-4) ≠ 0 := by
    intro he
    have hh := hd x hx
    simp [zeroDiscriminant,neg_mul,he] at hh
  exact lt_of_le_of_ne (zeroDensity_nonnegative h x)
    (div_ne_zero (div_ne_zero (neg_ne_zero.mpr hi) hn) Real.pi_ne_zero).symm

end PolynomialEigenfunctionZeros

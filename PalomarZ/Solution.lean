module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Integral.Prod
import PolynomialEigenfunctionZeros.ZeroMeasures
import PolynomialEigenfunctionZeros.QuarticL2

/-! # Zeros of eigenpolynomials and the critical spectral edge

For a family of third-order operators, the number of roots below 4
labels the eigenvalues in increasing order. We first ask when this
labelling works. We then let the degree grow and follow either a
fraction of the spectrum or a fixed rank at the transition. In the
latter limit the root count selects a quartic oscillator level.
-/
@[expose] public section
noncomputable section
namespace PalomarZ
open Polynomial Filter Topology Set MeasureTheory
open scoped ENNReal

/-- Slots for the roots in (0,4) and (4,∞), respectively, at rank j. -/
abbrev Slots (D j : ℕ) := Fin j ⊕ Fin (D-j)

/-- The two open intervals, assigned to the two groups of slots. -/
def interval {D j : ℕ} : Slots D j → Set ℝ :=
  Sum.elim (fun _ => Ioo 0 4) (fun _ => Ioi 4)

/-- An injective list of all the roots, with monic normalization.
Ranks start at zero, so either group of roots can be empty. -/
def located (D j : ℕ) (p : ℝ[X]) :=
  ∃ r : Slots D j → ℝ, Function.Injective r ∧ (∀ i, r i ∈ interval (D := D) i) ∧
    p = ∏ i, (X-C (r i))

/-- The ordered family of D+1 eigenpairs with the stated simple zero counts. -/
def pattern (D : ℕ) (L : ℝ[X] → ℝ[X]) :=
  ∃ v : Fin (D+1) → ℝ, StrictMono v ∧ ∀ i, ∃ p : ℝ[X], p.Monic ∧ p.natDegree = D ∧
    L p = C (v i)*p ∧ located D i.val p

/-- The coefficient of degree k+1 in the image of the kth monomial. -/
def raising {R : Type*} [CommRing R] (D c d k : R) :=
  (D-k)*(D-k-1+c)*(D-k-1+d)

/-- The five-parameter differential operator in Section 6. -/
def family (D a b c d T : ℝ) (f : ℝ[X]) : ℝ[X] :=
  let F := ((3*C D-5+C c+C d)*X+4*(1+C a+C b))
  let Q := (raising (C D) (C c) (C d) 1-raising (C D) (C c) (C d) 0)*(X*(X-4))+
    (C T+4*C a*C b)*X-16*C a*C b
  (-(X^2)*(X-4)^2) * derivative (derivative (derivative f)) +
    X*(X-4)*F * derivative (derivative f) + Q * derivative f + C (raising D c d 0)*X*f

/-- Equation (1) in the original coordinate X. -/
def op (D m e t : ℝ) (f : ℝ[X]) : ℝ[X] :=
  let B := (-3*C D^2 + 3*C D - 1)*X^2 +
    (12*C D^2 - 6*C D + C m^2 + 5*C m + 8 + C e*(12*C D+4*C m+10) + C t)*X -
    4*(C m+1)*(C m+2)
  (-(X^2)*(X-4)^2) * derivative (derivative (derivative f)) +
    X*(X-4)*(3*(C D-1)*X + 4*C m + 10) * derivative (derivative f) +
    B * derivative f + C D^3*X*f

/-- The diagonal entry in the monomial basis at degree k. -/
def diagonal (D m e t k : ℝ) :=
  k*(12*D^2 - 12*D*k + 6*D + m^2 + 4*m*k + m + 8*k^2 - 2*k + 2 + e*(12*D+4*m+10)+t)

/-- The matrix in powers of X−4 for e equal to zero or one. -/
def shifted (D : ℕ) (m e t : ℝ) : Matrix (Fin (D+1)) (Fin (D+1)) ℝ :=
  let u := fun k : ℝ => ((D:ℝ)-k)^3
  Matrix.of fun i j =>
    let k := (j.val:ℝ)
    (if i.val = j.val then diagonal D m e t k + 4*(k+1)*u k - 4*k*u (k-1) else 0) +
    (if i.val = j.val+1 then u k else 0) +
    (if j.val = i.val+1 then 8*k*(2*k-1+2*e)*(3*D+m+2+e-k) + 4*t*k else 0)

/-- The complete list of eigenvalues in increasing order. -/
def spectrum (D : ℕ) (m e t : ℝ) (v : Fin (D+1) → ℝ) :=
  StrictMono v ∧ (shifted D m e t).charpoly = ∏ i, (X - C (v i))

/-- Hypotheses on the degree and parameters for a finite limiting mass ratio. -/
def scaling (D : ℕ → ℕ) (m e t : ℕ → ℝ) (ρ : ℝ) :=
  (∀ n, 0 < D n) ∧ Tendsto D atTop atTop ∧ (∀ n, -1 < m n) ∧
  (∀ n, e n = 0 ∨ e n = 1) ∧
  (∀ n, 0 < t n + e n*(12*D n+4*m n+10) + 2*(3*D n+m n+1)) ∧
  Tendsto (fun n => t n / (D n:ℝ)^2) atTop (𝓝 0) ∧
  Tendsto (fun n => m n / (D n:ℝ)) atTop (𝓝 ρ)

/-- The lower edge changes formula at the mass ratio 6. -/
def lower (ρ : ℝ) := if ρ ≤ 6 then ρ^2*(9-ρ)/27 else 4

/-- The fraction of the rectangle (0,1) × (0,π) where the symbol is at most x. -/
def cdf (ρ x : ℝ) :=
  let B := fun z : ℝ × ℝ =>
    let s := z.1
    4+(ρ^2-12)*s+(24+4*ρ)*s^2-8*s^3 +
      2*Real.sqrt (16*s^2*(1-s)^3*(3+ρ-s))*Real.cos z.2
  (volume.restrict (Ioo (0:ℝ) 1 ×ˢ Ioo 0 Real.pi)).real (B ⁻¹' Iic x) / Real.pi

/-- The eigenvalue v and the zero probability measure ν at rank j.
Each of the D zeros contributes mass 1/D at its shifted coordinate. -/
def atRank (D : ℕ) (m e t : ℝ) (j : Fin (D+1)) (v : ℝ) (ν : ProbabilityMeasure ℝ) :=
  ∃ w : Fin (D+1) → ℝ, spectrum D m e t w ∧ w j = v ∧
    ∃ r : Slots D j.val → ℝ, Function.Injective r ∧ (∀ i, r i ∈ interval (D := D) i) ∧
      (let p := ∏ i, (X-C (r i))
       op D m e t p = C v*p) ∧
      (ν : Measure ℝ) = (D:ℝ≥0∞)⁻¹ • ∑ i, Measure.dirac (r i-4)

/-- Support in [−4,∞) and the cubic for the Cauchy transform at y = x−4. -/
def solves (ρ L : ℝ) (μ : ProbabilityMeasure ℝ) :=
  (∀ᵐ y ∂(μ : Measure ℝ), -4 ≤ y) ∧
  ∀ x : ℂ, (∀ a : ℝ, 0 ≤ a → x ≠ (a:ℂ)) →
    let G := ∫ u : ℝ, (x-4-u)⁻¹ ∂(μ : Measure ℝ);
    -x^2*(x-4)^2*G^3 + x*(x-4)*(3*x+4*ρ)*G^2 + (x-4)*((ρ:ℂ)^2-3*x)*G + x-L = 0

/-- Potential in the rescaled coordinate z. Substituting q² gives a quartic. -/
def potential (κ z : ℂ) := (256*z^2 + 32*κ*z)/3

/-- A normalized entire solution, real on the real axis, decaying at +∞
and having exactly j positive zeros. -/
def level (a κ : ℝ) (j : ℕ) (E : ℝ) (U : ℂ → ℂ) :=
  (Differentiable ℂ U ∧ U 0 = 1 ∧ ∀ z : ℂ,
    -12*(z*deriv (deriv U) z+(a:ℂ)*deriv U z) + (potential κ z-E)*U z = 0) ∧
  (∀ x : ℝ, U x = ((U x).re : ℂ)) ∧
  Tendsto (fun x : ℝ => (U x).re) atTop (𝓝 0) ∧
  ∃ y : Fin j → ℝ, StrictMono y ∧ (∀ i, 0 < y i ∧ (U (y i)).re = 0) ∧
    (∀ x : ℝ, 0 < x → (U x).re = 0 → x ∈ range y)

/-- Exponential normalization in a neighbourhood of X = 4. -/
def profile (D : ℕ) (p : ℝ[X]) (z : ℂ) :=
  let h := ((D:ℝ)^(1/3:ℝ))⁻¹
  Complex.exp (↑(-1/h)*z)*((Complex.ofReal (eval 4 p))⁻¹)*
    aeval (4+Complex.ofReal (-12*h^2*1)*z) p

/-- Even (e = 0) and odd (e = 1) oscillator eigenfunctions. -/
def sector (e : ℕ) (U : ℂ → ℂ) (q : ℂ) := q^e*U (q^2)

private theorem growth {D : ℕ → ℕ} {m e t : ℕ → ℝ} {ρ : ℝ} (h : scaling D m e t ρ) :
    PolynomialEigenfunctionZeros.Growth D m e ρ t := by
  obtain ⟨hd,hD,hm,he,ht,hs,hr⟩ := h
  exact ⟨hd,hD,hm,he,ht,hs,hr⟩

private theorem toObservation {D : ℕ} {m e t v : ℝ} {j : Fin (D+1)} {ν : ProbabilityMeasure ℝ}
    (hd : 0 < D) (h : atRank D m e t j v ν) :
    ∃ p : PolynomialEigenfunctionZeros.Observation D m e j t,
      p.values j = v ∧ PolynomialEigenfunctionZeros.zeros p = ν := by
  obtain ⟨w,hw,rfl,r,hi,hr,hp,hν⟩ := h
  exact ⟨⟨hd,w,hw,∏ i, (X-C (r i)),hp,r,hi,hr,rfl⟩,rfl,Subtype.ext hν.symm⟩

private theorem ofLevel {a κ E : ℝ} {j : ℕ} {U : ℂ → ℂ}
    (h : PolynomialEigenfunctionZeros.Quartic.Level a κ j E U) : level a κ j E U := by
  refine ⟨?_,h.real,h.boundary,h.count⟩
  simpa only [PolynomialEigenfunctionZeros.Quartic.regular,Complex.ofReal_one,one_mul]
    using! h.ode

private theorem toLevel {a κ E : ℝ} {j : ℕ} {U : ℂ → ℂ}
    (h : level a κ j E U) : PolynomialEigenfunctionZeros.Quartic.Level a κ j E U := by
  refine ⟨?_,h.2.1,h.2.2.1,h.2.2.2⟩
  simpa only [PolynomialEigenfunctionZeros.Quartic.regular,Complex.ofReal_one,one_mul]
    using! h.1

/-- Theorem 6.1. The strict inequality is necessary even without assuming positivity
of the eigenvalues. -/
theorem sharp_family {D : ℕ} {a b c d T : ℝ} (hD : 0 < D)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    pattern D (family D a b c d T) ↔ 0 < T := by
  exact PolynomialEigenfunctionZeros.fiveSharp hD ha hb hc hd

/-- Theorems 1.1, 1.2 and 6.1. The exact range for the original deformation
and the positive eigenvalue bounds in that range. -/
theorem sharp_deformation {D : ℕ} {m e t : ℝ} (hD : 0 < D) (hm : -1 < m) :
    (pattern D (op D m e t) ↔ -2*(3*D+m+1)-e*(12*D+4*m+10) < t) ∧
    (-2*(3*D+m+1)-e*(12*D+4*m+10) < t →
      ∃ v : Fin (D+1) → ℝ, StrictMono v ∧ ∀ i, 0 < v i ∧ v i < diagonal D m e t D ∧
        ∃! p : ℝ[X], p.Monic ∧ p.natDegree = D ∧ op D m e t p = C (v i)*p ∧
          located D i.val p) := by
  refine ⟨PolynomialEigenfunctionZeros.deformation_sharp hD hm,fun ht => ?_⟩
  obtain ⟨v,hv,_,h⟩ := PolynomialEigenfunctionZeros.extended_spectrum hD hm ht
  refine ⟨v,hv,fun i => ⟨(h i).1,(h i).2.1,?_⟩⟩
  obtain ⟨p,⟨hp,hd,he,hl,_⟩,hu⟩ := (h i).2.2
  refine ⟨p,⟨hp,hd,he,hl⟩,?_⟩
  rintro q ⟨hq,hdq,heq,hlq⟩
  exact hu q ⟨hq,hdq,heq,hlq,PolynomialEigenfunctionZeros.translate_location hlq⟩

/-- Theorem 9.1 at the two extreme ranks, with the explicit edges of Theorem 7.2. -/
theorem spectral_edges {D : ℕ → ℕ} {m e t : ℕ → ℝ} {ρ : ℝ} (h : scaling D m e t ρ) :
    (∃ v : ∀ n, Fin (D n+1) → ℝ, ∀ n, spectrum (D n) (m n) (e n) (t n) (v n)) ∧
    ∀ v : ∀ n, Fin (D n+1) → ℝ, (∀ n, spectrum (D n) (m n) (e n) (t n) (v n)) →
      Tendsto (fun n => v n 0 / (D n:ℝ)^3) atTop (𝓝 (lower ρ)) ∧
      Tendsto (fun n => v n (Fin.last (D n)) / (D n:ℝ)^3) atTop (𝓝 (ρ^2+4*ρ+8)) := by
  have g := growth h
  constructor
  · let p := fun n => Classical.choice (PolynomialEigenfunctionZeros.observation_exists
      (g.positive n) (g.mass n) (g.parity n) (g.admissible n) 0)
    exact ⟨fun n => (p n).values,fun n => (p n).orderedValues⟩
  · intro v hv
    exact PolynomialEigenfunctionZeros.spectral_edges (v := v) g hv

/-- Theorem 10.1. The same quantile determines the eigenvalue limit
and the cubic that singles out the atomless weak limit of the zero measures. -/
theorem joint_limit {D : ℕ → ℕ} {m e t : ℕ → ℝ} {ρ θ : ℝ} {j : ∀ n, Fin (D n+1)}
    (h : scaling D m e t ρ)
    (hj : Tendsto (fun n => ((j n).val:ℝ)/(D n:ℝ)) atTop (𝓝 θ)) :
    (∃ (v : ℕ → ℝ) (ν : ℕ → ProbabilityMeasure ℝ),
      ∀ n, atRank (D n) (m n) (e n) (t n) (j n) (v n) (ν n)) ∧
    ∃ L μ, (L ∈ Icc (lower ρ) (ρ^2+4*ρ+8) ∧ cdf ρ L = θ) ∧
      (∀ x ∈ Icc (lower ρ) (ρ^2+4*ρ+8), cdf ρ x = θ → x = L) ∧
      solves ρ L μ ∧ (∀ ξ, solves ρ L ξ → ξ = μ) ∧
      (∀ a : ℝ, (μ : Measure ℝ) {a} = 0) ∧
      (μ : Measure ℝ).real (Ioo (-4) 0) = θ ∧ (μ : Measure ℝ).real (Ioi 0) = 1-θ ∧
      ∀ (v : ℕ → ℝ) (ν : ℕ → ProbabilityMeasure ℝ),
        (∀ n, atRank (D n) (m n) (e n) (t n) (j n) (v n) (ν n)) →
        Tendsto (fun n => (v n / (D n:ℝ)^3,ν n)) atTop (𝓝 (L,μ)) := by
  have g := growth h
  have hr := PolynomialEigenfunctionZeros.ratio_nonnegative g
  have ht := PolynomialEigenfunctionZeros.rank_fraction (j := j) hj
  have hs := PolynomialEigenfunctionZeros.quantile_spec hr ht
  obtain ⟨⟨p⟩,μ,hμ,hu,ha,h₁,h₂,hc⟩ :=
    PolynomialEigenfunctionZeros.spectral_and_zero_limit (j := j) g hj
  refine ⟨⟨fun n => (p n).values (j n),fun n => PolynomialEigenfunctionZeros.zeros (p n),?_⟩,
    PolynomialEigenfunctionZeros.quantile ρ θ,μ,hs,?_,hμ,hu,ha,h₁,h₂,?_⟩
  · intro n
    refine ⟨(p n).values,(p n).orderedValues,rfl,(p n).roots,(p n).simple,(p n).placement,?_,rfl⟩
    have he := (p n).equation
    rw [(p n).factors] at he
    exact he
  · exact fun x hx he => (PolynomialEigenfunctionZeros.quantile_unique hr ht).unique ⟨hx,he⟩ hs
  · intro v ν hv
    choose q hq using fun n => toObservation (g.positive n) (hv n)
    exact (hc q).congr fun n => by rw [PolynomialEigenfunctionZeros.scaledValue,(hq n).1,(hq n).2]

/-- Theorem 14.1. Each node count determines a unique level and normalized
solution. The energy increases strictly with the count. -/
theorem unique_level {a : ℝ} (ha : 0 < a) (κ : ℝ) (j : ℕ) :
    ∃ E U, level a κ j E U ∧
      (∀ F V, level a κ j F V → E = F ∧ U = V) ∧
      (∀ k F V, level a κ k F V → j < k → E < F) := by
  obtain ⟨E,U,h⟩ := PolynomialEigenfunctionZeros.Quartic.existence ha κ j
  exact ⟨E,U,ofLevel h,fun _ _ k => h.unique ha (toLevel k),
    fun _ _ _ k hj => h.ordered ha (toLevel k) hj⟩

/-- Theorem 14.1. Fix j and let the degree grow with m = 6D + k D^(1/3).
Eigenpairs are selected by their root counts. The profile converges
locally uniformly on the complex plane. -/
theorem fixed_rank {a κ : ℝ} {j : ℕ} {D : ℕ → ℕ} {k v : ℕ → ℝ} {p : ℕ → ℝ[X]}
    (ha : 0 < a) (hd : ∀ n, 0 < D n) (hD : Tendsto D atTop atTop)
    (hk : Tendsto k atTop (𝓝 κ))
    (he : ∀ n, op (D n) (6*D n+k n*(D n:ℝ)^(1/3:ℝ)) (a-1/2)
      (4*(a-1/2)*(a-1/2-1)) (p n) = C (v n)*p n)
    (hl : ∀ n, located (D n) j (p n)) :
    ∃ E U, level a κ j E U ∧
      Tendsto (fun n => (v n - 4*(D n:ℝ)^3 + 12*a*D n^2)/(D n:ℝ)^(5/3:ℝ)) atTop (𝓝 E) ∧
      TendstoLocallyUniformlyOn (fun n => profile (D n) (p n)) U atTop univ ∧
      (∀ z, U z = 0 → z.im = 0 ∧ deriv U z ≠ 0) ∧
      (∀ R : ℝ, ∃ x > R, U (-↑x) = 0) := by
  obtain ⟨E,U,h,hv,hf,hz,hn⟩ :=
    PolynomialEigenfunctionZeros.Quartic.critical_limit (μ := v) (p := p) ha hd hD hk he hl
  exact ⟨E,U,ofLevel h,hv,hf,hz,hn⟩

/-- Corollary 15.1. The two half-integer parameters give the even and odd
square-integrable solutions of the same quartic oscillator equation. -/
theorem quartic_oscillator {κ E : ℝ} {j e : ℕ} {U : ℂ → ℂ} (he : e = 0 ∨ e = 1)
    (h : level ((e:ℝ)+1/2) κ j E U) :
    (∀ q, sector e U (-q) = (-1)^e*sector e U q) ∧
    Integrable (fun q : ℝ => ‖sector e U q‖^2) ∧
    ∀ q, -3*deriv (deriv (sector e U)) q + potential κ (q^2)*sector e U q = E*sector e U q := by
  have l := toLevel h
  exact ⟨PolynomialEigenfunctionZeros.Quartic.sector_parity e U,
    l.sector_square_integrable (by positivity) e,
    PolynomialEigenfunctionZeros.Quartic.sector_equation he l.ode⟩

end PalomarZ

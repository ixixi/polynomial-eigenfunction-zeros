module

public import PolynomialEigenfunctionZeros.Quantiles

/-! Power sums of the Cauchy kernels and the normalized differential equation. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros
open Polynomial

theorem real_to_complex (a : ℝ) : algebraMap ℝ ℂ a = (a:ℂ) := rfl

def away (x : ℂ) := ∀ a : ℝ, 0 ≤ a → x ≠ (a:ℂ)

variable {ι : Type} {x : ℂ} {r : ι → ℝ}

def kernelSum (x : ℂ) (r : ι → ℝ) (s : Finset ι) (k : ℕ) :=
  ∑ i ∈ s, ((x-(r i:ℂ))⁻¹)^k

private theorem derivative_step (a : ℝ) (p : ℝ[X]) :
    derivative ((X-C a)*p) = p+(X-C a)*derivative p ∧
    derivative (derivative ((X-C a)*p)) = 2*derivative p +
      (X-C a)*derivative (derivative p) ∧
    derivative (derivative (derivative ((X-C a)*p))) = 3*derivative (derivative p) +
      (X-C a)*derivative (derivative (derivative p)) := by
  simp only [derivative_mul,map_add,map_sub,derivative_C,derivative_X,
    sub_zero,one_mul]
  constructor
  · trivial
  constructor <;> ring

set_option maxHeartbeats 850000 in
theorem logarithmic_jets (hx : away x) (hr : ∀ i, 0 < r i) (s : Finset ι) :
    let p := ∏ i ∈ s, (X-C (r i))
    let E := aeval (R := ℝ) x
    let H := kernelSum x r s
    E p ≠ 0 ∧
    E (derivative p) = E p * H 1 ∧
    E (derivative (derivative p)) = E p * ((H 1)^2 - H 2) ∧
    E (derivative (derivative (derivative p))) =
      E p * ((H 1)^3 - 3*H 1*H 2 + 2*H 3) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [kernelSum]
  | @insert i s hi ih =>
    obtain ⟨hn,h₁,h₂,h₃⟩ := ih
    have hne := sub_ne_zero.mpr (hx (r i) (hr i).le)
    let p := ∏ j ∈ s, (X-C (r j))
    have hs (k : ℕ) : kernelSum x r (insert i s) k =
        ((x-r i)⁻¹)^k + kernelSum x r s k := Finset.sum_insert hi
    obtain ⟨ha,hb,hc⟩ := derivative_step (r i) p
    rw [Finset.prod_insert hi]
    dsimp only
    rw [hc,hb,ha]
    unfold p
    simp only [map_mul,map_add,map_sub,map_ofNat,aeval_X,aeval_C,
      real_to_complex,hs,h₁,h₂,h₃]
    refine ⟨mul_ne_zero hne hn,?_,?_,?_⟩ <;> field_simp <;> ring

def scaledEquation (x h u z v A B C : ℂ) :=
  third x * (A^3-3*h*A*B+2*h^2*C) +
  x*(x-4)*(3*(1-h)*x+4*u+10*h)*(A^2-h*B) +
  ((-3+3*h-h^2)*x^2 + (12-6*h+u^2+5*u*h+8*h^2+z*(12+4*u+10*h))*x -
    4*(u+h)*(u+2*h))*A + x - v

def cubicEquation (x ρ L G : ℂ) :=
  -x^2*(x-4)^2*G^3 + x*(x-4)*(3*x+4*ρ)*G^2 + (x-4)*(ρ^2-3*x)*G + x-L

theorem equation_limit (x ρ L G B C : ℂ) :
    scaledEquation x 0 ρ 0 L G B C = cubicEquation x ρ L G := by
  unfold scaledEquation cubicEquation third
  ring

set_option maxHeartbeats 1000000 in
theorem equation_scale (x d m e τ v A B C : ℂ) (hd : d ≠ 0) :
    scaledEquation x d⁻¹ (m/d) (e/d) (v/d^3) (A/d) (B/d) (C/d) =
    (third x * (A^3-3*A*B+2*C) + second d m x * (A^2-B) +
      first d m e τ x*A + d^3*x - v)/d^3 - τ/d^2*x*(A/d) := by
  unfold scaledEquation second first
  field_simp
  ring

set_option maxHeartbeats 650000 in
theorem equation_exact [Fintype ι] {d m e τ v : ℝ} {p : ℝ[X]} (hd : 0 < d)
    (hp : p = ∏ i, (X-C (r i))) (hr : ∀ i, 0 < r i)
    (hop : op d m e τ p = C v*p) (hx : away x) :
    let H := kernelSum x r Finset.univ
    scaledEquation x (d:ℂ)⁻¹ (m/(d:ℂ)) (e/(d:ℂ)) (v/(d:ℂ)^3)
      (H 1/d) (H 2/d) (H 3/d) = 0 - (τ:ℂ)/(d:ℂ)^2*x*(H 1/d) := by
  intro H
  rw [equation_scale _ _ _ _ (τ:ℂ) _ _ _ _ (by exact_mod_cast hd.ne'), sub_left_inj]
  have hj := logarithmic_jets hx hr Finset.univ
  rw [← hp] at hj
  obtain ⟨hn,h₁,h₂,h₃⟩ := hj
  have he := congrArg (aeval (R := ℝ) x) hop
  simp only [op,third,second,first,map_mul,map_add,map_neg,map_pow,map_sub,map_one,
    map_ofNat,aeval_X,aeval_C,real_to_complex,h₁,h₂,h₃] at he
  refine div_eq_zero_iff.mpr (Or.inl ?_)
  apply mul_left_cancel₀ hn
  unfold H third second first
  linear_combination he

end PolynomialEigenfunctionZeros

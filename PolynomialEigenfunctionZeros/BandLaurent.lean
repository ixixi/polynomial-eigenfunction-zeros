module
public import PolynomialEigenfunctionZeros.Moments
public import Mathlib.Algebra.Polynomial.Laurent

/-! The complete coefficient sequence, including the constant term in the finite-band formula. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros
open Filter Topology Real

def bandLaurent (ρ s : ℝ) : LaurentPolynomial ℝ :=
  AddMonoidAlgebra.single 0 (centre ρ s) + AddMonoidAlgebra.single 1 (link ρ s) +
    AddMonoidAlgebra.single (-1) (link ρ s)

def cosineMoment (ρ s : ℝ) (l : ℕ) (k : ℤ) :=
  angleMean (fun θ => (symbol ρ s θ)^l * Real.cos ((k:ℝ)*θ))

theorem cosineMoment_step (ρ s : ℝ) (l : ℕ) (k : ℤ) :
    cosineMoment ρ s (l+1) k = centre ρ s * cosineMoment ρ s l k +
      link ρ s * cosineMoment ρ s l (-1+k) + link ρ s * cosineMoment ρ s l (1+k) := by
  let f := fun (k : ℤ) (θ : ℝ) => (symbol ρ s θ)^l * Real.cos ((k:ℝ)*θ)
  have hf (k : ℤ) : Continuous (f k) :=
    (continuous_symbol_power ρ s l).mul (by fun_prop)
  have h : (fun θ => (symbol ρ s θ)^(l+1)*Real.cos ((k:ℝ)*θ)) =
      fun θ => centre ρ s * f k θ + link ρ s * f (-1+k) θ + link ρ s * f (1+k) θ := by
    funext θ
    simp only [f,pow_succ,symbol,Int.cast_add,Int.cast_neg,Int.cast_one,add_mul,neg_mul,
      one_mul,cos_add,cos_neg,sin_neg]
    ring
  have hi (r : ℝ) (k : ℤ) : IntervalIntegrable (fun θ => r*f k θ) MeasureTheory.volume 0 π :=
    (continuous_const.mul (hf k)).intervalIntegrable _ _
  unfold cosineMoment angleMean
  rw [h,intervalIntegral.integral_add ((hi _ _).add (hi _ _)) (hi _ _),
    intervalIntegral.integral_add (hi _ _) (hi _ _)]
  simp only [f,intervalIntegral.integral_const_mul]
  ring

theorem bandLaurent_coeff (ρ s : ℝ) (l : ℕ) (k : ℤ) :
    (bandLaurent ρ s ^ l).coeff k = cosineMoment ρ s l k := by
  induction l generalizing k with
  | zero =>
    rcases eq_or_ne k 0 with rfl|hk
    · simp [cosineMoment,angleMean,pi_ne_zero]
    have h : (k:ℝ) ≠ 0 := by exact_mod_cast hk
    simp only [cosineMoment,angleMean,pow_zero,one_mul]
    rw [intervalIntegral.integral_comp_mul_left _ h,integral_cos,sin_int_mul_pi]
    rw [AddMonoidAlgebra.one_def,AddMonoidAlgebra.coeff_single,Finsupp.single_apply]
    simp [Ne.symm hk]
  | succ l ih =>
    rw [pow_succ',cosineMoment_step]
    unfold bandLaurent at ih ⊢
    simp only [add_mul,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,AddMonoidAlgebra.coeff_single_mul_apply,neg_zero,zero_add,neg_neg,ih]

theorem band_constant (ρ s : ℝ) (l : ℕ) :
    (bandLaurent ρ s ^ l).coeff 0 = siteMoment ρ l s := by
  simp [bandLaurent_coeff,cosineMoment,siteMoment]

theorem band_trace_limit {D : ℕ → ℕ} {m e τ : ℕ → ℝ} {ρ : ℝ}
    (g : Growth D m e ρ τ) (l : ℕ) :
    Tendsto (fun n => Matrix.trace (scaledJac (D n) (m n) (e n) (τ n) ^ l) / ((D n:ℝ)+1))
      atTop (𝓝 (∫ s in (0:ℝ)..1, (bandLaurent ρ s ^ l).coeff 0)) := by
  simp_rw [band_constant]
  exact trace_limit g l

end PolynomialEigenfunctionZeros

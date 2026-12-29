module

public import PolynomialEigenfunctionZeros.QuarticCompact
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Complex.RealDeriv

/-! Consequences of the regular singular equation and finite real-rootedness. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros.Quartic
open Polynomial Filter Topology Set

variable {a κ w L : ℝ} {j : ℕ} {U V Q : ℂ → ℂ}

theorem regular_rows (hd : Differentiable ℂ U)
    (he : ∀ z : ℂ, z*deriv (deriv U) z+(a:ℂ)*deriv U z = Q z*U z) (n : ℕ) :
    ∀ z, z*iteratedDeriv (n+2) U z + ((a:ℂ)+n)*iteratedDeriv (n+1) U z =
      iteratedDeriv n (Q*U) z := by
  have hd' (m : ℕ) : Differentiable ℂ (iteratedDeriv m U) := by
    induction m with
    | zero => simpa
    | succ m ih => rw [iteratedDeriv_succ]; exact ih.deriv
  induction n with
  | zero => simpa [iteratedDeriv_succ]
  | succ n ih =>
    intro z
    have heq := congrArg (fun f : ℂ → ℂ => deriv f z) (funext ih)
    have hh := (((hasDerivAt_id' z).fun_mul ((hd' (n+2) z).hasDerivAt)).fun_add
      (((hd' (n+1) z).hasDerivAt).const_mul ((a:ℂ)+n))).deriv
    rw [hh] at heq
    simp only [iteratedDeriv_succ,Nat.cast_succ] at heq ⊢
    linear_combination heq

theorem regular_zero (ha : 0 < a) (hd : Differentiable ℂ U) (hq : Differentiable ℂ Q)
    (he : ∀ z : ℂ, z*deriv (deriv U) z+(a:ℂ)*deriv U z = Q z*U z)
    {z : ℂ} (h : U z = 0) (h' : z = 0 ∨ deriv U z = 0) : U = 0 := by
  have hz (n : ℕ) : iteratedDeriv n U z = 0 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have hr (k : ℕ) (hk : k < n) :
          z*iteratedDeriv (k+2) U z + ((a:ℂ)+k)*iteratedDeriv (k+1) U z = 0 := by
        rw [regular_rows hd he,iteratedDeriv_mul hq.contDiff.contDiffAt hd.contDiff.contDiffAt]
        exact Finset.sum_eq_zero (fun i _ => by rw [ih (k-i) (by omega),mul_zero])
      cases n with
      | zero => simpa
      | succ k =>
        by_cases h₀ : z = 0
        · have hh := hr k (by omega)
          rw [show z*iteratedDeriv (k+2) U z = 0 by rw [h₀,zero_mul],zero_add] at hh
          exact (mul_eq_zero.mp hh).resolve_left (by exact_mod_cast
            (show a+(k:ℝ) ≠ 0 by positivity))
        · cases k with
          | zero => simpa using h'.resolve_left h₀
          | succ m =>
            have hh := hr m (by omega)
            rw [ih (m+1) (by omega),mul_zero,add_zero] at hh
            exact (mul_eq_zero.mp hh).resolve_left h₀
  funext y
  rw [← Complex.taylorSeries_eq_of_entire' z y hd]
  simp [hz]

def multiplier (κ w L : ℝ) (z : ℂ) := (w*potential (κ:ℂ) (w*z)-L)/12

theorem regular.row (h : regular a κ w L U) (z : ℂ) :
    z*deriv (deriv U) z+(a:ℂ)*deriv U z = multiplier κ w L z*U z := by
  unfold multiplier
  linear_combination -1/12 * h.2.2 z

theorem regular.simple (h : regular a κ w L U) (ha : 0 < a) (z : ℂ) (hz : U z = 0) :
    deriv U z ≠ 0 := by
  intro hd
  have hu := regular_zero ha h.1 (Q := multiplier κ w L)
    (by unfold multiplier potential; fun_prop) h.row hz (.inr hd)
  have h₀ := h.2.1
  simp [hu] at h₀

theorem regular.unique (h : regular a κ w L U) (g : regular a κ w L V) (ha : 0 < a) :
    U = V := by
  apply sub_eq_zero.mp
  refine regular_zero ha (h.1.sub g.1) (Q := multiplier κ w L)
    (by unfold multiplier potential; fun_prop) ?_ (z := 0)
    (by simp [h.2.1,g.2.1]) (.inl rfl)
  intro z
  have hd : deriv (U-V) = deriv U-deriv V :=
    funext fun x => ((h.1 x).hasDerivAt.sub (g.1 x).hasDerivAt).deriv
  rw [hd,((h.1.deriv z).hasDerivAt.sub (g.1.deriv z).hasDerivAt).deriv,Pi.sub_apply,Pi.sub_apply]
  linear_combination h.row z - g.row z

end PolynomialEigenfunctionZeros.Quartic

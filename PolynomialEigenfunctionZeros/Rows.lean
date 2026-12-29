module

public import PolynomialEigenfunctionZeros.Positive
public import PolynomialEigenfunctionZeros.Profiles

/-! Boundary-scaled recurrences in the X-basis. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros
open Polynomial Matrix

def lowerBack (D k : ℕ) : ℝ := if k=0 then 0 else up D ((k:ℝ)-1)
def upperBack (D : ℕ) (m : ℝ) (k : ℕ) : ℝ :=
  if k=0 then 0 else downX m ((D:ℝ)-k+1)

theorem row_eq {D : ℕ} {m e t μ : ℝ} {f : ℝ[X]} (hf : f ≠ 0)
    (hop : op D m e t f = C μ*f) {k : ℕ} (hk : k ≤ D) :
    downX m (k+1)*f.coeff (k+1) =
    (μ - diagX D m e t k)*f.coeff k - lowerBack D k*f.coeff (k-1) := by
  have hd := eigen_degree hf hop
  let i : Idx D := ⟨k, by omega⟩
  have h := coeff_op D m e t f hd.le i
  rw [hop, coeff_C_mul, Matrix.mulVec, dotProduct] at h
  have h₁ : (∑ j : Idx D, (if k = j.val then diagX D m e t j.val else 0)*f.coeff j.val) =
      diagX D m e t k*f.coeff k := by
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simp [i]
    intro j _ hj
    simp [show k ≠ j.val by intro he; exact hj (Fin.ext he.symm)]
  have h₂ : (∑ j : Idx D, (if k = j.val+1 then up D j.val else 0)*f.coeff j.val) =
      lowerBack D k * f.coeff (k-1) := by
    cases k with
    | zero => simp [lowerBack]
    | succ k =>
      let l : Idx D := ⟨k,by omega⟩
      rw [Finset.sum_eq_single_of_mem l (Finset.mem_univ _)]
      · simp [l, lowerBack]
      intro j _ hj
      simp [show k ≠ j.val by intro he; exact hj (Fin.ext he.symm)]
  have h₃ : (∑ j : Idx D, (if j.val = k+1 then downX m j.val else 0)*f.coeff j.val) =
      downX m (k+1)*f.coeff (k+1) := by
    by_cases hkd : k = D
    · have hne (j : Idx D) : j.val ≠ k+1 := by omega
      simp [hne,coeff_eq_zero_of_natDegree_lt (show f.natDegree < k+1 by omega)]
    let l : Idx D := ⟨k+1,by omega⟩
    rw [Finset.sum_eq_single_of_mem l (Finset.mem_univ _)]
    · simp [l]
    intro j _ hj
    simp [show j.val ≠ k+1 by intro he; exact hj (Fin.ext he)]
  simp only [i, xMatrix, tri, Matrix.of_apply, add_mul, Finset.sum_add_distrib, h₁, h₂, h₃] at h
  linarith only [h]

theorem reverse_row_eq {D : ℕ} {m e t μ : ℝ} {f : ℝ[X]} (hf : f ≠ 0)
    (hop : op D m e t f = C μ*f) {k : ℕ} (hk : k < D) :
    ((k:ℝ)+1)^3 * f.coeff (D-(k+1)) =
    (μ - diagX D m e t ((D:ℝ)-k))*f.coeff (D-k) -
    upperBack D m k*f.coeff (D-(k-1)) := by
  have h := row_eq hf hop (show D-k ≤ D by omega)
  rw [lowerBack, ite_eq_right (by omega : D-k ≠ 0), Nat.cast_sub hk.le, Nat.sub_sub,
    show up D ((D:ℝ)-k-1) = ((k:ℝ)+1)^3 by unfold up; ring] at h
  by_cases h₀ : k = 0
  · subst k
    simp [coeff_eq_zero_of_natDegree_lt (show f.natDegree < D+1 by rw [eigen_degree hf hop]; omega)] at h
    simp [upperBack]
    linarith only [h]
  · rw [upperBack, ite_eq_right h₀, show D-(k-1) = D-k+1 by omega]
    linarith only [h]

theorem inner_rec_all {m : ℝ} (hm : 0 ≤ m) (j k : ℕ) :
    downX m (k+1) * (innerProfile m j).coeff (k+1) =
      (j-(k : ℝ))*(innerProfile m j).coeff k := by
  rcases lt_trichotomy k j with hl|he|hg
  · exact inner_recurrence hm hl
  have hd := (both_profiles hm j 0).1.2.1
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), he, sub_self, zero_mul, mul_zero]
  · have hd := (both_profiles hm j 0).1.2.1
    rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega),
      mul_zero,mul_zero]

theorem outer_rec_all (n k : ℕ) :
    ((k:ℝ)+1)^3 * (outerProfile n).coeff (k+1) =
      ((k:ℝ)-n)*(outerProfile n).coeff k := by
  have hd := (both_profiles (le_refl (0:ℝ)) 0 n).2.2.1
  rcases lt_trichotomy k n with hl|he|hg
  · linarith only [outer_recurrence hl]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), he, sub_self, zero_mul, mul_zero]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega),
      mul_zero,mul_zero]

theorem profile_const_nonzero {p : ℝ[X]} {n : ℕ} (hp : AllSimplePositive p n) :
    p.coeff 0 ≠ 0 := by
  rw [coeff_zero_eq_eval_zero]
  exact fun h => (lt_irrefl (0:ℝ)) (hp.2.2.2.2 _ ((mem_roots hp.1).mpr h))

end PolynomialEigenfunctionZeros

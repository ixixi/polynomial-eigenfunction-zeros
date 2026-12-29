module

public import PolynomialEigenfunctionZeros.FiveFinite
public import PolynomialEigenfunctionZeros.Profiles

/-! Boundary-scaled recurrences in the X-basis. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros
open Polynomial Matrix

def fiveXMatrix (D : ℕ) (A B G H T : ℝ) :=
  tri D (fun k => fiveDiagX D A B G H T k) (fun k => fiveUp (D : ℝ) G H k) (fun k => fiveDownX A B k)

theorem fiveCoeff_op (D : ℕ) (A B G H T : ℝ) (f : ℝ[X]) (hd : f.natDegree ≤ D) (i : Idx D) :
    (fiveOp D A B G H T f).coeff i.val =
      (fiveXMatrix D A B G H T *ᵥ fun j => f.coeff j.val) i := by
  have hex : f = ∑ j : Idx D, C (f.coeff j.val)*X^j.val := by
    rw [Fin.sum_univ_eq_sum_range (fun j => C (f.coeff j)*X^j)]
    exact f.as_sum_range_C_mul_X_pow' (by omega)
  conv_lhs => pattern fiveOp _ _ _ _ _ _ f; rw [hex]
  rw [fiveOp_sum, finsetSum_coeff, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [fiveOp_C_mul, fiveOp_X_pow]
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, fiveXMatrix, tri, Matrix.of_apply]
  by_cases h : j.val = 0
  · simp [h, fiveDownX]
    split_ifs <;> ring
  · have hiff : i.val=j.val-1 ↔ j.val=i.val+1 := by omega
    simp only [hiff]
    split_ifs <;> ring

def fiveLowerBack (D : ℕ) (G H : ℝ) (k : ℕ) : ℝ := if k=0 then 0 else fiveUp (D : ℝ) G H ((k:ℝ)-1)
def fiveUpperBack (D : ℕ) (A B : ℝ) (k : ℕ) : ℝ :=
  if k=0 then 0 else fiveDownX A B ((D:ℝ)-k+1)

theorem fiveRow_eq {D : ℕ} {A B G H T μ : ℝ} {f : ℝ[X]} (hd : f.natDegree ≤ D)
    (hop : fiveOp D A B G H T f = C μ*f) {k : ℕ} (hk : k ≤ D) :
    fiveDownX A B (k+1)*f.coeff (k+1) =
    (μ - fiveDiagX D A B G H T k)*f.coeff k - fiveLowerBack D G H k*f.coeff (k-1) := by
  let i : Idx D := ⟨k, by omega⟩
  have h := fiveCoeff_op D A B G H T f hd i
  rw [hop, coeff_C_mul, Matrix.mulVec, dotProduct] at h
  have h₁ : (∑ j : Idx D, (if k = j.val then fiveDiagX D A B G H T j.val else 0)*f.coeff j.val) =
      fiveDiagX D A B G H T k*f.coeff k := by
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simp [i]
    intro j _ hj
    simp [show k ≠ j.val by intro he; exact hj (Fin.ext he.symm)]
  have h₂ : (∑ j : Idx D, (if k = j.val+1 then fiveUp (D : ℝ) G H j.val else 0)*f.coeff j.val) =
      fiveLowerBack D G H k * f.coeff (k-1) := by
    cases k with
    | zero => simp [fiveLowerBack]
    | succ k =>
      let l : Idx D := ⟨k,by omega⟩
      rw [Finset.sum_eq_single_of_mem l (Finset.mem_univ _)]
      · simp [l, fiveLowerBack]
      intro j _ hj
      simp [show k ≠ j.val by intro he; exact hj (Fin.ext he.symm)]
  have h₃ : (∑ j : Idx D, (if j.val = k+1 then fiveDownX A B j.val else 0)*f.coeff j.val) =
      fiveDownX A B (k+1)*f.coeff (k+1) := by
    by_cases hkd : k = D
    · have hne (j : Idx D) : j.val ≠ k+1 := by omega
      simp [hne,coeff_eq_zero_of_natDegree_lt (show f.natDegree < k+1 by omega)]
    let l : Idx D := ⟨k+1,by omega⟩
    rw [Finset.sum_eq_single_of_mem l (Finset.mem_univ _)]
    · simp [l]
    intro j _ hj
    simp [show j.val ≠ k+1 by intro he; exact hj (Fin.ext he)]
  simp only [i, fiveXMatrix, tri, Matrix.of_apply, add_mul, Finset.sum_add_distrib, h₁, h₂, h₃] at h
  linarith only [h]

theorem fiveReverse_row_eq {D : ℕ} {A B G H T μ : ℝ} {f : ℝ[X]} (hd : f.natDegree ≤ D)
    (hop : fiveOp D A B G H T f = C μ*f) {k : ℕ} (hk : k < D) :
    ((k:ℝ)+1)*(k+G)*(k+H) * f.coeff (D-(k+1)) =
    (μ - fiveDiagX D A B G H T ((D:ℝ)-k))*f.coeff (D-k) -
    fiveUpperBack D A B k*f.coeff (D-(k-1)) := by
  have h := fiveRow_eq hd hop (show D-k ≤ D by omega)
  rw [fiveLowerBack, ite_eq_right (by omega : D-k ≠ 0), Nat.cast_sub hk.le, Nat.sub_sub,
    show fiveUp (D : ℝ) G H ((D:ℝ)-k-1) = ((k:ℝ)+1)*(k+G)*(k+H) by unfold fiveUp; ring] at h
  by_cases h₀ : k = 0
  · subst k
    simp [coeff_eq_zero_of_natDegree_lt (show f.natDegree < D+1 by omega)] at h
    simp [fiveUpperBack]
    linarith only [h]
  · rw [fiveUpperBack, ite_eq_right h₀, show D-(k-1) = D-k+1 by omega]
    linarith only [h]

theorem fiveProfile_rec_all {a b h : ℝ} (ha : 0 < a) (hb : 0 < b) (hh : 0 < h)
    (n k : ℕ) :
    h*(k+1 : ℝ)*(a+k)*(b+k)*(profile a b h n).coeff (k+1) +
      (n-(k:ℝ))*(profile a b h n).coeff k = 0 := by
  have hd := (profile_simple ha hb hh n).2.1
  rcases lt_trichotomy k n with hl|he|hg
  · exact profile_recurrence ha hb h hl
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), he, sub_self, zero_mul, mul_zero, add_zero]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega),
      mul_zero,mul_zero,add_zero]

end PolynomialEigenfunctionZeros

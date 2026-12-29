module

public import PolynomialEigenfunctionZeros.JacobiCuts

/-! Extending each finite Jacobi matrix to a positive infinite recurrence. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros
open Polynomial Matrix Filter Topology Set

def arrayB (ρ : ℝ) (D : ℕ) (m e τ : ℝ) (k : ℕ) :=
  if k ≤ D then diagonalEntry D m e τ k else upper ρ
def arrayA (D : ℕ) (m e τ : ℝ) (k : ℕ) :=
  if k ≤ D then off D m e τ k else (D:ℝ)⁻¹

theorem array_cut (ρ : ℝ) (D : ℕ) (m e τ : ℝ) :
    jacobiCut (arrayB ρ D m e τ) (arrayA D m e τ) (D+1) = scaledJac D m e τ := by
  rw [scaledJac_cut]
  ext i j
  simp only [jacobiCut,arrayB,arrayA,of_apply,ite_eq_left (show i.val ≤ D by omega),
    ite_eq_left (show j.val ≤ D by omega)]

theorem array_positive {D k : ℕ} {m e τ : ℝ} (hd : 0 < D) (hm : -1 < m)
    (he : e = 0 ∨ e = 1) (ht : 0 < fiveShift D m e τ) (hk : 0 < k) : 0 < arrayA D m e τ k := by
  unfold arrayA
  split
  · rename_i h
    have hu := up_pos (show (k:ℝ)-1 < D by linarith [show (k:ℝ) ≤ D by exact_mod_cast h])
    have hc : 0 < downY D m e τ k := by
      rw [← fiveDescent_specialize he]
      exact fiveDownY_pos (by linarith) (by linarith) zero_lt_one zero_lt_one ht
        (by exact_mod_cast hk) (by exact_mod_cast h)
    exact div_pos (Real.sqrt_pos.mpr (mul_pos hu hc)) (by positivity)
  · positivity

def arrayNorm (a : ℕ → ℝ) (k : ℕ) := ∏ i ∈ Finset.range k, a (i+1)

def arrayPoly (b a : ℕ → ℝ) (k : ℕ) := C (arrayNorm a k)⁻¹ * cutPolynomial b a k

variable {b a : ℕ → ℝ}

theorem norm_positive (ha : ∀ k, 0 < k → 0 < a k) (n : ℕ) : 0 < arrayNorm a n :=
  Finset.prod_pos fun i _ => ha _ (Nat.succ_pos i)

theorem cut_normalized (b : ℕ → ℝ) (ha : ∀ k, 0 < k → 0 < a k) (n : ℕ) :
    C (a (n+1)) * arrayPoly b a (n+1) = C (arrayNorm a n)⁻¹ * cutPolynomial b a (n+1) := by
  have h : arrayNorm a (n+1) = arrayNorm a n * a (n+1) := Finset.prod_range_succ _ _
  have hc : a (n+1) * (arrayNorm a (n+1))⁻¹ = (arrayNorm a n)⁻¹ := by
    rw [h,_root_.mul_inv_rev,← mul_assoc,mul_inv_cancel₀ (ha _ (Nat.succ_pos _)).ne',one_mul]
  rw [arrayPoly,← mul_assoc,← map_mul,hc]

theorem array_recurrence (b : ℕ → ℝ) (ha : ∀ k, 0 < k → 0 < a k) :
    arrayPoly b a 0 = 1 ∧
    X = C (a 1) * arrayPoly b a 1 + C (b 0) ∧
    ∀ n, X * arrayPoly b a (n+1) = C (a (n+2)) * arrayPoly b a (n+2) +
      C (b (n+1)) * arrayPoly b a (n+1) + C (a (n+1)) * arrayPoly b a n := by
  refine ⟨by simp [arrayPoly,arrayNorm,(cut_start b a).1],?_,?_⟩
  · rw [cut_normalized b ha 0,(cut_start b a).2]
    simp [arrayNorm]
  intro n
  rw [cut_normalized b ha (n+1),cut_recurrence]
  have h : arrayNorm a (n+1) = arrayNorm a n * a (n+1) := Finset.prod_range_succ _ _
  have hc : (arrayNorm a n)⁻¹ = a (n+1) * (arrayNorm a (n+1))⁻¹ := by
    rw [h,_root_.mul_inv_rev,← mul_assoc,mul_inv_cancel₀ (ha _ (Nat.succ_pos _)).ne',one_mul]
  unfold arrayPoly
  rw [hc,map_mul]
  ring

theorem array_roots {D : ℕ} {m e τ : ℝ} {v : Idx D → ℝ} (ρ : ℝ)
    (hd : 0 < D) (hm : -1 < m) (he : e = 0 ∨ e = 1)
    (ht : 0 < fiveShift D m e τ) (hv : ordered D m e τ v) :
    (arrayPoly (arrayB ρ D m e τ) (arrayA D m e τ) (D+1)).roots =
      Finset.univ.val.map (scaledValue v) := by
  have hp := norm_positive (a := arrayA D m e τ)
    (fun _ hk => array_positive hd hm he ht hk) (D+1)
  have heq : cutPolynomial (arrayB ρ D m e τ) (arrayA D m e τ) (D+1) =
      ∏ i, (X-C (scaledValue v i)) := by
    rw [← cut_spectrum hd hm he ht hv,cutPolynomial,cutPolynomial,array_cut,← scaledJac_cut]
  rw [arrayPoly,roots_C_mul _ (inv_ne_zero hp.ne'), heq, factored_roots]

end PolynomialEigenfunctionZeros

module
public import PolynomialEigenfunctionZeros.EulerForm
public import PolynomialEigenfunctionZeros.FivePreserver

/-! Brändén's common-sign condition specialized on both sides.
The direct failure of preservation is also recorded. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros
open Polynomial

def PreservesRealZeros (T : ℝ[X] → ℝ[X]) : Prop := ∀ p : ℝ[X], p.Splits → (T p).Splits

/-- Proposition 2.4(2) with M = 0 and N = 3, keeping just the two end coefficients. -/
def CommonSignTheorem : Prop :=
  ∀ Q₀ Q₁ Q₂ Q₃ : ℝ[X], Q₀ ≠ 0 → Q₃ ≠ 0 →
    PreservesRealZeros (fun f => Q₃*derivative (derivative (derivative f)) +
      Q₂*derivative (derivative f) + Q₁*derivative f + Q₀*f) →
    0 ≤ Q₀.coeff Q₀.natDegree * Q₃.coeff (Q₀.natDegree+3)

theorem opposite_degrees {D : ℕ} (hd : 0 < D) :
    (C (D:ℝ)^3 * X).natDegree = 1 ∧ (third (X : ℝ[X])).natDegree = 4 := by
  have hz : C (D:ℝ)^3 ≠ 0 := pow_ne_zero _ (C_ne_zero.mpr (by positivity))
  constructor
  · rw [natDegree_mul hz X_ne_zero,natDegree_pow,natDegree_C,natDegree_X]
  · unfold third
    rw [show (4 : ℝ[X]) = C (4 : ℝ) by rw [C_ofNat],
      natDegree_mul (neg_ne_zero.mpr (pow_ne_zero _ X_ne_zero))
        (pow_ne_zero _ (X_sub_C_ne_zero _)),natDegree_neg,
      natDegree_pow,natDegree_pow,natDegree_X,natDegree_X_sub_C]

theorem opposite_signs {D : ℕ} (hd : 0 < D) :
    let Q₀ : ℝ[X] := C (D:ℝ)^3 * X
    let Q₃ : ℝ[X] := third X
    Q₀ ≠ 0 ∧ Q₃ ≠ 0 ∧ Q₀.coeff Q₀.natDegree * Q₃.coeff (Q₀.natDegree+3) < 0 := by
  intro Q₀ Q₃
  obtain ⟨h₀,h₃⟩ := opposite_degrees hd
  exact ⟨fun h => by rw [show C (D:ℝ)^3 * X = 0 from h,natDegree_zero] at h₀; contradiction,
    fun h => by rw [show third (X:ℝ[X]) = 0 from h,natDegree_zero] at h₃; contradiction,
    by rw [show Q₀.natDegree + 3 = Q₃.natDegree by rw [show Q₀.natDegree = 1 from h₀,
          show Q₃.natDegree = 4 from h₃]]
       exact (opposite_coefficients hd).2.2⟩

theorem from_common_sign (h : CommonSignTheorem) {D : ℕ} (hd : 0 < D) (m e t : ℝ) :
    ¬ PreservesRealZeros (op D m e t) := by
  obtain ⟨h₀,h₃,hs⟩ := opposite_signs hd
  intro hp
  exact hs.not_ge (h _ (first (C (D:ℝ)) (C m) (C e) (C t) X)
    (second (C (D:ℝ)) (C m) X) _ h₀ h₃ hp)

theorem not_preserving {D : ℕ} (hd : 0 < D) {m : ℝ} (hm : -1 < m) (e t : ℝ) :
    ¬ PreservesRealZeros (op D m e t) := by
  cases D with
  | zero => omega
  | succ k =>
    intro hp
    rw [Nat.cast_succ] at hp
    exact (fails_preservation k m e t hm).2 (hp _ (fails_preservation k m e t hm).1)

end PolynomialEigenfunctionZeros

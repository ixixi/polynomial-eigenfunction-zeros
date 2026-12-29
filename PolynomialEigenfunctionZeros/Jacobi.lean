module

public import PolynomialEigenfunctionZeros.Operator
public import Mathlib.Analysis.Matrix.Spectrum

/-! Diagonal similarity and simplicity of the finite Jacobi spectrum. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros
open Matrix Polynomial

abbrev Idx (D : ℕ) := Fin (D+1)

def tri (D : ℕ) (b u c : ℕ → ℝ) : Matrix (Idx D) (Idx D) ℝ :=
  Matrix.of fun i j =>
    (if i.val = j.val then b j.val else 0) +
    (if i.val = j.val+1 then u j.val else 0) +
    (if j.val = i.val+1 then c j.val else 0)

def coupling (u c : ℕ → ℝ) (k : ℕ) := Real.sqrt (u k*c (k+1))

def jacobi (D : ℕ) (b a : ℕ → ℝ) :=
  tri D b a (fun k => a (k-1))

def weight (u c : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | k+1 => weight u c k * u k / coupling u c k

variable {D : ℕ} {b u c a : ℕ → ℝ}

theorem jacobi_hermitian (D : ℕ) (b a : ℕ → ℝ) : (jacobi D b a).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  simp only [jacobi, tri, Matrix.of_apply, star_trivial]
  split_ifs <;> first | omega | simp_all

theorem coupling_pos {k : ℕ} (hu : 0 < u k) (hc : 0 < c (k+1)) :
    0 < coupling u c k := Real.sqrt_pos_of_pos (mul_pos hu hc)

theorem weight_pos (hu : ∀ k < D, 0 < u k) (hc : ∀ k < D, 0 < c (k+1)) :
    ∀ k ≤ D, 0 < weight u c k := by
  intro k hk
  induction k with
  | zero => simp [weight]
  | succ k ih =>
    rw [weight]
    exact div_pos (mul_pos (ih (by omega)) (hu k hk)) (coupling_pos (hu k hk) (hc k hk))

theorem intertwine (b : ℕ → ℝ) (hu : ∀ k < D, 0 < u k) (hc : ∀ k < D, 0 < c (k+1)) :
    let W := diagonal (fun i : Idx D => weight u c i.val)
    tri D b u c * W = W * jacobi D b (coupling u c) := by
  intro W
  ext i j
  dsimp only [W]
  rw [mul_diagonal, diagonal_mul]
  simp only [tri, jacobi, Matrix.of_apply]
  by_cases h : i.val = j.val
  · simp [h, mul_comm]
  by_cases hp : i.val = j.val+1
  · have hj : j.val < D := by omega
    have ha := (coupling_pos (hu _ hj) (hc _ hj)).ne'
    simp [hp, weight, show j.val ≠ j.val+1+1 by omega]
    field_simp
  by_cases hm : j.val = i.val+1
  · have hi : i.val < D := by omega
    have ha := (coupling_pos (hu _ hi) (hc _ hi)).ne'
    have hs : coupling u c i.val ^ 2 = u i.val * c (i.val+1) :=
      Real.sq_sqrt (mul_pos (hu _ hi) (hc _ hi)).le
    simp [hm, weight, show i.val ≠ i.val+1+1 by omega]
    field_simp
    rw [hs]
    ring
  simp [h,hp,hm]

theorem similar_charpoly (b : ℕ → ℝ) (hu : ∀ k < D, 0 < u k) (hc : ∀ k < D, 0 < c (k+1)) :
    (tri D b u c).charpoly = (jacobi D b (coupling u c)).charpoly := by
  let W := diagonal (fun i : Idx D => weight u c i.val)
  let V := diagonal (fun i : Idx D => (weight u c i.val)⁻¹)
  have hwv : W*V = 1 := by
    rw [show W*V = _ from diagonal_mul_diagonal _ _]
    convert diagonal_one (n := Idx D) (α := ℝ) using 2
    exact funext fun i => mul_inv_cancel₀ (weight_pos hu hc _ (by omega)).ne'
  have hvw : V*W = 1 := by
    rw [show V*W = _ from diagonal_mul_diagonal _ _]
    convert diagonal_one (n := Idx D) (α := ℝ) using 2
    exact funext fun i => inv_mul_cancel₀ (weight_pos hu hc _ (by omega)).ne'
  have hint : tri D b u c * W = W * jacobi D b (coupling u c) := intertwine b hu hc
  calc
    _ = (tri D b u c * W * V).charpoly := by rw [mul_assoc, hwv, mul_one]
    _ = _ := by rw [hint, charpoly_mul_comm, ← mul_assoc, hvw, one_mul]

theorem first_determines {v : Idx D → ℝ} {μ : ℝ}
    (hc : ∀ k < D, c (k+1) ≠ 0) (he : tri D b u c *ᵥ v = μ • v) (h₀ : v 0 = 0) :
    v = 0 := by
  suffices H : ∀ k, ∀ hk : k < D+1, v ⟨k,hk⟩ = 0 from funext fun i => H i.val i.isLt
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    cases k with
    | zero => exact h₀
    | succ k =>
      let i : Idx D := ⟨k, by omega⟩
      let j : Idx D := ⟨k+1, hk⟩
      have hi : v i = 0 := ih k (by omega) _
      have hs := congrFun he i
      rw [Pi.smul_apply, hi, smul_zero, Matrix.mulVec, dotProduct] at hs
      rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)] at hs
      · have hji : tri D b u c i j = c (k+1) := by simp [tri, i, j, show k ≠ k+1+1 by omega]
        rw [hji] at hs
        exact (mul_eq_zero.mp hs).resolve_left (hc k (by omega))
      · intro l _ hl
        rcases lt_or_ge l.val (k+1) with h|h
        · rw [show v l = 0 from ih l.val h _, mul_zero]
        · have hn : l.val ≠ k+1 := fun heq => hl (Fin.ext heq)
          have hn' : k ≠ l.val+1 := by omega
          simp [tri, i, hn, hn', show k ≠ l.val by omega]

theorem jacobi_simple (ha : ∀ k < D, 0 < a k) :
    Function.Injective (jacobi_hermitian D b a).eigenvalues := by
  let h := jacobi_hermitian D b a
  let B := h.eigenvectorBasis
  let v := fun i => (B i).ofLp
  have hc : ∀ k < D, (fun k => a (k-1)) (k+1) ≠ 0 := fun k hk => (ha k hk).ne'
  have hv (i) : jacobi D b a *ᵥ v i = h.eigenvalues i • v i := h.mulVec_eigenvectorBasis i
  intro i j hij
  by_contra hne
  have hi : v i 0 ≠ 0 := by
    intro hz
    have he := first_determines hc (hv i) hz
    exact B.orthonormal.ne_zero i (PiLp.ext (fun k => congrFun he k))
  let d := v j 0 / v i 0
  have hz : (d • v i - v j) 0 = 0 := by
    simp [d, hi]
  have he : jacobi D b a *ᵥ (d • v i - v j) = h.eigenvalues i • (d • v i - v j) := by
    rw [mulVec_sub, mulVec_smul, hv, hv, smul_sub, smul_comm d, show h.eigenvalues i = _ from hij]
  have hd : d • v i = v j := sub_eq_zero.mp (first_determines hc he hz)
  exact (linearIndepOn_pair_iff B hne (B.orthonormal.ne_zero i)).mp
    (B.orthonormal.linearIndependent.linearIndepOn _) d (PiLp.ext (fun k => congrFun hd k))

theorem simple_spectrum (b : ℕ → ℝ) (hu : ∀ k < D, 0 < u k) (hc : ∀ k < D, 0 < c (k+1)) :
    ∃ μ : Idx D → ℝ, Function.Injective μ ∧
    (tri D b u c).charpoly = ∏ j, (X - C (μ j)) := by
  refine ⟨(jacobi_hermitian D b (coupling u c)).eigenvalues,
    jacobi_simple (fun k hk => coupling_pos (hu k hk) (hc k hk)), ?_⟩
  rw [similar_charpoly b hu hc]
  simpa using (jacobi_hermitian D b (coupling u c)).charpoly_eq

end PolynomialEigenfunctionZeros

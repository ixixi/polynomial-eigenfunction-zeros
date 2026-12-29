module

public import PolynomialEigenfunctionZeros.Persistence

/-! The ordered branches at finite time and at infinity. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros
open Polynomial Filter Topology Matrix

variable {D : ℕ} {m e t : ℝ}

def slope (D : ℕ) := tri D (fun k => k) (fun _ => 0) (fun k => 4*k)

theorem y_affine (D : ℕ) (m e t : ℝ) :
    yMatrix D m e t = yMatrix D m e 0 + t • slope D := by
  ext i j
  simp only [yMatrix, slope, tri, Matrix.of_apply, diagY, downY, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> ring

theorem slope_charpoly (D : ℕ) :
    (slope D).charpoly = ∏ i : Idx D, (X - C (i.val:ℝ)) := by
  have h : (slope D).IsUpperTriangular := by
    intro i j hij
    have h : j.val < i.val := hij
    simp [slope, tri, show i.val ≠ j.val by omega, show j.val ≠ i.val+1 by omega]
  rw [charpoly_of_isUpperTriangular _ h]
  simp [slope,tri]

def ordered (D : ℕ) (m e t : ℝ) (v : Idx D → ℝ) :=
  StrictMono v ∧ (yMatrix D m e t).charpoly = ∏ i, (X - C (v i))

theorem determinant_factored {A : Matrix (Idx D) (Idx D) ℝ} {v : Idx D → ℝ}
    (hv : A.charpoly = ∏ i, (X - C (v i))) (x : ℝ) :
    (scalar _ x - A).det = factored v x := by
  rw [← eval_charpoly, hv, eval_prod]
  simp [factored]

theorem scaled_factored {A : Matrix (Idx D) (Idx D) ℝ} {v : Idx D → ℝ}
    (hv : A.charpoly = ∏ i, (X - C (v i))) (ht : 0 < t) (x : ℝ) :
    (scalar _ x - t⁻¹ • A).det = factored (fun i => v i/t) x := by
  have h : scalar (Idx D) x = t⁻¹ • scalar _ (x*t) := by
    ext i j
    simp [Matrix.scalar_apply,diagonal_apply]
    split_ifs <;> field_simp
  rw [h, ← smul_sub, Matrix.det_smul, determinant_factored hv]
  unfold factored
  rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  field_simp

variable {α : Type} {l : Filter α} {s : α → ℝ} {v : α → Idx D → ℝ}

theorem finite_continuation {w : Idx D → ℝ} (hw : ordered D m e t w)
    (hv : ∀ n, ordered D m e (s n) (v n)) (hs : Tendsto s l (𝓝 t)) (i : Idx D) :
    Tendsto (fun n => v n i) l (𝓝 (w i)) := by
  refine ordered_limit (fun n => (hv n).1) hw.1 (fun x => ?_) i
  have hc : Continuous (fun r : ℝ => (scalar (Idx D) x - (yMatrix D m e 0 + r • slope D)).det) :=
    (continuous_const.sub (continuous_const.add (continuous_id'.smul continuous_const))).matrix_det
  have h := (hc.tendsto t).comp hs
  simp only [Function.comp_def,← y_affine,determinant_factored hw.2,
    fun n => determinant_factored (hv n).2] at h
  exact h

theorem infinite_continuation (hv : ∀ n, ordered D m e (s n) (v n))
    (hs : Tendsto s l atTop) (hs' : ∀ n, 0 < s n) (i : Idx D) :
    Tendsto (fun n => v n i / s n) l (𝓝 (i.val:ℝ)) := by
  refine ordered_limit (v := fun j : Idx D => (j.val:ℝ))
    (w := fun n j => v n j/s n) (fun n a b h => div_lt_div_of_pos_right
      ((hv n).1 h) (hs' n)) (fun _ _ h => Nat.cast_lt.mpr h) (fun x => ?_) i
  have hc : Continuous (fun r : ℝ =>
      (scalar (Idx D) x - (r • yMatrix D m e 0 + slope D)).det) :=
    (continuous_const.sub ((continuous_id'.smul continuous_const).add continuous_const)).matrix_det
  have h := (hc.tendsto 0).comp (tendsto_inv_atTop_zero.comp hs)
  simp only [Function.comp_def,zero_smul,zero_add, determinant_factored (slope_charpoly D)] at h
  apply h.congr'
  refine Eventually.of_forall fun n => ?_
  dsimp only
  rw [← scaled_factored (hv n).2 (hs' n), y_affine D m e (s n),smul_add,smul_smul,
    inv_mul_cancel₀ (hs' n).ne', one_smul]

end PolynomialEigenfunctionZeros

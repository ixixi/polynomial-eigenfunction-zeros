module
public import PolynomialEigenfunctionZeros.Moments

/-! Characteristic polynomials of all initial segments of a Jacobi array. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros
open Matrix Polynomial

def jacobiCut (b a : ℕ → ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if i.val = j.val then b i.val
    else if i.val = j.val+1 then a i.val else if j.val = i.val+1 then a j.val else 0

def cutPolynomial (b a : ℕ → ℝ) (n : ℕ) := (jacobiCut b a n).charpoly

theorem cut_submatrix {b a : ℕ → ℝ} {n k : ℕ} (h : k ≤ n) :
    (jacobiCut b a n).submatrix (Fin.castLE h) (Fin.castLE h) = jacobiCut b a k := by
  ext i j; rfl

theorem scaledJac_cut (D : ℕ) (m e t : ℝ) :
    scaledJac D m e t = jacobiCut (diagonalEntry D m e t) (off D m e t) (D+1) := by
  ext i j
  simp only [scaledJac,sym,jacobi,tri,jacobiCut,off,diagonalEntry,
    Matrix.smul_apply,smul_eq_mul,Matrix.of_apply]
  split_ifs with h₁ h₂ h₃ h₄ h₅ h₆ <;> try omega
  all_goals simp_all only [Nat.add_sub_cancel,add_zero,zero_add,mul_zero,div_eq_inv_mul]

variable (b a : ℕ → ℝ)

theorem cut_start : cutPolynomial b a 0 = 1 ∧ cutPolynomial b a 1 = X-C (b 0) := by
  simp [cutPolynomial,Matrix.charpoly,Matrix.det_unique,jacobiCut]

theorem cut_monic (n : ℕ) : (cutPolynomial b a n).Monic := Matrix.charpoly_monic _

theorem cut_degree (n : ℕ) : (cutPolynomial b a n).natDegree = n := by
  simp [cutPolynomial, Matrix.charpoly_natDegree_eq_dim]

theorem cut_entries (n : ℕ) (i j : Fin n) :
    (jacobiCut b a n).charmatrix i j = if i.val = j.val then X-C (b i.val)
    else if i.val = j.val+1 then -C (a i.val) else if j.val = i.val+1 then -C (a j.val) else 0 := by
  by_cases h : i = j
  · subst j; simp [jacobiCut]
  have hn : i.val ≠ j.val := fun he => h (Fin.ext he)
  rw [Matrix.charmatrix_apply_ne _ _ _ h]
  simp only [jacobiCut,of_apply,ite_eq_right hn]
  split_ifs <;> simp

theorem cut_tail (n : ℕ) :
    (jacobiCut b a (n+1)).charmatrix.submatrix Fin.castSucc Fin.castSucc =
      (jacobiCut b a n).charmatrix := by
  ext i j
  simp only [submatrix_apply,cut_entries,Fin.val_castSucc]

theorem cut_minor (n : ℕ) :
    ((jacobiCut b a (n+2)).charmatrix.submatrix Fin.castSucc
      (Fin.succAbove (Fin.castSucc (Fin.last n)))).det = -C (a (n+1)) * cutPolynomial b a n := by
  let B := (jacobiCut b a (n+2)).charmatrix.submatrix Fin.castSucc
    (Fin.succAbove (Fin.castSucc (Fin.last n)))
  have hlast : B (Fin.last n) (Fin.last n) = -C (a (n+1)) := by simp [B,jacobiCut, show n ≠ n+1+1 by omega]
  have hzero (i : Fin n) : B i.castSucc (Fin.last n) = 0 := by
    simp [B,jacobiCut,show i.val ≠ n+1+1 by omega, show n ≠ i.val by omega, show i.val ≠ n+1 by omega]
  have hminor : B.submatrix Fin.castSucc Fin.castSucc = (jacobiCut b a n).charmatrix := by
    ext; simp [B,cut_entries]
  change B.det = _
  simp [Matrix.det_succ_column B (Fin.last n), Fin.sum_univ_castSucc,hlast,hzero,hminor,
    cutPolynomial,Matrix.charpoly]

theorem cut_recurrence (n : ℕ) :
    cutPolynomial b a (n+2) = (X-C (b (n+1))) * cutPolynomial b a (n+1) -
      C (a (n+1))^2 * cutPolynomial b a n := by
  change (jacobiCut b a (n+2)).charmatrix.det = _
  rw [Matrix.det_succ_row _ (Fin.last _), Fin.sum_univ_castSucc]
  simp only [cut_entries,cut_tail, Fin.val_last, Fin.val_castSucc, Fin.succAbove_last]
  rw [Finset.sum_eq_single_of_mem (Fin.last n) (Finset.mem_univ _)]
  · rw [cut_minor, Fin.val_last, Odd.neg_one_pow ⟨n, by ring⟩,
      Even.neg_one_pow ⟨n + 1, rfl⟩]
    simp [cutPolynomial,Matrix.charpoly]
    ring
  · intro i _ hi
    have h : i.val ≠ n := fun he => hi (Fin.ext he)
    split_ifs <;> first | omega | ring


theorem cut_spectrum {D : ℕ} {m e τ : ℝ} {v : Idx D → ℝ}
    (hd : 0 < D) (hm : -1 < m) (he : e = 0 ∨ e = 1)
    (ht : 0 < fiveShift D m e τ) (hv : ordered D m e τ v) :
    cutPolynomial (diagonalEntry D m e τ) (off D m e τ) (D+1) =
      ∏ i, (X-C (scaledValue v i)) := by
  rw [cutPolynomial,← scaledJac_cut]
  apply Polynomial.funext
  intro x
  let d := (D:ℝ)^3
  have hd' : d ≠ 0 := by unfold d; positivity
  have h : (scalar (Idx D)) x - scaledJac D m e τ =
      d⁻¹ • ((scalar (Idx D)) (d*x) - sym D m e τ) := by
    rw [smul_sub,scaledJac]
    congr 1
    ext i j
    simp [scalar_apply,diagonal_apply,d,hd.ne']
  rw [Matrix.eval_charpoly,h,Matrix.det_smul,← Matrix.eval_charpoly,← sym_charpoly D hm he ht,hv.2,
    eval_prod,eval_prod]
  simp only [eval_sub,eval_X,eval_C]
  rw [← Finset.card_univ,← Finset.prod_const,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  change d⁻¹ * (d*x - v i) = x - v i / d
  field_simp

end PolynomialEigenfunctionZeros

module

public import PolynomialEigenfunctionZeros.FiveSharp

/-! Rows of the normalized symmetric matrix, including the two boundary rows. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros
open Polynomial Matrix

def entry (D : ℕ) (m e τ : ℝ) (k : ℕ) :=
  Real.sqrt (up D ((k:ℝ)-1)*downY D m e τ k)

def sym (D : ℕ) (m e τ : ℝ) :=
  jacobi D (fun k => diagY D m e τ k) (fun k => entry D m e τ (k+1))

def scaledJac (D : ℕ) (m e τ : ℝ) := ((D:ℝ)^3)⁻¹ • sym D m e τ

def off (D : ℕ) (m e τ : ℝ) (k : ℕ) := entry D m e τ k / (D:ℝ)^3
def diagonalEntry (D : ℕ) (m e τ : ℝ) (k : ℕ) := diagY D m e τ k / (D:ℝ)^3

variable {D : ℕ} {m e τ : ℝ}

def prev (i : Idx D) : Idx D := ⟨i.val-1, by omega⟩
def nextSite (i : Idx D) : Idx D := ⟨min (i.val+1) D, by omega⟩

theorem entry_zero (D : ℕ) (m e τ : ℝ) : entry D m e τ 0 = 0 := by simp [entry, downY]

theorem entry_last (D : ℕ) (m e τ : ℝ) : entry D m e τ (D+1) = 0 := by simp [entry, up]

theorem fiveDescent_specialize {e : ℝ} (he : e = 0 ∨ e = 1) (d m τ k : ℝ) :
    fiveDownY d ((m+1)/2) (1+m/2) 1 1 (fiveShift d m e τ) k = downY d m e τ k := by
  unfold fiveDownY fiveShift downY
  rcases he with rfl|rfl <;> ring

theorem fiveMatrix_specialize {e : ℝ} (he : e = 0 ∨ e = 1) (d : ℕ) (m τ : ℝ) :
    fiveYMatrix d ((m+1)/2) (1+m/2) 1 1 (fiveShift d m e τ) = yMatrix d m e τ := by
  have hu (k : ℝ) : fiveUp (d : ℝ) 1 1 k = up d k := by unfold fiveUp up; ring
  simp only [fiveYMatrix,yMatrix,fiveDiagY,diagY,fiveDiagonal_specialize,
    fiveDescent_specialize he,hu,diagX]

theorem sym_charpoly (D : ℕ) (hm : -1 < m) (he : e = 0 ∨ e = 1) (ht : 0 < fiveShift D m e τ) :
    (yMatrix D m e τ).charpoly = (sym D m e τ).charpoly := by
  let b := fun k : ℕ => diagY D m e τ k
  let u := fun k : ℕ => up D k
  let c := fun k : ℕ => downY D m e τ k
  have hu : ∀ k < D, 0 < u k := fun k hk => up_pos (by exact_mod_cast hk)
  have hc : ∀ k < D, 0 < c (k+1) := fun k hk =>
    by
      dsimp only [c]
      rw [← fiveDescent_specialize he]
      exact fiveDownY_pos (by linarith) (by linarith) zero_lt_one zero_lt_one ht (by simp)
        (by exact_mod_cast hk)
  have h : coupling u c = fun k => entry D m e τ (k+1) := by
    funext k; simp [entry,coupling,u,c]
  have eq := similar_charpoly b hu hc
  rw [h] at eq
  exact eq

theorem sym_action (D : ℕ) (m e τ : ℝ) (v : Idx D → ℝ) (i : Idx D) :
    (sym D m e τ *ᵥ v) i = diagY D m e τ i.val*v i +
      entry D m e τ i.val*v (prev i) + entry D m e τ (i.val+1)*v (nextSite i) := by
  have h₁ : (∑ j : Idx D, (if i.val = j.val then diagY D m e τ j.val else 0)*v j) =
      diagY D m e τ i.val*v i := by
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simp
    intro j _ hj
    simp [show i.val ≠ j.val by intro he; exact hj (Fin.ext he.symm)]
  have h₂ : (∑ j : Idx D, (if i.val = j.val+1 then entry D m e τ (j.val+1) else 0)*v j) =
      entry D m e τ i.val*v (prev i) := by
    by_cases hi : i.val = 0
    · simp [hi,entry_zero]
    rw [Finset.sum_eq_single_of_mem (prev i) (Finset.mem_univ _)]
    · simp [prev, Nat.sub_add_cancel (by omega : 1 ≤ i.val)]
    intro j _ hj
    have hn : i.val ≠ j.val+1 := by
      intro h; apply hj; ext; unfold prev; simp [h]
    simp [hn]
  have h₃ : (∑ j : Idx D, (if j.val = i.val+1 then entry D m e τ (j.val-1+1) else 0)*v j) =
      entry D m e τ (i.val+1)*v (nextSite i) := by
    by_cases hi : i.val = D
    · simp [hi,entry_last, show ∀ j : Idx D, j.val ≠ D+1 by intro j; omega]
    rw [Finset.sum_eq_single_of_mem (nextSite i) (Finset.mem_univ _)]
    · simp [nextSite,min_eq_left (by omega : i.val+1 ≤ D)]
    intro j _ hj
    have hn : j.val ≠ i.val+1 := by
      intro h; apply hj; ext; unfold nextSite; simp [h,min_eq_left (by omega : i.val+1 ≤ D)]
    simp [hn]
  simp only [sym,jacobi,tri,mulVec,dotProduct,Matrix.of_apply,add_mul,
    Finset.sum_add_distrib,h₁,h₂,h₃]

theorem scaled_action (D : ℕ) (m e τ : ℝ) (v : Idx D → ℝ) (i : Idx D) :
    (scaledJac D m e τ *ᵥ v) i = diagonalEntry D m e τ i.val*v i +
      off D m e τ i.val*v (prev i) + off D m e τ (i.val+1)*v (nextSite i) := by
  rw [scaledJac,Matrix.smul_mulVec,Pi.smul_apply,smul_eq_mul,sym_action]
  unfold diagonalEntry off
  ring

theorem off_nonneg (D : ℕ) (m e τ : ℝ) (k : ℕ) : 0 ≤ off D m e τ k :=
  div_nonneg (Real.sqrt_nonneg _) (by positivity)

theorem scaled_eigenvector {v : Idx D → ℝ} (hm : -1 < m) (he : e = 0 ∨ e = 1) (ht : 0 < fiveShift D m e τ)
    (hv : ordered D m e τ v) (j : Idx D) :
    ∃ f : Idx D → ℝ, f ≠ 0 ∧ scaledJac D m e τ *ᵥ f = (v j/(D:ℝ)^3) • f := by
  have h : (sym D m e τ).IsHermitian := jacobi_hermitian D _ _
  have hc : (sym D m e τ).charpoly = ∏ i, (X-C (h.eigenvalues i)) := by simpa using h.charpoly_eq
  have hz : eval (v j) (sym D m e τ).charpoly = 0 := by
    rw [← sym_charpoly D hm he ht,hv.2,eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
  simp only [hc,eval_prod,eval_sub,eval_X,eval_C] at hz
  obtain ⟨i,_,hi⟩ := Finset.prod_eq_zero_iff.mp hz
  let f := (h.eigenvectorBasis i).ofLp
  refine ⟨f,fun he' => h.eigenvectorBasis.orthonormal.ne_zero i
    (PiLp.ext (fun k => congrFun he' k)),?_⟩
  have he' : sym D m e τ *ᵥ f = h.eigenvalues i • f := h.mulVec_eigenvectorBasis i
  rw [scaledJac,Matrix.smul_mulVec,he',smul_smul,sub_eq_zero.mp hi,div_eq_mul_inv,mul_comm]

theorem row_bound {v : Idx D → ℝ} (hm : -1 < m) (he : e = 0 ∨ e = 1) (ht : 0 < fiveShift D m e τ)
    (hv : ordered D m e τ v) (j : Idx D) :
    ∃ i : Idx D, |v j/(D:ℝ)^3 - diagonalEntry D m e τ i.val| ≤
      off D m e τ i.val + off D m e τ (i.val+1) := by
  obtain ⟨f,hf,h⟩ := scaled_eigenvector hm he ht hv j
  obtain ⟨i,_,hmax⟩ := Finset.exists_max_image Finset.univ (fun i => |f i|)
    Finset.univ_nonempty
  have hpos : 0 < |f i| := by
    by_contra! hn
    exact hf (by funext k; exact abs_nonpos_iff.mp ((hmax k (Finset.mem_univ _)).trans hn))
  have hr := congrFun h i
  rw [scaled_action,Pi.smul_apply,smul_eq_mul] at hr
  have he' : (v j/(D:ℝ)^3 - diagonalEntry D m e τ i.val)*f i =
      off D m e τ i.val*f (prev i) + off D m e τ (i.val+1)*f (nextSite i) := by
    linarith only [hr]
  refine ⟨i, (mul_le_mul_iff_left₀ hpos).mp ?_⟩
  rw [← abs_mul,he',add_mul]
  apply le_trans (abs_add_le _ _)
  rw [abs_mul,abs_mul,abs_of_nonneg (off_nonneg _ _ _ _ _),abs_of_nonneg (off_nonneg _ _ _ _ _)]
  exact add_le_add (mul_le_mul_of_nonneg_left (hmax _ (Finset.mem_univ _)) (off_nonneg _ _ _ _ _))
    (mul_le_mul_of_nonneg_left (hmax _ (Finset.mem_univ _)) (off_nonneg _ _ _ _ _))

end PolynomialEigenfunctionZeros

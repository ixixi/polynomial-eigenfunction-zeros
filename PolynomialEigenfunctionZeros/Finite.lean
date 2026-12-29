module

public import PolynomialEigenfunctionZeros.Jacobi
public import PolynomialEigenfunctionZeros.Local
public import Mathlib.Data.Fin.Tuple.Sort

/-! From the Jacobi matrix back to monic polynomial eigenfunctions. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros
open Matrix Polynomial

variable {D : ℕ} {m e t μ : ℝ}

theorem op_sum {α : Type*} (d m e t : ℝ) (s : Finset α) (f : α → ℝ[X]) :
    op d m e t (∑ i ∈ s, f i) = ∑ i ∈ s, op d m e t (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [op]
  | @insert i s hi ih => rw [Finset.sum_insert hi, op_add, ih, Finset.sum_insert hi]

theorem op_raising (d m e t : ℝ) (f : ℝ[X]) :
    (op d m e t f).coeff (f.natDegree+1) = f.leadingCoeff * up d f.natDegree := by
  conv_lhs => pattern op _ _ _ _ f; rw [f.as_sum_range_C_mul_X_pow]
  rw [op_sum, finsetSum_coeff]
  rw [Finset.sum_eq_single_of_mem f.natDegree (Finset.mem_range.mpr (Nat.lt_succ_self _))]
  · rw [op_C_mul, op_X_pow]
    simp only [coeff_C_mul, coeff_add, coeff_X_pow, ite_true, Nat.succ_ne_self, ite_false,
      show f.natDegree+1 ≠ f.natDegree-1 by omega, mul_zero, mul_one, add_zero,
      leadingCoeff]
  · intro i hi hne
    have : i < f.natDegree := by have := Finset.mem_range.mp hi; omega
    rw [op_C_mul, op_X_pow]
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, show f.natDegree+1 ≠ i+1 by omega,
      show f.natDegree+1 ≠ i by omega, show f.natDegree+1 ≠ i-1 by omega, ite_false, mul_zero, add_zero]

theorem eigen_degree {f : ℝ[X]} (hf : f ≠ 0) (hop : op D m e t f = C μ * f) :
    f.natDegree = D := by
  have h := op_raising D m e t f
  rw [hop, coeff_C_mul, coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _), mul_zero] at h
  have hz := (mul_eq_zero.mp h.symm).resolve_left (leadingCoeff_ne_zero.mpr hf)
  by_contra hh
  exact (pow_ne_zero 3 (sub_ne_zero.mpr (by exact_mod_cast Ne.symm hh : (D : ℝ) ≠ f.natDegree))) hz

theorem monic_unique {f g : ℝ[X]} (hf : f.Monic) (hg : g.Monic)
    (hop : op D m e t f = C μ * f) (hoq : op D m e t g = C μ * g) : f = g := by
  have hd := eigen_degree hf.ne_zero hop
  have he := eigen_degree hg.ne_zero hoq
  by_contra hne
  have hz := sub_ne_zero.mpr hne
  have hop' : op D m e t (f-g) = C μ*(f-g) := by
    apply add_right_cancel (b := op D m e t g)
    rw [← op_add, sub_add_cancel, hop, hoq, ← mul_add, sub_add_cancel]
  have hd' := eigen_degree hz hop'
  apply leadingCoeff_ne_zero.mpr hz
  have h₁ := hf.leadingCoeff
  have h₂ := hg.leadingCoeff
  unfold leadingCoeff at *
  rw [hd] at h₁
  rw [he] at h₂
  rw [hd', coeff_sub, h₁, h₂, sub_self]

def yMatrix (D : ℕ) (m e t : ℝ) :=
  tri D (fun k => diagY D m e t k) (fun k => up D k) (fun k => downY D m e t k)

def synth (v : Idx D → ℝ) : ℝ[X] := ∑ i, C (v i)*(X-4)^i.val

private theorem pick (D k : ℕ) (c : ℝ) (hk : k ≤ D ∨ c = 0) :
    ∑ i : Idx D, C (if i.val = k then c else 0) * (X-4)^i.val = C c*(X-4)^k := by
  rcases hk with h|h
  · rw [Finset.sum_eq_single_of_mem (⟨k,by omega⟩ : Idx D) (Finset.mem_univ _)]
    · simp
    · intro i _ hi
      have hi' : i.val ≠ k := fun heq => hi (Fin.ext heq)
      simp [hi']
  · simp [h]

private theorem column_y (D : ℕ) (m e t : ℝ) (he : e = 0 ∨ e = 1) (j : Idx D) :
    ∑ i : Idx D, C (yMatrix D m e t i j)*(X-4)^i.val = op D m e t ((X-4)^j.val) := by
  have hu : j.val+1 ≤ D ∨ up D j.val = 0 := by
    by_cases h : j.val=D
    · right; rw [h]; exact (boundary D m e t).1
    · left; omega
  have hd (i : Idx D) : (if j.val=i.val+1 then downY D m e t j.val else 0) =
      (if i.val=j.val-1 then downY D m e t j.val else 0) := by
    by_cases h : j.val=0
    · simp [h,downY]
    · split_ifs <;> first | rfl | omega
  simp only [yMatrix, tri, Matrix.of_apply, hd, map_add, add_mul, Finset.sum_add_distrib]
  rw [pick D j.val _ (.inl (by omega)), pick D _ _ hu, pick D (j.val-1) _ (.inl (by omega)),
    op_y_pow D m e t he, add_comm (C (diagY D m e t _) * _)]

theorem synth_matrix (D : ℕ) (m e t : ℝ) (he : e = 0 ∨ e = 1) (v : Idx D → ℝ) :
    op D m e t (synth v) = synth (yMatrix D m e t *ᵥ v) := by
  unfold synth
  simp only [op_sum, op_C_mul, Matrix.mulVec, dotProduct, map_sum, map_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [← column_y D m e t he, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by ring)

theorem synth_ne_zero {v : Idx D → ℝ} (hv : v 0 ≠ 0) : synth v ≠ 0 := by
  intro hh
  have h := congrArg (eval 4) hh
  rw [synth, eval_finsetSum, eval_zero, Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _)] at h
  · simp [hv] at h
  · intro i _ hi
    have hn : i.val ≠ 0 := fun heq => hi (Fin.ext heq)
    simp [zero_pow hn, eval_ofNat]

theorem finite_spectrum (D : ℕ) (hm : 0 ≤ m) (he : e = 0 ∨ e = 1) (ht : 0 ≤ t) :
    ∃ vals : Idx D → ℝ, StrictMono vals ∧
      (yMatrix D m e t).charpoly = ∏ i, (X - C (vals i)) ∧
      ∀ i, ∃! f : ℝ[X], f.Monic ∧ f.natDegree = D ∧ eval 0 f ≠ 0 ∧ eval 4 f ≠ 0 ∧
        op D m e t f = C (vals i)*f := by
  let b := fun k : ℕ => diagY D m e t k
  let u := fun k : ℕ => up D k
  let c := fun k : ℕ => downY D m e t k
  have hu : ∀ k < D, 0 < u k := fun k hk => up_pos (by exact_mod_cast hk)
  have he' : 0 ≤ e := by rcases he with rfl|rfl <;> norm_num
  have hc : ∀ k < D, 0 < c (k+1) := fun k hk =>
    downY_pos hm he' ht (by simp) (by exact_mod_cast hk)
  let h := jacobi_hermitian D b (coupling u c)
  let vals := h.eigenvalues
  let σ := Tuple.sort vals
  have hinj : Function.Injective vals := jacobi_simple fun k hk => coupling_pos (hu k hk) (hc k hk)
  refine ⟨vals ∘ σ, (Tuple.monotone_sort vals).strictMono_of_injective (hinj.comp σ.injective), ?_, ?_⟩
  · change (tri D b u c).charpoly = _
    rw [similar_charpoly b hu hc]
    exact (by simpa [h,vals] using h.charpoly_eq : (jacobi D b (coupling u c)).charpoly =
      ∏ i, (X-C (vals i))).trans (Equiv.prod_comp σ (fun i => X-C (vals i))).symm
  intro i
  let v := (h.eigenvectorBasis (σ i)).ofLp
  let W := Matrix.diagonal (fun i : Idx D => weight u c i.val)
  have hv : jacobi D b (coupling u c) *ᵥ v = vals (σ i) • v := h.mulVec_eigenvectorBasis _
  have hv0 : v 0 ≠ 0 := by
    intro hz
    have ha : ∀ k < D, (fun k => coupling u c (k-1)) (k+1) ≠ 0 :=
      fun k hk => (coupling_pos (hu k hk) (hc k hk)).ne'
    have hh := first_determines ha hv hz
    exact h.eigenvectorBasis.orthonormal.ne_zero (σ i) (PiLp.ext (fun k => congrFun hh k))
  have hw : (W *ᵥ v) 0 ≠ 0 := by
    simp [W, Matrix.mulVec_diagonal, weight, hv0]
  let p := synth (W *ᵥ v)
  have hp : p ≠ 0 := synth_ne_zero hw
  have ho : op D m e t p = C (vals (σ i))*p := by
    dsimp only [p]
    rw [synth_matrix D m e t he, mulVec_mulVec,
      show yMatrix D m e t*W = W*jacobi D b (coupling u c) from intertwine b hu hc,
      ← mulVec_mulVec, hv, mulVec_smul]
    simp [synth, Finset.mul_sum, mul_assoc]
  let f := C p.leadingCoeff⁻¹*p
  have hf : f.Monic := by rw [show f = p*C p.leadingCoeff⁻¹ from mul_comm _ _]; exact monic_mul_leadingCoeff_inv hp
  have hop : op D m e t f = C ((vals ∘ σ) i)*f := by
    unfold f
    rw [op_C_mul, ho, Function.comp_apply]
    ring
  have hd := eigen_degree hf.ne_zero hop
  refine ⟨f, ⟨hf, hd, eval_zero_ne hf.ne_zero hop hm,
    eval_four_ne hf.ne_zero hop hm he ht (by rw [hd]), hop⟩, ?_⟩
  exact fun g hg => monic_unique hg.1 hf hg.2.2.2.2 hop

end PolynomialEigenfunctionZeros

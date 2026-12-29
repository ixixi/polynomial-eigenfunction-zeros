module

public import PolynomialEigenfunctionZeros.Jacobi
public import PolynomialEigenfunctionZeros.FiveLocal
public import Mathlib.Data.Fin.Tuple.Sort

/-! From the Jacobi matrix back to monic polynomial eigenfunctions. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros
open Matrix Polynomial

variable {D : ℕ} {A B G H T μ : ℝ}

theorem fiveOp_sum {α : Type*} (d A B G H T : ℝ) (s : Finset α) (f : α → ℝ[X]) :
    fiveOp d A B G H T (∑ i ∈ s, f i) = ∑ i ∈ s, fiveOp d A B G H T (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [fiveOp]
  | @insert i s hi ih => rw [Finset.sum_insert hi, fiveOp_add, ih, Finset.sum_insert hi]

theorem fiveOp_raising (d A B G H T : ℝ) (f : ℝ[X]) :
    (fiveOp d A B G H T f).coeff (f.natDegree+1) = f.leadingCoeff * fiveUp d G H f.natDegree := by
  conv_lhs => pattern fiveOp _ _ _ _ _ _ f; rw [f.as_sum_range_C_mul_X_pow]
  rw [fiveOp_sum, finsetSum_coeff]
  rw [Finset.sum_eq_single_of_mem f.natDegree (Finset.mem_range.mpr (Nat.lt_succ_self _))]
  · rw [fiveOp_C_mul, fiveOp_X_pow]
    simp only [coeff_C_mul, coeff_add, coeff_X_pow, ite_true, Nat.succ_ne_self, ite_false,
      show f.natDegree+1 ≠ f.natDegree-1 by omega, mul_zero, mul_one, add_zero,
      leadingCoeff]
  · intro i hi hne
    have : i < f.natDegree := by have := Finset.mem_range.mp hi; omega
    rw [fiveOp_C_mul, fiveOp_X_pow]
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, show f.natDegree+1 ≠ i+1 by omega,
      show f.natDegree+1 ≠ i by omega, show f.natDegree+1 ≠ i-1 by omega, ite_false, mul_zero, add_zero]

theorem fiveEigen_degree (hG : 0 < G) (hH : 0 < H) {f : ℝ[X]} (hD : f.natDegree ≤ D) (hf : f ≠ 0) (hop : fiveOp D A B G H T f = C μ * f) :
    f.natDegree = D := by
  have h := fiveOp_raising D A B G H T f
  rw [hop, coeff_C_mul, coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _), mul_zero] at h
  have hz := (mul_eq_zero.mp h.symm).resolve_left (leadingCoeff_ne_zero.mpr hf)
  by_contra hh
  exact (fiveUp_pos hG hH (by exact_mod_cast (show f.natDegree+1 ≤ D by omega))).ne' hz

theorem fiveMonic_unique (hG : 0 < G) (hH : 0 < H) {f g : ℝ[X]} (hD : f.natDegree ≤ D) (hE : g.natDegree ≤ D) (hf : f.Monic) (hg : g.Monic)
    (hop : fiveOp D A B G H T f = C μ * f) (hoq : fiveOp D A B G H T g = C μ * g) : f = g := by
  have hd := fiveEigen_degree hG hH hD hf.ne_zero hop
  have he := fiveEigen_degree hG hH hE hg.ne_zero hoq
  by_contra hne
  have hz := sub_ne_zero.mpr hne
  have hop' : fiveOp D A B G H T (f-g) = C μ*(f-g) := by
    apply add_right_cancel (b := fiveOp D A B G H T g)
    rw [← fiveOp_add, sub_add_cancel, hop, hoq, ← mul_add, sub_add_cancel]
  have hd' := fiveEigen_degree hG hH (natDegree_sub_le _ _ |>.trans (max_le hD hE)) hz hop'
  apply leadingCoeff_ne_zero.mpr hz
  have h₁ := hf.leadingCoeff
  have h₂ := hg.leadingCoeff
  unfold leadingCoeff at *
  rw [hd] at h₁
  rw [he] at h₂
  rw [hd', coeff_sub, h₁, h₂, sub_self]

def fiveYMatrix (D : ℕ) (A B G H T : ℝ) :=
  tri D (fun k => fiveDiagY D A B G H T k) (fun k => fiveUp (D : ℝ) G H k) (fun k => fiveDownY D A B G H T k)

private theorem pick (D k : ℕ) (c : ℝ) (hk : k ≤ D ∨ c = 0) :
    ∑ i : Idx D, C (if i.val = k then c else 0) * (X-4)^i.val = C c*(X-4)^k := by
  rcases hk with h|h
  · rw [Finset.sum_eq_single_of_mem (⟨k,by omega⟩ : Idx D) (Finset.mem_univ _)]
    · simp
    · intro i _ hi
      have hi' : i.val ≠ k := fun heq => hi (Fin.ext heq)
      simp [hi']
  · simp [h]

private theorem column_y (D : ℕ) (A B G H T : ℝ) (j : Idx D) :
    ∑ i : Idx D, C (fiveYMatrix D A B G H T i j)*(X-4)^i.val = fiveOp D A B G H T ((X-4)^j.val) := by
  have hu : j.val+1 ≤ D ∨ fiveUp (D : ℝ) G H j.val = 0 := by
    by_cases h : j.val=D
    · right; rw [h]; exact (by simp [fiveUp])
    · left; omega
  have hd (i : Idx D) : (if j.val=i.val+1 then fiveDownY D A B G H T j.val else 0) =
      (if i.val=j.val-1 then fiveDownY D A B G H T j.val else 0) := by
    by_cases h : j.val=0
    · simp [h,fiveDownY]
    · split_ifs <;> first | rfl | omega
  simp only [fiveYMatrix, tri, Matrix.of_apply, hd, map_add, add_mul, Finset.sum_add_distrib]
  rw [pick D j.val _ (.inl (by omega)), pick D _ _ hu, pick D (j.val-1) _ (.inl (by omega)),
    fiveOp_y_pow D A B G H T, add_comm (C (fiveDiagY D A B G H T _) * _)]

theorem fiveSynth_matrix (D : ℕ) (A B G H T : ℝ) (v : Idx D → ℝ) :
    fiveOp D A B G H T (synth v) = synth (fiveYMatrix D A B G H T *ᵥ v) := by
  unfold synth
  simp only [fiveOp_sum, fiveOp_C_mul, Matrix.mulVec, dotProduct, map_sum, map_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [← column_y D A B G H T, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by ring)


theorem synth_degree_bound (v : Idx D → ℝ) : (synth v).natDegree ≤ D := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_pow, ← C_ofNat (n := 4), natDegree_X_sub_C, mul_one]
  omega

theorem fiveFinite_spectrum (D : ℕ) (hA : 0 < A) (hB : 0 < B) (hG : 0 < G) (hH : 0 < H) (hT : 0 < T) :
    ∃ vals : Idx D → ℝ, StrictMono vals ∧
      (fiveYMatrix D A B G H T).charpoly = ∏ i, (X - C (vals i)) ∧
      ∀ i, ∃! f : ℝ[X], f.Monic ∧ f.natDegree = D ∧ eval 0 f ≠ 0 ∧ eval 4 f ≠ 0 ∧
        fiveOp D A B G H T f = C (vals i)*f := by
  let b := fun k : ℕ => fiveDiagY D A B G H T k
  let u := fun k : ℕ => fiveUp (D : ℝ) G H k
  let c := fun k : ℕ => fiveDownY D A B G H T k
  have hu : ∀ k < D, 0 < u k := fun k hk => fiveUp_pos hG hH (by exact_mod_cast hk)
  have hc : ∀ k < D, 0 < c (k+1) := fun k hk =>
    fiveDownY_pos hA hB hG hH hT (by simp) (by exact_mod_cast hk)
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
  have ho : fiveOp D A B G H T p = C (vals (σ i))*p := by
    dsimp only [p]
    rw [fiveSynth_matrix D A B G H T, mulVec_mulVec,
      show fiveYMatrix D A B G H T*W = W*jacobi D b (coupling u c) from intertwine b hu hc,
      ← mulVec_mulVec, hv, mulVec_smul]
    simp [synth, Finset.mul_sum, mul_assoc]
  let f := C p.leadingCoeff⁻¹*p
  have hf : f.Monic := by rw [show f = p*C p.leadingCoeff⁻¹ from mul_comm _ _]; exact monic_mul_leadingCoeff_inv hp
  have hop : fiveOp D A B G H T f = C ((vals ∘ σ) i)*f := by
    unfold f
    rw [fiveOp_C_mul, ho, Function.comp_apply]
    ring
  have hd := fiveEigen_degree hG hH ((natDegree_C_mul_le _ p).trans (synth_degree_bound _)) hf.ne_zero hop
  refine ⟨f, ⟨hf, hd, fiveEval_zero_ne hf.ne_zero hop hA hB,
    fiveEval_four_ne hf.ne_zero hop hA hB hG hH hT (by rw [hd]), hop⟩, ?_⟩
  exact fun g hg => fiveMonic_unique hG hH hg.2.1.le hd.le hg.1 hf hg.2.2.2.2 hop


theorem fivePreserves_degree_bound {D : ℕ} {f : ℝ[X]} (hd : f.natDegree ≤ D) (A B G H T : ℝ) :
    (fiveOp D A B G H T f).natDegree ≤ D := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [f.as_sum_range_C_mul_X_pow' (show f.natDegree < D+1 by omega), fiveOp_sum, finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro i hi
  have hi' := Finset.mem_range.mp hi
  rw [fiveOp_C_mul, fiveOp_X_pow]
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, show N ≠ i by omega,
    show N ≠ i-1 by omega, ite_false, mul_zero, add_zero]
  by_cases h : N=i+1
  · rw [show i=D by omega, show fiveUp (D : ℝ) G H D = 0 by simp [fiveUp], zero_mul, mul_zero]
  · rw [ite_eq_right h, mul_zero, mul_zero]

end PolynomialEigenfunctionZeros

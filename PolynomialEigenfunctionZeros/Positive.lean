module

public import PolynomialEigenfunctionZeros.Finite

/-! Positivity from the skew part in the unshifted basis. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros
open Matrix Polynomial

variable {D : ℕ} {m e t μ : ℝ}

def diagX (d m e t k : ℝ) := k*(beta d m e k+t)

theorem beta_pos {d k : ℝ} (hd : k ≤ d) (hk : 0 ≤ k) (hm : 0 ≤ m) (he : 0 ≤ e) :
    0 < beta d m e k := by
  have hd' := hk.trans hd
  have h : 0 ≤ 12*d*(d-k) := mul_nonneg (by positivity) (sub_nonneg.mpr hd)
  have ht : 0 ≤ 4*m*k + e*(12*d + 4*m + 10) + m^2 + m + 8*k^2 := by positivity
  unfold beta
  linarith

def xMatrix (D : ℕ) (m e t : ℝ) :=
  tri D (fun k => diagX D m e t k) (fun k => up D k) (fun k => downX m k)

theorem coeff_op (D : ℕ) (m e t : ℝ) (f : ℝ[X]) (hd : f.natDegree ≤ D) (i : Idx D) :
    (op D m e t f).coeff i.val =
      (xMatrix D m e t *ᵥ fun j => f.coeff j.val) i := by
  have hex : f = ∑ j : Idx D, C (f.coeff j.val)*X^j.val := by
    rw [Fin.sum_univ_eq_sum_range (fun j => C (f.coeff j)*X^j)]
    exact f.as_sum_range_C_mul_X_pow' (by omega)
  conv_lhs => pattern op _ _ _ _ f; rw [hex]
  rw [op_sum, finsetSum_coeff, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [op_C_mul, op_X_pow]
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, xMatrix, tri, Matrix.of_apply, diagX]
  by_cases h : j.val = 0
  · simp [h, downX]
    split_ifs <;> ring
  · have hiff : i.val=j.val-1 ↔ j.val=i.val+1 := by omega
    simp only [hiff]
    split_ifs <;> ring

def mass (D : ℕ) (m : ℝ) : ℕ → ℝ
  | 0 => 1
  | k+1 => mass D m k * (-downX m (k+1)) / up D k

theorem mass_pos (hm : 0 ≤ m) {k : ℕ} (hk : k ≤ D) : 0 < mass D m k := by
  induction k with
  | zero => simp [mass]
  | succ k ih =>
    rw [mass]
    exact div_pos (mul_pos (ih (by omega)) (neg_pos.mpr (downX_neg hm (by simp))))
      (up_pos (by exact_mod_cast hk))

theorem skew_balance (D : ℕ) (m e t : ℝ) (i j : Idx D) :
    mass D m i.val*xMatrix D m e t i j + mass D m j.val*xMatrix D m e t j i =
    if i=j then 2*mass D m i.val*diagX D m e t i.val else 0 := by
  have hstep (k : ℕ) (hk : k < D) :
      mass D m (k+1)*up D k + mass D m k*downX m (k+1) = 0 := by
    rw [mass, div_mul_cancel₀ _ (up_pos (by exact_mod_cast hk : (k : ℝ) < D)).ne']
    ring
  by_cases h : i=j
  · subst j
    simp [xMatrix, tri]
    ring
  rw [ite_eq_right h]
  have hne : i.val ≠ j.val := fun h₁ => h (Fin.ext h₁)
  by_cases h₁ : i.val = j.val+1
  · simpa [xMatrix, tri, h₁, show j.val ≠ j.val+1+1 by omega]
      using hstep j.val (by omega)
  by_cases h₂ : j.val = i.val+1
  · rw [add_comm]
    simpa [xMatrix, tri, h₂, show i.val ≠ i.val+1+1 by omega]
      using hstep i.val (by omega)
  simp [xMatrix, tri, h₁, h₂, hne, Ne.symm hne]

theorem energy {v : Idx D → ℝ} (h : xMatrix D m e t *ᵥ v = μ • v) :
    μ * ∑ i, mass D m i.val * (v i)^2 =
      ∑ i, mass D m i.val * diagX D m e t i.val * (v i)^2 := by
  let F := fun i j : Idx D => mass D m i.val * xMatrix D m e t i j * v i * v j
  have h₁ : ∑ i, ∑ j, F i j = μ * ∑ i, mass D m i.val * (v i)^2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hi := congrFun h i
    rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hi
    calc
      _ = mass D m i.val*v i * ∑ j, xMatrix D m e t i j*v j := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun j _ => by unfold F; ring)
      _ = _ := by rw [hi]; ring
  have h₂ : ∑ i, ∑ j, (F i j + F j i) =
      2*∑ i, mass D m i.val*diagX D m e t i.val*(v i)^2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hs (j : Idx D) : F i j + F j i =
        (if i=j then 2*mass D m i.val*diagX D m e t i.val else 0)*v i*v j := by
      rw [← skew_balance]
      unfold F
      ring
    simp only [hs, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    ring
  simp only [Finset.sum_add_distrib] at h₂
  rw [Finset.sum_comm (f := fun i j => F j i), h₁] at h₂
  linarith only [h₂]

theorem eigenvalue_pos (hD : 0 < D) (hm : 0 ≤ m) (he : 0 ≤ e) (ht : 0 ≤ t)
    {f : ℝ[X]} (hf : f ≠ 0) (hop : op D m e t f = C μ * f) : 0 < μ := by
  let v : Idx D → ℝ := fun i => f.coeff i.val
  have hd := eigen_degree hf hop
  have hx : xMatrix D m e t *ᵥ v = μ • v := by
    ext i
    change (xMatrix D m e t *ᵥ fun j => f.coeff j.val) i = μ*f.coeff i.val
    rw [← coeff_op _ _ _ _ _ hd.le, hop, coeff_C_mul]
  have hv : v (Fin.last D) ≠ 0 := by
    change f.coeff D ≠ 0
    rw [← hd]
    exact leadingCoeff_ne_zero.mpr hf
  have h₀ : 0 ≤ ∑ i, mass D m i.val * (v i)^2 :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (mass_pos hm (by omega)).le (sq_nonneg _))
  have h₁ : 0 < ∑ i, mass D m i.val * diagX D m e t i.val * (v i)^2 := by
    apply Finset.sum_pos'
    · intro i _
      have hi := mass_pos hm (D := D) (k := i.val) (by omega)
      have hb : 0 < beta D m e i.val :=
        beta_pos (by exact_mod_cast (show i.val ≤ D by omega)) (by positivity) hm he
      unfold diagX
      positivity
    · refine ⟨Fin.last D, Finset.mem_univ _, ?_⟩
      have hb : 0 < beta D m e D := beta_pos le_rfl (by positivity) hm he
      exact mul_pos (mul_pos (mass_pos hm le_rfl)
        (mul_pos (by positivity : 0 < (D : ℝ)) (add_pos_of_pos_of_nonneg hb ht)))
          (sq_pos_of_ne_zero hv)
  rw [← energy hx] at h₁
  exact pos_of_mul_pos_left h₁ h₀

theorem diagX_gap {d k : ℝ} (hd : k ≤ d) (hk : 0 ≤ k) (hm : 0 ≤ m)
    (he : 0 ≤ e) (ht : 0 ≤ t) :
    2*(d-k) ≤ diagX d m e t d - diagX d m e t k := by
  have h := sub_nonneg.mpr hd
  have hd' := hk.trans hd
  have hp : 0 ≤ (d-k)*(4*d*(d-k)+4*d^2+8*k^2+2*(d-k)+2*d+
      e*(12*d+4*m+10)+4*m*(d+k)+m^2+m+t) := by positivity
  unfold diagX beta
  linarith only [hp]

theorem eigenvalue_lt (hD : 0 < D) (hm : 0 ≤ m) (he : 0 ≤ e) (ht : 0 ≤ t)
    {f : ℝ[X]} (hf : f ≠ 0) (hop : op D m e t f = C μ * f) :
    μ < diagX D m e t D := by
  let v : Idx D → ℝ := fun i => f.coeff i.val
  have hd := eigen_degree hf hop
  have hx : xMatrix D m e t *ᵥ v = μ • v := by
    ext i
    change (xMatrix D m e t *ᵥ fun j => f.coeff j.val) i = μ*f.coeff i.val
    rw [← coeff_op _ _ _ _ _ hd.le, hop, coeff_C_mul]
  have hv : v 0 ≠ 0 := by
    change f.coeff 0 ≠ 0
    rw [coeff_zero_eq_eval_zero]
    exact eval_zero_ne hf hop hm
  have h₀ : 0 ≤ ∑ i, mass D m i.val * (v i)^2 :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (mass_pos hm (by omega)).le (sq_nonneg _))
  have h₁ : 0 < (diagX D m e t D - μ) * ∑ i, mass D m i.val * (v i)^2 := by
    rw [sub_mul, energy hx, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_pos'
    · intro i _
      have hid : (i.val : ℝ) ≤ D := by exact_mod_cast (show i.val ≤ D by omega)
      have gap := diagX_gap hid (by positivity) hm he ht
      have hgap : 0 ≤ diagX D m e t D - diagX D m e t i.val := by linarith
      have w := mass_pos hm (D := D) (k := i.val) (by omega)
      linarith only [mul_nonneg (mul_nonneg hgap w.le) (sq_nonneg (v i))]
    · refine ⟨0, Finset.mem_univ _, ?_⟩
      have gap := diagX_gap (show (0 : ℝ) ≤ D by positivity) le_rfl hm he ht
      have hgap : 0 < diagX D m e t D - diagX D m e t 0 := by
        linarith [show (0 : ℝ) < D by positivity]
      have hpos := mul_pos hgap (sq_pos_of_ne_zero hv)
      simp only [Fin.val_zero, Nat.cast_zero, mass]
      linarith only [hpos]
  exact sub_pos.mp (pos_of_mul_pos_left h₁ h₀)

theorem ordered_eigenpairs (hD : 0 < D) (hm : 0 ≤ m) (he : e = 0 ∨ e = 1) (ht : 0 ≤ t) :
    ∃ vals : Idx D → ℝ, StrictMono vals ∧
      (yMatrix D m e t).charpoly = ∏ i, (X - C (vals i)) ∧
      ∀ i, 0 < vals i ∧ vals i < diagX D m e t D ∧
      ∃! f : ℝ[X], f.Monic ∧ f.natDegree = D ∧ eval 0 f ≠ 0 ∧ eval 4 f ≠ 0 ∧
        op D m e t f = C (vals i)*f := by
  obtain ⟨vals, hs, hc, hf⟩ := finite_spectrum D hm he ht
  refine ⟨vals, hs, hc, fun i => ?_⟩
  obtain ⟨f,hf'⟩ := (hf i).exists
  have he' : 0 ≤ e := by rcases he with rfl|rfl <;> norm_num
  exact ⟨eigenvalue_pos hD hm he' ht hf'.1.ne_zero hf'.2.2.2.2,
    eigenvalue_lt hD hm he' ht hf'.1.ne_zero hf'.2.2.2.2, hf i⟩

end PolynomialEigenfunctionZeros

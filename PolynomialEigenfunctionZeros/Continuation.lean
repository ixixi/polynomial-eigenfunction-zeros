module

public import PolynomialEigenfunctionZeros.Location

/-! Continuity of monic eigenpolynomials and openness of the zero count. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros
open Polynomial Filter Topology Set

abbrev Time := Ici (0:ℝ)

variable {D j : ℕ} {m e : ℝ} {v : Time → Idx D → ℝ} {f : Time → ℝ[X]}

theorem branch_continuous (hv : ∀ t, ordered D m e t.val (v t)) (i : Idx D) :
    Continuous (fun t => v t i) :=
  continuous_iff_continuousAt.mpr fun t =>
    finite_continuation (hv t) hv (continuous_subtype_val.tendsto t) i

theorem coefficients_continuous (hm : 0 ≤ m) (hv : ∀ t, ordered D m e t.val (v t))
    (i : Idx D) (hf : ∀ t, (f t).Monic)
    (hop : ∀ t, op D m e t.val (f t) = C (v t i)*f t) (k : ℕ) (hk : k ≤ D) :
    Continuous (fun t => (f t).coeff k) := by
  let a := fun (k : ℕ) (t : Time) => (f t).coeff k / (f t).coeff 0
  have h₀ t : (f t).coeff 0 ≠ 0 := by
    rw [coeff_zero_eq_eval_zero]
    exact eval_zero_ne (hf t).ne_zero (hop t) hm
  have hmon t : (f t).coeff D = 1 := by
    rw [← eigen_degree (hf t).ne_zero (hop t), (hf t).coeff_natDegree]
  have hc (l) (hl : l ≤ D) : Continuous (a l) := by
    induction l using Nat.strong_induction_on with
    | h l ih =>
      cases l with
      | zero =>
        simp only [a,fun t => div_self (h₀ t)]
        exact continuous_const
      | succ l =>
        have hu := (downX_neg (k := l+1) hm (by simp)).ne
        have he : a (l+1) = fun t => ((v t i - diagX D m e t.val l)*a l t -
            lowerBack D l*a (l-1) t)/downX m (l+1) := by
          funext t
          have h := row_eq (hf t).ne_zero (hop t) (show l ≤ D by omega)
          unfold a
          rw [eq_div_iff hu,div_mul_eq_mul_div,mul_comm ((f t).coeff (l+1)),h]
          ring
        rw [he]
        have hd : Continuous (fun t : Time => diagX D m e t.val l) := by unfold diagX; fun_prop
        exact (((branch_continuous hv i).sub hd |>.mul (ih l (by omega) (by omega))).sub
          (continuous_const.mul (ih (l-1) (by omega) (by omega)))).div_const _
  have hD t : a D t ≠ 0 := div_ne_zero (by rw [hmon]; exact one_ne_zero) (h₀ t)
  have he : (fun t => (f t).coeff k) = a k / a D := by
    funext t
    simp only [Pi.div_apply,a,hmon]
    have := h₀ t
    field_simp
  rw [he]
  exact (hc k hk).div (hc D le_rfl) hD

theorem pointwise_continuous (hm : 0 ≤ m) (hv : ∀ t, ordered D m e t.val (v t))
    (i : Idx D) (hf : ∀ t, (f t).Monic)
    (hop : ∀ t, op D m e t.val (f t) = C (v t i)*f t) (x : ℝ) :
    Continuous (fun t => eval x (f t)) := by
  simp_rw [fun t => eval_eq_sum_range' (Nat.lt_succ_of_le
    (eigen_degree (hf t).ne_zero (hop t)).le) x]
  exact continuous_finsetSum _ (fun k hk =>
    (coefficients_continuous hm hv i hf hop k
      (Nat.le_of_lt_succ (Finset.mem_range.mp hk))).mul continuous_const)

theorem location_open (hj : j ≤ D) (hf : ∀ t, (f t).Monic)
    (hd : ∀ t, (f t).natDegree = D) (hc : ∀ x, Continuous (fun t => eval x (f t))) :
    IsOpen {t | located D j (f t)} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro t ⟨r,hr,hr',he⟩
  have hu (i : Slots D j) : interval (D := D) i ∈ 𝓝 (r i) := by
    have h : IsOpen (interval (D := D) i) := by
      cases i
      · exact isOpen_Ioo
      · exact isOpen_Ioi
    exact h.mem_nhds (hr' i)
  have ht (x : ℝ) : Tendsto (fun s => eval x (f s)) (𝓝 t) (𝓝 (1*factored r x)) := by
    have h := (hc x).tendsto t
    simpa only [he, eval_prod,eval_sub,eval_X,eval_C,factored,one_mul] using h
  filter_upwards [lift_roots (f := fun s x => eval x (f s)) (fun s => (f s).continuous)
    one_ne_zero hr ht hu] with s hs
  obtain ⟨w,hw,hw'⟩ := hs
  exact ⟨w,hw,fun i => (hw' i).1, full_factorization (hf s) (by
    simp [Slots,hd,Nat.add_sub_of_le hj]) hw (fun i => (hw' i).2)⟩

end PolynomialEigenfunctionZeros

module

public import PolynomialEigenfunctionZeros.MeshFactors
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Polar derivatives preserve nonvanishing on the closed upper half-plane.
We retain the degree, so the argument can be iterated up to a constant. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros
open Polynomial

def upperFree (q : ℂ[X]) : Prop := ∀ z : ℂ, 0 ≤ z.im → q.eval z ≠ 0

def meshPolar (n : ℕ) (t : ℝ) (q : ℂ[X]) : ℂ[X] :=
  C (n+1 : ℂ) * q + (C (t : ℂ) - X) * q.derivative

theorem meshPolar_coeff (n : ℕ) (t : ℝ) (q : ℂ[X]) (k : ℕ) :
    (meshPolar n t q).coeff k =
    (n+1-k : ℂ) * q.coeff k + t * ((k+1 : ℂ) * q.coeff (k+1)) := by
  rw [meshPolar, sub_mul, coeff_add, coeff_sub, coeff_C_mul, coeff_C_mul]
  cases k with
  | zero => rw [coeff_X_mul_zero, coeff_derivative]; push_cast; ring
  | succ k => rw [coeff_X_mul, coeff_derivative, coeff_derivative]; push_cast; ring

theorem mesh_sum_im_pos {s : Multiset ℂ} (hs : 0 < s.card)
    (h : ∀ z ∈ s, 0 < z.im) : 0 < s.sum.im := by
  induction s using Multiset.induction_on with
  | empty => simp at hs
  | cons z s ih =>
    have hz := h z (Multiset.mem_cons_self _ _)
    rw [Multiset.sum_cons, Complex.add_im]
    rcases Nat.eq_zero_or_pos s.card with hs' | hs'
    · simpa [Multiset.card_eq_zero.mp hs'] using hz
    · exact add_pos hz (ih hs' fun w hw => h _ (Multiset.mem_cons_of_mem hw))

theorem mesh_lower_roots {q : ℂ[X]} (h : upperFree q) :
    ∀ r ∈ q.roots, r.im < 0 := by
  intro r hr
  by_contra! hr'
  exact h _ hr' (isRoot_of_mem_roots hr)

theorem meshPolar_degree {q : ℂ[X]} {n : ℕ} (hd : q.natDegree = n+1)
    (h : upperFree q) (t : ℝ) : (meshPolar n t q).natDegree = n := by
  have hs := IsAlgClosed.splits q
  have hv := hs.nextCoeff_eq_neg_sum_roots_mul_leadingCoeff
  have hp : 0 < q.natDegree := by omega
  rw [nextCoeff_of_natDegree_pos hp, hd, Nat.add_sub_cancel] at hv
  have hi : 0 < (-q.roots.sum).im := by
    have he : -q.roots.sum = (q.roots.map fun r => -r).sum := by
      generalize q.roots = s
      induction s using Multiset.induction_on with
      | empty => simp
      | cons z s ih => simp [ih, add_comm]
    rw [he]
    apply mesh_sum_im_pos (by simpa [← hs.natDegree_eq_card_roots] using hp)
    intro z hz
    obtain ⟨r,hr,rfl⟩ := Multiset.mem_map.mp hz
    simpa using mesh_lower_roots h r hr
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [meshPolar_coeff, coeff_eq_zero_of_natDegree_lt (show q.natDegree < k+1 by omega)]
    rcases (show n+1 ≤ k from hk).eq_or_lt with rfl | hlt
    · push_cast; ring
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      ring
  · have hq : q ≠ 0 := by intro he; simp [he] at hp
    have hn : (-q.roots.sum + t * (n+1 : ℂ)) ≠ 0 := by
      intro he
      have he' := congrArg Complex.im he
      rw [Complex.add_im] at he'
      simp [Complex.mul_im] at he'
      simp at hi
      linarith
    rw [meshPolar_coeff, hv, show q.coeff (n+1) = q.leadingCoeff from by rw [← hd, coeff_natDegree]]
    convert mul_ne_zero (leadingCoeff_ne_zero.mpr hq) hn using 1
    ring

theorem meshPolar_term {z r : ℂ} {t : ℝ} (hz : 0 ≤ z.im) (hr : r.im < 0)
    (hne : z ≠ (t : ℂ)) :
    0 < ((z-t) * (1 + (t-z) * (1 / (z-r)))).im := by
  have h₀ := sub_ne_zero.mpr hne
  have h₁ : (t : ℂ) - r ≠ 0 := sub_ne_zero.mpr (by
    intro he; rw [← he, Complex.ofReal_im] at hr; exact lt_irrefl _ hr)
  have h₂ : z-r ≠ 0 := sub_ne_zero.mpr (by intro he; rw [he] at hz; linarith)
  have he : (z-(t:ℂ)) * (1 + (t-z) * (1 / (z-r))) =
      ((z-t)⁻¹ + (t-r)⁻¹)⁻¹ := by
    rw [show (z-(t:ℂ))⁻¹ + (t-r)⁻¹ = (z-r) / ((z-t)*(t-r)) by field_simp; ring,
      inv_div]
    field_simp
    ring
  have hl : ((z-(t:ℂ))⁻¹ + (t-r)⁻¹).im < 0 := by
    rw [Complex.add_im, Complex.inv_im, Complex.inv_im, Complex.sub_im, Complex.sub_im,
      Complex.ofReal_im, sub_zero, zero_sub, neg_neg]
    exact add_neg_of_nonpos_of_neg (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz)
      (Complex.normSq_nonneg _)) (div_neg_of_neg_of_pos hr (Complex.normSq_pos.mpr h₁))
  rw [he, Complex.inv_im]
  exact div_pos (neg_pos.mpr hl) (Complex.normSq_pos.mpr
    (by intro he'; rw [he', Complex.zero_im] at hl; exact lt_irrefl _ hl))

theorem meshPolar_upperFree {q : ℂ[X]} {n : ℕ} (hd : q.natDegree = n+1)
    (h : upperFree q) (t : ℝ) : upperFree (meshPolar n t q) := by
  intro z hz
  have hs := IsAlgClosed.splits q
  have hc : q.roots.card = n+1 := hs.natDegree_eq_card_roots.symm.trans hd
  have he := h z hz
  rw [meshPolar, eval_add, eval_C_mul, eval_mul, eval_sub, eval_C, eval_X,
    hs.eval_derivative_eq_eval_mul_sum he]
  by_cases hzt : z = (t : ℂ)
  · rw [hzt, sub_self, zero_mul, add_zero]
    rw [hzt] at he
    exact mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero n) he
  let f := fun r : ℂ => (z-(t:ℂ)) * (1 + (t-z) * (1 / (z-r)))
  have hpos : 0 < (q.roots.map f).sum.im := by
    apply mesh_sum_im_pos (by simp [hc])
    intro u hu
    obtain ⟨r,hr,rfl⟩ := Multiset.mem_map.mp hu
    exact meshPolar_term hz (mesh_lower_roots h r hr) hzt
  have hsum : (q.roots.map f).sum = (z-(t:ℂ)) * ((n+1 : ℂ) +
      (t-z) * (q.roots.map fun r => 1 / (z-r)).sum) := by
    unfold f
    rw [Multiset.sum_map_mul_left, Multiset.sum_map_add, Multiset.sum_map_mul_left,
      show (fun _ : ℂ => (1:ℂ)) = Function.const ℂ 1 from rfl, Multiset.map_const,
      Multiset.sum_replicate, hc, nsmul_eq_mul]
    simp
  intro hzero
  have hz' : q.eval z * (q.roots.map f).sum = 0 := by
    rw [hsum]
    linear_combination (z-(t:ℂ)) * hzero
  rw [(mul_eq_zero.mp hz').resolve_left he, Complex.zero_im] at hpos
  exact lt_irrefl _ hpos

end PolynomialEigenfunctionZeros

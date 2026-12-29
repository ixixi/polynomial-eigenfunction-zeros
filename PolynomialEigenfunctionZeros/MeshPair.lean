module

public import PolynomialEigenfunctionZeros.MeshPolar

/-! Binomial pairing and reduction by a linear factor. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros
open Polynomial

def meshPair (n : ℕ) (p : ℝ[X]) (q : ℂ[X]) : ℂ :=
  ∑ k ∈ Finset.range (n+1), (p.coeff k : ℂ) * q.coeff k / (n.choose k : ℂ)

theorem meshPair_step (n : ℕ) {r : ℝ} (hr : r ≠ 0) {p : ℝ[X]}
    (hp : p.natDegree ≤ n) (q : ℂ[X]) :
    meshPair (n+1) ((X-C r)*p) q =
    (-r : ℂ)/(n+1 : ℂ) * meshPair n p (meshPolar n (-r⁻¹) q) := by
  unfold meshPair
  simp only [sub_mul, coeff_sub, coeff_C_mul, Complex.ofReal_sub, Complex.ofReal_mul, sub_mul,
    sub_div, Finset.sum_sub_distrib]
  rw [Finset.sum_range_succ', coeff_X_mul_zero, Complex.ofReal_zero, zero_mul, zero_div,
    add_zero, Finset.sum_range_succ _ (n+1), coeff_eq_zero_of_natDegree_lt (show p.natDegree < n+1 by omega),
    Complex.ofReal_zero, mul_zero, zero_mul, zero_div, add_zero, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range_succ_iff] at hk
  have h₁ := Nat.choose_pos hk
  have h₂ := Nat.choose_pos (show k ≤ n+1 by omega)
  have h₃ := Nat.choose_pos (show k+1 ≤ n+1 by omega)
  have h₄ : (n.choose k : ℂ)*(n+1) = ((n+1).choose k : ℂ)*(n+1-k) := by
    have he := Nat.choose_mul_succ_eq n k
    have h : (n.choose k : ℂ)* ↑(n+1 : ℕ) =
        ((n+1).choose k : ℂ) * ↑(n+1-k : ℕ) := by exact_mod_cast he
    rw [Nat.cast_sub (by omega : k ≤ n+1), Nat.cast_add_one] at h
    exact h
  have h₅ : (n+1 : ℂ)*n.choose k = ((n+1).choose (k+1) : ℂ)*(k+1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq n k
  rw [meshPolar_coeff, coeff_X_mul, Complex.ofReal_neg, Complex.ofReal_inv]
  have h₆ : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  have h₇ : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have h₈ : (n.choose k : ℂ) ≠ 0 := by exact_mod_cast h₁.ne'
  have h₉ : ((n+1).choose k : ℂ) ≠ 0 := by exact_mod_cast h₂.ne'
  have h₁₀ : ((n+1).choose (k+1) : ℂ) ≠ 0 := by exact_mod_cast h₃.ne'
  rw [show (n+1-k : ℂ) = (n.choose k : ℂ)*(n+1)/((n+1).choose k : ℂ) by
        rw [h₄, mul_div_cancel_left₀ _ h₉],
      show (k+1 : ℂ) = (n+1 : ℂ)*n.choose k/((n+1).choose (k+1) : ℂ) by
        rw [h₅, mul_div_cancel_left₀ _ h₁₀]]
  field_simp
  ring

theorem meshPair_nonzero {n : ℕ} {p : ℝ[X]} (hp : p ≠ 0)
    (hd : p.natDegree = n) (hs : p.Splits) (hr : ∀ r ∈ p.roots, r ≠ 0)
    {q : ℂ[X]} (hq : q.natDegree = n) (hu : upperFree q) :
    meshPair n p q ≠ 0 := by
  induction n generalizing p q with
  | zero =>
    have hp₀ : p.coeff 0 ≠ 0 := hd ▸ (show p.coeff p.natDegree ≠ 0 from leadingCoeff_ne_zero.mpr hp)
    have hq₀ : q.coeff 0 ≠ 0 := by simpa [coeff_zero_eq_eval_zero] using hu 0 (by simp)
    simpa [meshPair] using mul_ne_zero (by exact_mod_cast hp₀ : (p.coeff 0 : ℂ) ≠ 0) hq₀
  | succ n ih =>
    obtain ⟨r,hr'⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < p.roots.card by
      rw [← hs.natDegree_eq_card_roots, hd]; omega)
    have hr₀ := hr _ hr'
    obtain ⟨g,hg⟩ := dvd_iff_isRoot.mpr (isRoot_of_mem_roots hr')
    subst p
    have hg₀ := right_ne_zero_of_mul hp
    have hgs := (splits_mul (X_sub_C_ne_zero r) hg₀).mp hs |>.2
    have hgd : g.natDegree = n := by
      rw [natDegree_mul (X_sub_C_ne_zero r) hg₀, natDegree_X_sub_C] at hd
      omega
    have hgr : ∀ x ∈ g.roots, x ≠ 0 := by
      intro x hx
      apply hr
      rw [roots_mul hp]
      exact Multiset.mem_add.mpr (.inr hx)
    rw [meshPair_step n hr₀ hgd.le]
    exact mul_ne_zero (div_ne_zero (neg_ne_zero.mpr (by exact_mod_cast hr₀))
      (by exact_mod_cast Nat.succ_ne_zero n)) (ih hg₀ hgd hgs hgr (meshPolar_degree hq hu _)
      (meshPolar_upperFree hq hu _))

end PolynomialEigenfunctionZeros

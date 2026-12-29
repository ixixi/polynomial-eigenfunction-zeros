module

public import PolynomialEigenfunctionZeros.MeshCitation

/-! Strict signs at every index up to the degree, with repeated roots allowed. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros
open Polynomial

theorem mesh_strict_coeff {p : ℝ[X]} (hp : p ≠ 0) (hs : p.Splits)
    (hr : ∀ r ∈ p.roots, r < 0) (k : ℕ) (hk : k ≤ p.natDegree) :
    0 < p.leadingCoeff * p.coeff k := by
  generalize hd : p.natDegree = n at hk
  induction n generalizing p k with
  | zero =>
    have h₀ := leadingCoeff_ne_zero.mpr hp
    rw [show k = p.natDegree by omega, coeff_natDegree]
    exact mul_self_pos.mpr h₀
  | succ n ih =>
    by_cases htop : k = p.natDegree
    · rw [htop, coeff_natDegree]
      exact mul_self_pos.mpr (leadingCoeff_ne_zero.mpr hp)
    have hk' : k ≤ n := by omega
    obtain ⟨r,hm⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < p.roots.card by
      rw [← hs.natDegree_eq_card_roots,hd]; omega)
    have hr₀ := hr _ hm
    obtain ⟨g,hg⟩ := dvd_iff_isRoot.mpr (isRoot_of_mem_roots hm)
    subst p
    have hg₀ := right_ne_zero_of_mul hp
    have hgs := (splits_mul (X_sub_C_ne_zero r) hg₀).mp hs |>.2
    have hgd : g.natDegree = n := by
      rw [natDegree_mul (X_sub_C_ne_zero r) hg₀, natDegree_X_sub_C] at hd
      omega
    have hgr : ∀ x ∈ g.roots, x < 0 := by
      intro x hx
      apply hr
      rw [roots_mul hp]
      exact Multiset.mem_add.mpr (.inr hx)
    rw [leadingCoeff_mul, leadingCoeff_X_sub_C, one_mul, sub_mul, coeff_sub, coeff_C_mul,
      mul_sub, mul_left_comm _ r]
    apply sub_pos.mpr
    apply lt_of_lt_of_le (mul_neg_of_neg_of_pos hr₀ (ih hg₀ hgs hgr k hgd hk'))
    cases k with
    | zero => simp
    | succ k => rw [coeff_X_mul]; exact mesh_signed_coeff hg₀ hgs hgr k

theorem schurSzego_strict_coeff {p : ℝ[X]} (hp : p ≠ 0) (hs : p.Splits)
    (hr : ∀ r ∈ p.roots, 0 < r) {a : ℝ} (ha : 0 < a)
    (k : ℕ) (hk : k ≤ p.natDegree) :
    0 < (p.comp (-X)).leadingCoeff *
      (schurSzego p.natDegree (p.comp (-X)) (normalizedLaguerre a p.natDegree)).coeff k := by
  obtain ⟨hd,hs',hr',_⟩ := negative_reflection hs hr
  rw [schurSzego_multiplier ha, multiplier_reflect, multiplier_coeff, ← mul_div_assoc]
  exact div_pos (mesh_strict_coeff (mt comp_neg_X_eq_zero_iff.mp hp) hs' hr' k
    (by rwa [hd])) (rising_pos ha _)

end PolynomialEigenfunctionZeros

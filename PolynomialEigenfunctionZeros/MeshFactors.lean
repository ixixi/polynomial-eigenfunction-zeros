module

public import PolynomialEigenfunctionZeros.Multiplier
public import Mathlib.Tactic.LinearCombination

/-! The generalized Laguerre factor and the Schur–Szegő product. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros
open Polynomial

/-- The finite sum in DLMF (18.5.12). -/
def generalizedLaguerre (α : ℝ) (n : ℕ) : ℝ[X] :=
  ∑ k ∈ Finset.range (n+1),
    C (rising (α+k+1) (n-k) / ((n-k).factorial * (k.factorial : ℝ))) * (-X)^k

def normalizedLaguerre (a : ℝ) (n : ℕ) : ℝ[X] :=
  C ((n.factorial : ℝ) / rising a n) * (generalizedLaguerre (a-1) n).comp (-X)

/-- The coefficients here are the ordinary coefficients, with one binomial
factor removed in the product. -/
def schurSzego (n : ℕ) (p q : ℝ[X]) : ℝ[X] :=
  ∑ k ∈ Finset.range (n+1), C (p.coeff k * q.coeff k / (n.choose k : ℝ)) * X^k

theorem rising_split_mesh (a : ℝ) (k l : ℕ) :
    rising a (k+l) = rising a k * rising (a+k) l := by
  induction k generalizing a with
  | zero => simp [rising]
  | succ k ih =>
    rw [Nat.succ_add, rising, ih, rising, Nat.cast_succ,
      show a+1+k = a+(k+1 : ℝ) by ring, mul_assoc]

theorem normalizedLaguerre_coeff {a : ℝ} (ha : 0 < a) (n k : ℕ) :
    (normalizedLaguerre a n).coeff k = (n.choose k : ℝ) / rising a k := by
  unfold normalizedLaguerre generalizedLaguerre
  rw [coeff_C_mul, Polynomial.sum_comp, finsetSum_coeff]
  simp only [mul_comp, C_comp, pow_comp, neg_comp, X_comp, neg_neg,
    coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_range_succ_iff]
  split
  · rename_i h
    have he : (n.choose k : ℝ) * k.factorial * (n-k).factorial = n.factorial := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial h
    have h₀ := rising_pos ha n
    have h₁ := rising_pos ha k
    have h₂ := Nat.factorial_pos k
    have h₃ := Nat.factorial_pos (n-k)
    have he' := rising_split_mesh a k (n-k)
    rw [Nat.add_sub_of_le h] at he'
    rw [show a-1+k+1 = a+k by ring, ← he, he']
    have h₄ := rising_pos (by positivity : 0 < a+k) (n-k)
    field_simp
  · rename_i h
    simp [Nat.choose_eq_zero_of_lt (lt_of_not_ge h)]

theorem schurSzego_coeff (n : ℕ) (p q : ℝ[X]) (k : ℕ) :
    (schurSzego n p q).coeff k = p.coeff k * q.coeff k / (n.choose k : ℝ) := by
  rw [schurSzego, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_range_succ_iff]
  split
  · rfl
  · rename_i h
    simp [Nat.choose_eq_zero_of_lt (lt_of_not_ge h)]

theorem schurSzego_multiplier {a : ℝ} (ha : 0 < a) (p : ℝ[X]) :
    schurSzego p.natDegree (p.comp (-X)) (normalizedLaguerre a p.natDegree) =
    (multiplier a p).comp (-X) := by
  ext k
  rw [schurSzego_coeff, normalizedLaguerre_coeff ha,
    show (-X : ℝ[X]) = C (-1) * X by simp,
    comp_C_mul_X_coeff, comp_C_mul_X_coeff, multiplier_coeff]
  by_cases h : k ≤ p.natDegree
  · have h₁ := Nat.choose_pos h
    have h₂ := rising_pos ha k
    field_simp
  · rw [coeff_eq_zero_of_natDegree_lt (lt_of_not_ge h)]
    simp

theorem multiplier_reflect (a : ℝ) (p : ℝ[X]) :
    (multiplier a p).comp (-X) = multiplier a (p.comp (-X)) := by
  ext k
  rw [show (-X : ℝ[X]) = C (-1) * X by simp, comp_C_mul_X_coeff,
    multiplier_coeff, multiplier_coeff, comp_C_mul_X_coeff]
  ring

theorem normalizedLaguerre_eq {a : ℝ} (ha : 0 < a) (n : ℕ) :
    normalizedLaguerre a n = (multiplier a ((1-X)^n)).comp (-X) := by
  rw [multiplier_reflect, pow_comp, sub_comp, one_comp, X_comp, sub_neg_eq_add]
  ext k
  rw [normalizedLaguerre_coeff ha, multiplier_coeff, coeff_one_add_X_pow]

theorem negative_reflection {p : ℝ[X]} (hs : p.Splits) (hr : ∀ x ∈ p.roots, 0 < x) :
    (p.comp (-X)).natDegree = p.natDegree ∧ (p.comp (-X)).Splits ∧
    (∀ x ∈ (p.comp (-X)).roots, x < 0) ∧
    (p.roots.Nodup → (p.comp (-X)).roots.Nodup) := by
  refine ⟨by simp [natDegree_comp], hs.comp_neg_X, ?_, ?_⟩
  · rw [roots_comp_neg_X]
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp hx
    exact neg_neg_of_pos (hr _ hy)
  · rw [roots_comp_neg_X]
    exact Multiset.Nodup.map neg_injective

theorem normalizedLaguerre_negative {a : ℝ} (ha : 0 < a) (n : ℕ) :
    (normalizedLaguerre a n).natDegree = n ∧ (normalizedLaguerre a n).Splits ∧
    (∀ x ∈ (normalizedLaguerre a n).roots, x < 0) ∧
    (normalizedLaguerre a n).roots.Nodup := by
  have hd : ((1-X : ℝ[X])^n).natDegree = n := by
    rw [natDegree_pow, ← C_1, ← neg_sub, natDegree_neg, natDegree_X_sub_C, mul_one]
  have hp : ((1-X : ℝ[X])^n) ≠ 0 := by
    rw [← C_1, ← neg_sub]
    exact pow_ne_zero _ (neg_ne_zero.mpr (X_sub_C_ne_zero 1))
  have hs : ((1-X : ℝ[X])^n).Splits := by
    rw [← C_1, ← neg_sub]
    exact (Splits.X_sub_C _).neg.pow _
  have hr : ∀ x ∈ ((1-X : ℝ[X])^n).roots, 0 < x := by
    intro x hx
    rw [mem_roots hp, IsRoot] at hx
    by_contra! hn
    exact pow_ne_zero n (sub_ne_zero.mpr (by linarith : (1:ℝ) ≠ x)) (by simpa using hx)
  rw [normalizedLaguerre_eq ha]
  obtain ⟨hs',hn',hr',hd'⟩ := multiplier_simple hp hs hr ha
  obtain ⟨hd'',hs'',hr'',hn''⟩ := negative_reflection hs' hr'
  exact ⟨hd''.trans (hd'.trans hd), hs'', hr'', hn'' hn'⟩

end PolynomialEigenfunctionZeros

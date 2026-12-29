module

public import PolynomialEigenfunctionZeros.Multiplier
public import PolynomialEigenfunctionZeros.Operator
public import Mathlib.Tactic.LinearCombination

/-! The two positive-rooted profiles and their coefficient recurrences. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros
open Polynomial

def profile (a b h : ℝ) (n : ℕ) : ℝ[X] := multiplier a (multiplier b ((X-C h)^n))

def AllSimplePositive (p : ℝ[X]) (n : ℕ) :=
  p ≠ 0 ∧ p.natDegree = n ∧ p.Splits ∧ p.roots.Nodup ∧ ∀ x ∈ p.roots, 0 < x

theorem profile_simple {a b h : ℝ} (ha : 0 < a) (hb : 0 < b) (hh : 0 < h) (n : ℕ) :
    AllSimplePositive (profile a b h n) n := by
  let p : ℝ[X] := (X-C h)^n
  have hp : p ≠ 0 := pow_ne_zero _ (X_sub_C_ne_zero _)
  have hs : p.Splits := (Splits.X_sub_C h).pow _
  have hr : ∀ x ∈ p.roots, 0 < x := by
    intro x hx
    rw [mem_roots hp, IsRoot] at hx
    by_contra! hn
    apply (pow_ne_zero n (sub_ne_zero.mpr (hn.trans_lt hh).ne))
    simpa [p] using hx
  obtain ⟨hs',_,hr',hd'⟩ := multiplier_simple hp hs hr hb
  have hp' := multiplier_ne_zero hb hp
  obtain ⟨h₁,h₂,h₃,h₄⟩ := multiplier_simple hp' hs' hr' ha
  refine ⟨multiplier_ne_zero ha hp', h₄.trans (hd'.trans ?_), h₁, h₂, h₃⟩
  rw [show p = (X-C h)^n by rfl, natDegree_pow, natDegree_X_sub_C, mul_one]

theorem profile_coeff (a b h : ℝ) (n k : ℕ) :
    (profile a b h n).coeff k =
      (-h)^(n-k)*(n.choose k : ℝ) / rising b k / rising a k := by
  rw [profile, multiplier_coeff, multiplier_coeff, sub_eq_add_neg, ← map_neg, coeff_X_add_C_pow]

theorem profile_recurrence {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : ℝ)
    {n k : ℕ} (hk : k < n) :
    let p := profile a b h n
    h*(k+1 : ℝ)*(a+k)*(b+k)*p.coeff (k+1) + (n-(k:ℝ))*p.coeff k = 0 := by
  intro p
  have h₁ : rising a (k+1) = (a+k)*rising a k := rising_shift a k
  have h₂ : rising b (k+1) = (b+k)*rising b k := rising_shift b k
  have h₃ := rising_pos ha k
  have h₄ := rising_pos hb k
  have hc : (n.choose (k+1) : ℝ)*(k+1 : ℝ) = (n.choose k : ℝ)*(n-(k : ℝ)) := by
    rw [← Nat.cast_sub hk.le]
    exact_mod_cast Nat.choose_succ_right_eq n k
  have hp : (-h)^(n-k) = (-h)^(n-(k+1))*(-h) := by
    rw [← pow_succ, show n-(k+1)+1 = n-k by omega]
  rw [show p = _ from rfl, profile_coeff, profile_coeff, h₁, h₂, hp]
  field_simp
  linear_combination h*(-h)^(n-(k+1))*hc

def innerProfile (m : ℝ) (j : ℕ) := profile (1+m/2) ((m+1)/2) 16 j
def outerProfile (n : ℕ) := profile 1 1 1 n

theorem both_profiles {m : ℝ} (hm : 0 ≤ m) (j n : ℕ) :
    AllSimplePositive (innerProfile m j) j ∧ AllSimplePositive (outerProfile n) n := by
  exact ⟨profile_simple (by positivity) (by positivity) (by norm_num) _,
    profile_simple (by norm_num) (by norm_num) (by norm_num) _⟩

theorem inner_recurrence {m : ℝ} (hm : 0 ≤ m) {j k : ℕ} (hk : k < j) :
    downX m (k+1) * (innerProfile m j).coeff (k+1) =
      (j-(k : ℝ))*(innerProfile m j).coeff k := by
  have h := profile_recurrence (by positivity : 0 < 1+m/2)
    (by positivity : 0 < (m+1)/2) 16 hk
  unfold innerProfile downX
  dsimp only at h
  linear_combination -h

theorem outer_recurrence {n k : ℕ} (hk : k < n) :
    ((k : ℝ)+1)^3 * (outerProfile n).coeff (k+1) +
    (n-(k : ℝ))*(outerProfile n).coeff k = 0 := by
  have h := profile_recurrence (by norm_num : (0:ℝ) < 1)
    (by norm_num : (0:ℝ) < 1) 1 hk
  unfold outerProfile
  dsimp only at h
  linear_combination h

end PolynomialEigenfunctionZeros

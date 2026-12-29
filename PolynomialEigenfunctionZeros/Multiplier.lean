module

public import PolynomialEigenfunctionZeros.WeightedRolle
public import Mathlib.Algebra.Polynomial.Splits

/-! An inverse rising-factorial multiplier with a finite induction proof. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros
open Polynomial

def rising (a : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => a * rising (a+1) n

theorem rising_pos {a : ℝ} (ha : 0 < a) (n : ℕ) : 0 < rising a n := by
  induction n generalizing a with
  | zero => simp [rising]
  | succ n ih => exact mul_pos ha (ih (by positivity))

theorem rising_shift (a : ℝ) (n : ℕ) :
    a * rising (a+1) n = (a+n)*rising a n := by
  induction n generalizing a with
  | zero => simp [rising]
  | succ n ih =>
    rw [rising, rising, ih (a+1), Nat.cast_succ]
    ring

def multiplier (a : ℝ) (p : ℝ[X]) :=
  ∑ k ∈ Finset.range (p.natDegree+1), C (p.coeff k / rising a k)*X^k

theorem multiplier_coeff (a : ℝ) (p : ℝ[X]) (k : ℕ) :
    (multiplier a p).coeff k = p.coeff k / rising a k := by
  unfold multiplier
  rw [finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
  split
  · rfl
  · rename_i h
    rw [coeff_eq_zero_of_natDegree_lt (by simp at h; omega), zero_div]

theorem multiplier_top {a : ℝ} (ha : 0 < a) {p : ℝ[X]} (hp : p ≠ 0) :
    (multiplier a p).coeff p.natDegree ≠ 0 := by
  rw [multiplier_coeff]
  exact div_ne_zero (leadingCoeff_ne_zero.mpr hp) (rising_pos ha _).ne'

theorem multiplier_ne_zero {a : ℝ} (ha : 0 < a) {p : ℝ[X]} (hp : p ≠ 0) :
    multiplier a p ≠ 0 := by
  intro h
  exact multiplier_top ha hp (by rw [h, coeff_zero])

theorem multiplier_degree {a : ℝ} (ha : 0 < a) {p : ℝ[X]} (hp : p ≠ 0) :
    (multiplier a p).natDegree = p.natDegree := by
  apply natDegree_eq_of_le_of_coeff_ne_zero _ (multiplier_top ha hp)
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [multiplier_coeff, coeff_eq_zero_of_natDegree_lt hk, zero_div]

theorem multiplier_step {a : ℝ} (ha : 0 < a) (b : ℝ) (p : ℝ[X]) :
    let h := multiplier (a+1) p
    C a * multiplier a ((X-C b)*p) = (X-C (a*b))*h - C b*(X*derivative h) := by
  intro h
  ext k
  dsimp only [h]
  rw [coeff_C_mul, multiplier_coeff, sub_mul, sub_mul, coeff_sub, coeff_sub, coeff_sub,
    coeff_C_mul, coeff_C_mul, coeff_C_mul]
  cases k with
  | zero =>
    rw [coeff_X_mul_zero, coeff_X_mul_zero, coeff_X_mul_zero, multiplier_coeff, rising, rising]
    ring
  | succ k =>
    rw [coeff_X_mul, coeff_X_mul, coeff_X_mul, coeff_derivative,
      multiplier_coeff, multiplier_coeff]
    have hr := rising_shift a (k+1)
    have h₀ := (rising_pos ha (k+1)).ne'
    have h₁ := (rising_pos (by positivity : 0 < a+1) k).ne'
    have h₂ := (rising_pos (by positivity : 0 < a+1) (k+1)).ne'
    have hx := rising_shift (a+1) k
    have hh : rising (a+1) (k+1) = (a+1+k)*rising (a+1) k := hx
    rw [hh, show rising a (k+1) = a*rising (a+1) k by rfl]
    have hn : 0 < a+1+k := by positivity
    field_simp
    ring

theorem multiplier_count_step {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {p : ℝ[X]} (hp : p ≠ 0) :
    (positiveRoots (multiplier (a+1) p)).card + 1 ≤
      (positiveRoots (multiplier a ((X-C b)*p))).card := by
  have hn := multiplier_ne_zero ha (mul_ne_zero (X_sub_C_ne_zero b) hp)
  have hw : C a * multiplier a ((X-C b)*p) ≠ 0 :=
    mul_ne_zero (C_ne_zero.mpr ha.ne') hn
  have hd := weighted_count (multiplier_ne_zero (by positivity : 0 < a+1) hp) hw ha hb
    (by intro x; rw [multiplier_step ha]; simp [mul_assoc])
  simpa only [positiveRoots, roots_C_mul _ ha.ne'] using hd

private theorem product_induction (l : Multiset ℝ) {c : ℝ} (hc : c ≠ 0)
    (hl : ∀ x ∈ l, 0 < x) {a : ℝ} (ha : 0 < a) :
    let p := C c * (l.map (fun b => X-C b)).prod
    p ≠ 0 ∧ l.card ≤ (positiveRoots (multiplier a p)).card := by
  induction l using Multiset.induction_on generalizing a with
  | empty => simp [hc]
  | cons b l ih =>
    obtain ⟨hp,hcount⟩ := ih (fun x hx => hl x (Multiset.mem_cons_of_mem hx))
      (by positivity : 0 < a+1)
    dsimp only
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, mul_left_comm]
    exact ⟨mul_ne_zero (X_sub_C_ne_zero _) hp,
      (Nat.add_le_add_right hcount 1).trans
        (multiplier_count_step ha (hl b (Multiset.mem_cons_self b l)) hp)⟩

theorem multiplier_simple {p : ℝ[X]} (hp : p ≠ 0) (hs : p.Splits)
    (hr : ∀ x ∈ p.roots, 0 < x) {a : ℝ} (ha : 0 < a) :
    (multiplier a p).Splits ∧ (multiplier a p).roots.Nodup ∧
    (∀ x ∈ (multiplier a p).roots, 0 < x) ∧ (multiplier a p).natDegree = p.natDegree := by
  have h := (product_induction p.roots (leadingCoeff_ne_zero.mpr hp) hr ha).2
  rw [← hs.eq_prod_roots, splits_iff_card_roots.mp hs] at h
  let q := multiplier a p
  have hd : q.natDegree = p.natDegree := multiplier_degree ha hp
  have h₁ := Finset.card_filter_le q.roots.toFinset (0 < ·)
  have h₂ := Multiset.toFinset_card_le q.roots
  have h₃ := q.card_roots'
  change p.natDegree ≤ (q.roots.toFinset.filter (0 < ·)).card at h
  change q.Splits ∧ q.roots.Nodup ∧ (∀ x ∈ q.roots, 0 < x) ∧ q.natDegree = p.natDegree
  refine ⟨splits_iff_card_roots.mpr (by omega),
    Multiset.toFinset_card_eq_card_iff_nodup.mp (by omega), ?_, hd⟩
  have h₄ : q.roots.toFinset.filter (0 < ·) = q.roots.toFinset :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
  exact fun x hx => Finset.filter_eq_self.mp h₄ x (Multiset.mem_toFinset.mpr hx)

end PolynomialEigenfunctionZeros

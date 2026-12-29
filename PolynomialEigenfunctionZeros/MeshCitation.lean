module

public import PolynomialEigenfunctionZeros.Mesh

/-! The order of inference in the comparison with Katkova, Shapiro and
Vishnyakova. Their general product result and the classical Laguerre
zero theorem are isolated as inputs to this alternative argument.
The unconditional quantitative theorem is `multiplier_mesh`. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros
open Polynomial

/-- A repeated nonzero root gives minimum ratio one. -/
def LogMesh (p : ℝ[X]) (m : ℝ) : Prop :=
  (¬ p.roots.Nodup ∧ m = 1) ∨ SimpleLogMesh p m

/-- The classical zero theorem in the range of Laguerre orthogonality. -/
def LaguerreZeroTheorem : Prop :=
  ∀ (α : ℝ), -1 < α → ∀ n : ℕ, (generalizedLaguerre α n).natDegree = n ∧
    (generalizedLaguerre α n).Splits ∧ (generalizedLaguerre α n).roots.Nodup ∧
    ∀ r ∈ (generalizedLaguerre α n).roots, 0 < r

/-- Theorem 6 for two negative-rooted factors, including the classical
real-rootedness of their product. -/
def KSVNegative : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ p q : ℝ[X], p.natDegree = n → q.natDegree = n →
    p.Splits → q.Splits → (∀ r ∈ p.roots, r < 0) → (∀ r ∈ q.roots, r < 0) →
    ∀ m l, LogMesh p m → LogMesh q l →
    (schurSzego n p q).Splits ∧
    ∃ d, LogMesh (schurSzego n p q) d ∧ max m l ≤ d

/-- Independently recover the classical input from the direct argument
for the single repeated root at 1. -/
theorem mesh_laguerre_zero : LaguerreZeroTheorem := by
  intro α hα n
  have ha : 0 < α+1 := by linarith
  have h₀ := (div_pos (by exact_mod_cast Nat.factorial_pos n : 0 < (n.factorial : ℝ))
    (rising_pos ha n)).ne'
  obtain ⟨hd,hs,hr,hn⟩ := normalizedLaguerre_negative ha n
  unfold normalizedLaguerre at hd hs hr hn
  rw [add_sub_cancel_right, natDegree_C_mul h₀, natDegree_comp, natDegree_neg, natDegree_X, mul_one] at hd
  rw [add_sub_cancel_right, roots_C_mul _ h₀] at hn hr
  rw [add_sub_cancel_right] at hs
  have hss : ((generalizedLaguerre α n).comp (-X)).Splits := by
    apply splits_iff_card_roots.mpr
    have hc := hs.natDegree_eq_card_roots
    rw [natDegree_C_mul h₀, roots_C_mul _ h₀] at hc
    exact hc.symm
  refine ⟨hd,?_,?_,?_⟩
  · simpa only [comp_neg_X_comp_neg_X] using hss.comp_neg_X
  · have h := hn.map neg_injective
    rw [← roots_comp_neg_X, comp_neg_X_comp_neg_X] at h
    exact h
  · rw [roots_comp_neg_X] at hr
    intro r hm
    exact neg_neg_iff_pos.mp (hr (-r) (Multiset.mem_map.mpr ⟨r,hm,rfl⟩))

theorem laguerre_from_classical (hL : LaguerreZeroTheorem) {a : ℝ} (ha : 0 < a)
    (n : ℕ) : (normalizedLaguerre a n).natDegree = n ∧ (normalizedLaguerre a n).Splits ∧
    (∀ r ∈ (normalizedLaguerre a n).roots, r < 0) ∧ (normalizedLaguerre a n).roots.Nodup := by
  obtain ⟨hd,hs,hn,hr⟩ := hL (a-1) (by linarith) n
  obtain ⟨hd',hs',hr',hn'⟩ := negative_reflection hs hr
  have h₀ := (div_pos (by exact_mod_cast Nat.factorial_pos n : 0 < (n.factorial : ℝ))
    (rising_pos ha n)).ne'
  unfold normalizedLaguerre
  rw [natDegree_C_mul h₀, roots_C_mul _ h₀]
  exact ⟨hd'.trans hd,hs'.C_mul _,hr',hn' hn⟩

theorem logMesh_exists {p : ℝ[X]} (hd : 2 ≤ p.natDegree)
    (hs : p.Splits) (hr : ∀ r ∈ p.roots, r < 0) : ∃ m, LogMesh p m := by
  by_cases hn : p.roots.Nodup
  · obtain ⟨m,h⟩ := simpleLogMesh_exists hd hs hn hr
    exact ⟨m,.inr h⟩
  · exact ⟨1,.inl ⟨hn,rfl⟩⟩

/-- The sign of the coefficients for a negative-rooted input does not
require a sign convention in the product theorem. -/
theorem mesh_signed_coeff {p : ℝ[X]} (hp : p ≠ 0)
    (hs : p.Splits) (hr : ∀ r ∈ p.roots, r < 0) (k : ℕ) :
    0 ≤ p.leadingCoeff * p.coeff k := by
  generalize hd : p.natDegree = n
  induction n generalizing p k with
  | zero =>
    rw [eq_C_of_natDegree_eq_zero hd, leadingCoeff_C, coeff_C]
    split
    · exact mul_self_nonneg _
    · simp
  | succ n ih =>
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
    apply sub_nonneg.mpr
    apply le_trans (mul_nonpos_of_nonpos_of_nonneg hr₀.le (ih hg₀ hgs hgr k hgd))
    cases k with
    | zero => simp
    | succ k => rw [coeff_X_mul]; exact ih hg₀ hgs hgr k hgd

theorem mesh_multiplier_negative {p : ℝ[X]} (hp : p ≠ 0)
    (hs : p.Splits) (hr : ∀ r ∈ p.roots, r < 0) {a : ℝ} (ha : 0 < a) :
    ∀ r ∈ (multiplier a p).roots, r < 0 := by
  intro r hm
  by_contra! h
  have he : (multiplier a p).eval r = 0 := isRoot_of_mem_roots hm
  have h₀ : p.coeff 0 ≠ 0 := by
    rw [coeff_zero_eq_eval_zero]
    exact fun hz => lt_irrefl _ (hr 0 ((mem_roots hp).mpr hz))
  have hpos : 0 < p.leadingCoeff * (multiplier a p).eval r := by
    rw [eval_eq_sum_range, Finset.mul_sum]
    apply Finset.sum_pos'
    · intro k _
      rw [multiplier_coeff, ← mul_assoc, ← mul_div_assoc]
      exact mul_nonneg (div_nonneg (mesh_signed_coeff hp hs hr _) (rising_pos ha _).le)
        (pow_nonneg h _)
    · refine ⟨0,by simp,?_⟩
      rw [multiplier_coeff, rising, div_one, pow_zero, mul_one]
      exact lt_of_le_of_ne (mesh_signed_coeff hp hs hr _)
        (mul_ne_zero (leadingCoeff_ne_zero.mpr hp) h₀).symm
  simp [he] at hpos

/-- Apply the two cited results before using the direct Rolle argument.
In particular no simplicity of the output is assumed. -/
theorem multiplier_mesh_from_citations (hL : LaguerreZeroTheorem) (hK : KSVNegative)
    {a : ℝ} (ha : 0 < a) {n : ℕ} (hd : 2 ≤ n) :
    ∃ m, SimpleLogMesh (normalizedLaguerre a n) m ∧ 1 < m ∧
      ∀ p : ℝ[X], p ≠ 0 → p.natDegree = n → p.Splits → (∀ r ∈ p.roots, 0 < r) →
        schurSzego n (p.comp (-X)) (normalizedLaguerre a n) = (multiplier a p).comp (-X) ∧
        (multiplier a p).natDegree = n ∧ (multiplier a p).Splits ∧
        (∀ r ∈ (multiplier a p).roots, 0 < r) ∧
        ∃ l, SimpleLogMesh ((multiplier a p).comp (-X)) l ∧
          SimpleLogMesh (multiplier a p) l ∧ m ≤ l := by
  obtain ⟨hqd,hqs,hqr,hqn⟩ := laguerre_from_classical hL ha n
  obtain ⟨m,hm⟩ := simpleLogMesh_exists (hqd.symm ▸ hd) hqs hqn hqr
  refine ⟨m,hm,hm.2.1,?_⟩
  intro p hp hpd hps hpr
  obtain ⟨hd',hs',hr',_⟩ := negative_reflection hps hpr
  have hpd' := hd'.trans hpd
  obtain ⟨d,hdm⟩ := logMesh_exists (hpd'.symm ▸ hd) hs' hr'
  have he := schurSzego_multiplier ha p
  rw [hpd] at he
  have hk := hK n hd _ _ hpd' hqd hs' hqs hr' hqr d m hdm (.inr hm)
  rw [he] at hk
  obtain ⟨hts,l,hl,hle⟩ := hk
  have htr := mesh_multiplier_negative (mt comp_neg_X_eq_zero_iff.mp hp) hs' hr' ha
  rw [← multiplier_reflect] at htr
  have hml := (le_max_right _ _).trans hle
  have hsl : SimpleLogMesh ((multiplier a p).comp (-X)) l := by
    rcases hl with ⟨_,rfl⟩ | h
    · exact False.elim (hm.2.1.not_ge hml)
    · exact h
  refine ⟨he,(multiplier_degree ha hp).trans hpd,?_,?_,l,hsl,?_,hml⟩
  · simpa only [comp_neg_X_comp_neg_X] using hts.comp_neg_X
  · intro r h
    rw [roots_comp_neg_X] at htr
    exact neg_neg_iff_pos.mp (htr (-r) (Multiset.mem_map.mpr ⟨r,h,rfl⟩))
  · simpa only [comp_neg_X_comp_neg_X] using simpleLogMesh_reflect hsl

end PolynomialEigenfunctionZeros

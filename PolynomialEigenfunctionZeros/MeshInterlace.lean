module

public import PolynomialEigenfunctionZeros.MeshPolar

/-! The quotient of a dilate by a polynomial with sufficiently separated
positive zeros maps the upper half-plane to the lower half-plane. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros
open Polynomial

/-- Merge the first two intervals of a product of interlacing linear
fractions. Both weights are nonnegative when `b < u*b < r`. -/
theorem mesh_fraction_merge (z w : ℂ) (a b r u : ℝ)
    (hb : z ≠ (b:ℂ)) (hr : z ≠ (r:ℂ)) (hbr : b < r) :
    ((z-a)/(z-b)) * (((u*z-r)/(z-r)) * w) =
      (((r-u*b)/(r-b) : ℝ):ℂ) * ((z-a)/(z-b) * w) +
      ((((u-1)*r)/(r-b) : ℝ):ℂ) * ((z-a)/(z-r) * w) := by
  have h₀ := sub_ne_zero.mpr hb
  have h₁ := sub_ne_zero.mpr hr
  have h₂ : (r:ℂ)-b ≠ 0 := by exact_mod_cast (sub_pos.mpr hbr).ne'
  push_cast
  field_simp
  ring

theorem mesh_fraction_im {z : ℂ} (hz : 0 ≤ z.im) {u : ℝ} (hu : 1 < u)
    (s : Finset ℝ) (hr : ∀ r ∈ s, 0 < r) (hne : ∀ r ∈ s, z ≠ (r:ℂ))
    (hsep : ∀ r ∈ s, ∀ r' ∈ s, r < r' → u*r < r') {a b : ℝ} (hab : a ≤ b)
    (hb : 0 ≤ b) (hzb : z ≠ (b:ℂ)) (hbs : ∀ r ∈ s, u*b < r) :
    (((z-a)/(z-b)) * ∏ r ∈ s, (u*z-r)/(z-r)).im ≤ 0 := by
  induction s using Finset.induction_on_min generalizing b with
  | empty =>
    rw [Finset.prod_empty, mul_one, Complex.div_im,
      Complex.sub_re, Complex.sub_re, Complex.sub_im, Complex.sub_im,
      Complex.ofReal_im, Complex.ofReal_im, Complex.ofReal_re, Complex.ofReal_re, ← sub_div]
    apply div_nonpos_of_nonpos_of_nonneg _ (Complex.normSq_nonneg _)
    nlinarith [mul_nonneg hz (sub_nonneg.mpr hab)]
  | insert r s hlt ih =>
    have hm := Finset.mem_insert_self r s
    have hmem : ∀ x ∈ s, x ∈ insert r s := fun x hx => Finset.mem_insert_of_mem hx
    have hn := hne _ hm
    have hur := hbs _ hm
    have hbr : b < r := lt_of_le_of_lt (le_mul_of_one_le_left hb hu.le) hur
    have h₀ := hr r hm
    have hih := fun x hx => hr x (hmem x hx)
    have hih₁ := fun x hx => hne x (hmem x hx)
    have hih₂ := fun x hx y hy => hsep x (hmem x hx) y (hmem y hy)
    have hi := ih hih hih₁ hih₂ hab hb hzb (fun x hx => hbs x (hmem x hx))
    have hj := ih hih hih₁ hih₂ (hab.trans hbr.le) h₀.le hn (fun x hx => hsep _ hm x (hmem x hx) (hlt x hx))
    rw [Finset.prod_insert (by intro hx; exact lt_irrefl _ (hlt r hx)),
      mesh_fraction_merge z _ _ _ _ _ hzb hn hbr]
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, zero_mul, add_zero]
    rw [Complex.mul_im] at hi hj
    have h₁ := sub_pos.mpr hbr
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos
      (div_pos (sub_pos.mpr hur) h₁).le hi) (mul_nonpos_of_nonneg_of_nonpos
      (div_pos (mul_pos (sub_pos.mpr hu) h₀) h₁).le hj)

theorem mesh_eval_roots {q : ℝ[X]} (hs : q.Splits) (hn : q.roots.Nodup) (z : ℂ) :
    (q.map Complex.ofRealHom).eval z =
    (q.leadingCoeff : ℂ) * ∏ r ∈ q.roots.toFinset, (z-r) := by
  have he := hs.map Complex.ofRealHom
  rw [he.eval_eq_prod_roots, leadingCoeff_map,
    hs.roots_map, Multiset.map_map, Finset.prod_eq_multiset_prod]
  simp [Multiset.toFinset_val, hn.dedup]

theorem mesh_dilate_im {q : ℝ[X]} (hs : q.Splits) (hn : q.roots.Nodup)
    (hr : ∀ r ∈ q.roots, 0 < r) {u : ℝ} (hu : 1 < u)
    (hsep : ∀ r ∈ q.roots, ∀ r' ∈ q.roots, r < r' → u*r < r') {z : ℂ}
    (hz : 0 ≤ z.im) (hv : (q.map Complex.ofRealHom).eval z ≠ 0) :
    ((q.map Complex.ofRealHom).eval (u*z) / (q.map Complex.ofRealHom).eval z).im ≤ 0 := by
  by_cases hz₀ : z = 0
  · rw [hz₀] at hv ⊢
    simp
  rw [mesh_eval_roots hs hn] at hv
  have hne : ∀ r ∈ q.roots.toFinset, z ≠ (r:ℂ) := by
    intro r hm he
    exact right_ne_zero_of_mul hv (Finset.prod_eq_zero hm (sub_eq_zero.mpr he))
  have hr' : ∀ r ∈ q.roots.toFinset, 0 < r := by simpa only [Multiset.mem_toFinset] using hr
  have hsep' : ∀ r ∈ q.roots.toFinset, ∀ r' ∈ q.roots.toFinset, r < r' → u*r < r' := by simpa only [Multiset.mem_toFinset] using hsep
  have hi := mesh_fraction_im hz hu _ hr' hne hsep' (le_refl 0) le_rfl
    (by simpa using hz₀) (by simpa using hr')
  rw [mesh_eval_roots hs hn, mesh_eval_roots hs hn, mul_div_mul_left _ _ (left_ne_zero_of_mul hv),
    ← Finset.prod_div_distrib]
  simpa [div_self hz₀] using hi

end PolynomialEigenfunctionZeros

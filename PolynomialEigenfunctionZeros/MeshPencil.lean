module

public import PolynomialEigenfunctionZeros.MeshPair
public import PolynomialEigenfunctionZeros.MeshInterlace

/-! The one-sided logarithmic separation theorem in the case of a simple
factor. No simplicity condition is imposed on the other factor. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros
open Polynomial

def meshPencil (q : ℝ[X]) (x y : ℝ) : ℂ[X] :=
  (q.map Complex.ofRealHom).comp (C (y:ℂ) * X) -
    C Complex.I * (q.map Complex.ofRealHom).comp (C (x:ℂ) * X)

theorem meshPencil_coeff (q : ℝ[X]) (x y : ℝ) (k : ℕ) :
    (meshPencil q x y).coeff k = ((q.coeff k * y^k : ℝ):ℂ) -
    Complex.I * ((q.coeff k * x^k : ℝ):ℂ) := by
  simp [meshPencil, coeff_C_mul, comp_C_mul_X_coeff]

theorem meshPencil_degree {q : ℝ[X]} (hq : q ≠ 0) {x y : ℝ} (hx : 0 < x) :
    (meshPencil q x y).natDegree = q.natDegree := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    simp [meshPencil_coeff, coeff_eq_zero_of_natDegree_lt hk]
  · intro he
    rw [meshPencil_coeff, coeff_natDegree] at he
    have h := congrArg Complex.im he
    simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im, Complex.I_re,
      Complex.ofReal_re, zero_mul, one_mul, zero_add, zero_sub, Complex.zero_im, neg_eq_zero] at h
    exact mul_ne_zero (leadingCoeff_ne_zero.mpr hq) (pow_ne_zero _ hx.ne') h

theorem meshPencil_upperFree {q : ℝ[X]} (hq : q ≠ 0) (hs : q.Splits) (hn : q.roots.Nodup)
    (hr : ∀ r ∈ q.roots, 0 < r) {x y : ℝ} (hx : 0 < x) (hxy : x < y)
    (hsep : ∀ r ∈ q.roots, ∀ r' ∈ q.roots, r < r' → (y/x)*r < r') :
    upperFree (meshPencil q x y) := by
  intro z hz hzero
  rw [meshPencil, eval_sub, eval_comp, eval_C_mul, eval_X, eval_C_mul, eval_comp, eval_C_mul,
    eval_X, sub_eq_zero] at hzero
  have hu := (one_lt_div hx).mpr hxy
  have he : ((y/x : ℝ):ℂ) * (x*z) = y*z := by
    have h₀ : (x:ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    push_cast
    field_simp
  have hv : (q.map Complex.ofRealHom).eval (x*z) ≠ 0 := by
    intro he₀
    rw [he₀, mul_zero] at hzero
    have hmq : q.map Complex.ofRealHom ≠ 0 := map_ne_zero hq
    have hr₁ := (mem_roots hmq).mpr he₀
    have hr₂ := (mem_roots hmq).mpr hzero
    rw [hs.roots_map] at hr₁ hr₂
    obtain ⟨r,hm,he₁⟩ := Multiset.mem_map.mp hr₁
    obtain ⟨s,hn',he₂⟩ := Multiset.mem_map.mp hr₂
    have hsr : (y/x)*r = s := by
      apply Complex.ofReal_injective
      rw [Complex.ofReal_mul]
      change ((y/x:ℝ):ℂ) * Complex.ofRealHom r = Complex.ofRealHom s
      rw [he₁, he₂, he]
    have hlt : r < s := by rw [← hsr]; exact lt_mul_of_one_lt_left (hr _ hm) hu
    exact (hsep _ hm _ hn' hlt).ne hsr
  have hi := mesh_dilate_im hs hn hr hu hsep
    (by rw [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, zero_mul, add_zero]
        exact mul_nonneg hx.le hz : 0 ≤ ((x:ℂ)*z).im) hv
  rw [he, hzero, mul_div_cancel_right₀ _ hv, Complex.I_im] at hi
  exact not_le.mpr zero_lt_one hi

theorem meshPair_pencil (p q : ℝ[X]) (x y : ℝ) (n : ℕ) :
    meshPair n p (meshPencil q x y) =
    (((schurSzego n p (q.comp (-X))).eval (-y) : ℝ) : ℂ) -
      Complex.I * (((schurSzego n p (q.comp (-X))).eval (-x) : ℝ) : ℂ) := by
  simp only [meshPair, meshPencil_coeff, schurSzego, eval_finsetSum, eval_mul, eval_C, eval_pow,
    eval_X, Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [show (-X : ℝ[X]) = C (-1) * X by simp, comp_C_mul_X_coeff]
  have he (w : ℝ) : (p.coeff k * (q.coeff k * (-1)^k) / (n.choose k : ℝ)) * (-w)^k =
      p.coeff k * (q.coeff k * w^k) / (n.choose k : ℝ) := by
    rw [div_mul_eq_mul_div, mul_assoc, mul_assoc, ← mul_pow, neg_one_mul, neg_neg]
  rw [he x, he y]
  push_cast
  ring

theorem schurSzego_separation {p q : ℝ[X]} (hp : p ≠ 0)
    (hd : p.natDegree = q.natDegree) (hs : p.Splits) (hr : ∀ r ∈ p.roots, r ≠ 0)
    (hq : q ≠ 0) (hqs : q.Splits) (hqn : q.roots.Nodup) (hqr : ∀ r ∈ q.roots, 0 < r)
    {x y : ℝ} (hx : 0 < x) (hxy : x < y)
    (hsep : ∀ r ∈ q.roots, ∀ r' ∈ q.roots, r < r' → (y/x)*r < r')
    (hex : (schurSzego p.natDegree p (q.comp (-X))).eval (-x) = 0) :
    (schurSzego p.natDegree p (q.comp (-X))).eval (-y) ≠ 0 := by
  intro hey
  have hu := meshPencil_upperFree hq hqs hqn hqr hx hxy hsep
  have hne := meshPair_nonzero hp rfl hs hr ((meshPencil_degree hq hx).trans hd.symm) hu
  apply hne
  rw [meshPair_pencil, hex, hey]
  simp

end PolynomialEigenfunctionZeros

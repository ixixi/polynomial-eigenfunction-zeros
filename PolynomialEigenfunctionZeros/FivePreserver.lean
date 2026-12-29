module

public import PolynomialEigenfunctionZeros.FiveSharp

/-! Failure of hyperbolicity preservation, including an example in degree two. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros
open Polynomial

private theorem top_three (k : ℕ) (s : Multiset ℝ) (hs : s.card = k+2) :
    let p := (s.map (X - C ·)).prod
    (p.coeff (k+1))^2 - 2 * p.coeff (k+2) * p.coeff k =
      (p.coeff (k+2))^2 * (s.map (· ^ 2)).sum := by
  induction k generalizing s with
  | zero =>
    obtain ⟨a,b,rfl⟩ := Multiset.card_eq_two.mp hs
    let q := ((a ::ₘ b ::ₘ (0 : Multiset ℝ)).map (X - C ·)).prod
    change q.coeff 1 ^ 2 - 2 * q.coeff (1+1) * q.coeff 0 =
      q.coeff (1+1) ^ 2 * (((a ::ₘ b ::ₘ (0 : Multiset ℝ)).map (· ^ 2)).sum)
    unfold q
    simp only [Multiset.map_cons,Multiset.map_zero,Multiset.prod_cons,Multiset.prod_zero,mul_one,
      sub_mul,coeff_sub,coeff_X_mul,coeff_C_mul,coeff_C,coeff_X,coeff_X_mul_zero,
      Multiset.sum_cons,Multiset.sum_zero]
    norm_num
    ring
  | succ k ih =>
    obtain ⟨a,u,rfl,hu⟩ := Multiset.card_eq_succ_iff.mp hs
    let q := (u.map (X - C ·)).prod
    have hq : q.natDegree = k+2 := (natDegree_multiset_prod_X_sub_C_eq_card u).trans hu
    have he : q.coeff (k+2+1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    have hh : (q.coeff (k+1))^2 - 2*q.coeff (k+2)*q.coeff k =
        q.coeff (k+2)^2 * (u.map (· ^ 2)).sum := ih u hu
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
    change (((X-C a)*q).coeff (k+1+1))^2 -
      2*(((X-C a)*q).coeff (k+2+1))*(((X-C a)*q).coeff (k+1)) =
      (((X-C a)*q).coeff (k+2+1))^2 * (a^2 + (u.map (· ^ 2)).sum)
    simp only [sub_mul,coeff_sub,coeff_X_mul,coeff_C_mul,he,mul_zero,sub_zero]
    linear_combination hh

/-- The sum includes repeated real roots and is independent of the leading sign. -/
theorem splits_top_three_eq {p : ℝ[X]} {k : ℕ} (hp : p.Splits) (hd : p.natDegree = k+2) :
    (p.coeff (k+1))^2 - 2*p.coeff (k+2)*p.coeff k =
      (p.coeff (k+2))^2 * (p.roots.map (· ^ 2)).sum := by
  have h := top_three k p.roots ((splits_iff_card_roots.mp hp).trans hd)
  let s := p.roots
  change _ = (p.coeff (k+2))^2 * (s.map (· ^ 2)).sum
  rw [hp.eq_prod_roots]
  simp only [coeff_C_mul]
  unfold s
  linear_combination p.leadingCoeff^2 * h

theorem splits_top_three {p : ℝ[X]} {k : ℕ} (hp : p.Splits) (hd : p.natDegree = k+2) :
    0 ≤ (p.coeff (k+1))^2 - 2*p.coeff (k+2)*p.coeff k := by
  rw [splits_top_three_eq hp hd]
  refine mul_nonneg (sq_nonneg _) (Multiset.sum_nonneg ?_)
  intro a ha
  obtain ⟨b,_,rfl⟩ := Multiset.mem_map.mp ha
  exact sq_nonneg _

/-- Even the invariant subspace need not preserve real-rootedness. -/
theorem fails_on_quadratics :
    let f : ℝ[X] := (X-C 12)^2
    f.natDegree = 2 ∧ f.Splits ∧ op 2 0 0 0 f = C 60 * X^2 + C 192 ∧
    ∀ x : ℝ, 0 < eval x (op 2 0 0 0 f) := by
  intro f
  have h : op 2 0 0 0 f = C 60 * X^2 + C 192 := by
    simp only [f, op, third, first, second, sq, derivative_mul, derivative_X_sub_C,
      derivative_add, derivative_one, derivative_zero]
    simp only [map_zero, map_ofNat]
    ring
  refine ⟨by simp [f,natDegree_pow], (Splits.X_sub_C _).pow _, h, fun x => ?_⟩
  rw [h,eval_add,eval_mul,eval_pow,eval_X,eval_C,eval_C]
  positivity

set_option maxHeartbeats 1800000 in
theorem fails_preservation (k : ℕ) (m e t : ℝ) (hm : -1 < m) :
    let D : ℝ := (k:ℝ)+1
    let r := |diagX D m e t (k+2)|+1
    let f : ℝ[X] := X^k*(X-C r)*(X-C (-r))
    f.Splits ∧ ¬ (op D m e t f).Splits := by
  intro D r f
  refine ⟨((Splits.X_pow k).mul (Splits.X_sub_C r)).mul (Splits.X_sub_C _),?_⟩
  have hf : f = X^(k+2)+C (-(r^2))*X^k := by
    simp only [f,map_neg,map_pow,pow_add]
    ring
  let p := op D m e t f
  have hc (n : ℕ) : p.coeff n =
      (if n=k+3 then -1 else 0) +
      (if n=k+2 then diagX D m e t (k+2) else 0) +
      (if n=k+1 then downX m (k+2) else 0) -
      r^2*((if n=k+1 then 1 else 0) +
        (if n=k then diagX D m e t k else 0) +
        (if n=k-1 then downX m k else 0)) := by
    unfold p
    rw [hf,op_add,op_C_mul,op_X_pow,op_X_pow]
    have hu : up D (k:ℝ) = 1 := by unfold up D; ring
    have hv : up D ((k:ℝ)+2) = -1 := by unfold up D; ring
    simp only [coeff_add,coeff_C_mul,coeff_X_pow,Nat.cast_add,Nat.cast_ofNat,
      show k+2-1=k+1 by omega,hu,hv,diagX,mul_ite,mul_one,mul_zero]
    ring
  have ha : p.coeff (k+3) = -1 := by rw [hc]; split_ifs <;> first | omega | ring
  have hb : p.coeff (k+2) = diagX D m e t (k+2) := by rw [hc]; split_ifs <;> first | omega | ring
  have hd : p.coeff (k+1) = downX m (k+2)-r^2 := by rw [hc]; split_ifs <;> first | omega | ring
  have hdeg : p.natDegree = (k+1)+2 := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · apply natDegree_le_iff_coeff_eq_zero.mpr
      intro n hn
      rw [hc]
      split_ifs <;> first | omega | ring
    · rw [ha]
      norm_num
  intro h
  have hh := splits_top_three (p := p) h hdeg
  rw [ha,hb,hd] at hh
  have hn : downX m ((k:ℝ)+2) < 0 := by
    have h₀ : 0 ≤ (k:ℝ) := by positivity
    unfold downX
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (by norm_num) (by linarith)) (by linarith)) (by linarith)
  let b := diagX D m e t (k+2)
  have hlt : b^2 < r^2 := by
    change b^2 < (|b|+1)^2
    nlinarith [sq_abs b,abs_nonneg b]
  nlinarith only [hh,hn,hlt,sq_nonneg r]

end PolynomialEigenfunctionZeros

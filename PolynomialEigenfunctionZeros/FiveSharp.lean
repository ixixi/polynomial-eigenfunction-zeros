module

public import PolynomialEigenfunctionZeros.FiveContinuation

/-! Two sum rules and the sharp deformation range. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros
open Polynomial

variable {D j : ℕ} {A B G H T μ : ℝ} {p : ℝ[X]}

private theorem real_log_derivative {ι : Type} (r : ι → ℝ) {x : ℝ}
    (hx : ∀ i, x ≠ r i) (s : Finset ι) :
    let q := ∏ i ∈ s, (X-C (r i))
    eval x q ≠ 0 ∧ eval x (derivative q) = eval x q * ∑ i ∈ s, (x-r i)⁻¹ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    obtain ⟨hn,he⟩ := ih
    have hne := sub_ne_zero.mpr (hx i)
    rw [Finset.prod_insert hi]
    simp only [Finset.sum_insert hi,derivative_mul,derivative_X_sub_C,one_mul,eval_add,
      eval_mul,eval_sub,eval_X,eval_C,he]
    refine ⟨mul_ne_zero hne hn,?_⟩
    field_simp

theorem fiveAt_four {ι : Type} [Fintype ι] {r : ι → ℝ}
    (hop : fiveOp D A B G H T p = C μ*p) (hr : p = ∏ i, (X-C (r i)))
    (h₄ : ∀ i, 4 ≠ r i) :
    μ - 4*fiveUp (D:ℝ) G H 0 = 4*T*∑ i, (4-r i)⁻¹ := by
  obtain ⟨hn,he⟩ := real_log_derivative r h₄ Finset.univ
  rw [← hr] at hn he
  have h := congrArg (eval 4) hop
  simp only [fiveOp,third,fiveSecond,fiveFirst,eval_add,eval_mul,eval_C,eval_X,eval_pow,
    eval_neg,eval_sub,eval_ofNat,sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_mul,
    zero_add,he] at h
  apply mul_right_cancel₀ hn
  linarith only [h]

theorem fiveAt_zero {ι : Type} [Fintype ι] {r : ι → ℝ}
    (hop : fiveOp D A B G H T p = C μ*p) (hr : p = ∏ i, (X-C (r i)))
    (h₀ : ∀ i, 0 < r i) :
    μ = 16*A*B*∑ i, (r i)⁻¹ := by
  obtain ⟨hn,he⟩ := real_log_derivative r (fun i => (h₀ i).ne) Finset.univ
  rw [← hr] at hn he
  simp only [zero_sub,inv_neg,Finset.sum_neg_distrib] at he
  have h := congrArg (eval 0) hop
  simp only [fiveOp,third,fiveSecond,fiveFirst,eval_add,eval_mul,eval_C,eval_X,eval_pow,
    eval_neg,eval_sub,eval_ofNat,zero_pow (by decide : 2 ≠ 0),neg_zero,mul_zero,zero_mul,
    zero_add,add_zero,he] at h
  apply mul_right_cancel₀ hn
  linarith only [h]

theorem fiveAt_infinity {r : Slots D j → ℝ} (hD : 0 < D) (hj : j ≤ D)
    (hp : p.Monic) (hd : p.natDegree = D) (hop : fiveOp D A B G H T p = C μ*p)
    (hr : p = ∏ i, (X-C (r i))) :
    fiveDiagX D A B G H T D - μ = G*H*∑ i, r i := by
  have hcard : (Finset.univ : Finset (Slots D j)).card = D := by
    simp [Slots,Nat.add_sub_of_le hj]
  have hsum := prod_X_sub_C_coeff_card_pred Finset.univ r (by omega)
  rw [hcard, ← hr] at hsum
  have h := fiveRow_eq hd.le hop (le_refl D)
  have hback : fiveLowerBack D G H D = G*H := by
    rw [fiveLowerBack,ite_eq_right hD.ne']
    unfold fiveUp
    ring
  rw [coeff_eq_zero_of_natDegree_lt (by omega),mul_zero,
      show p.coeff D = 1 by rw [← hd,hp.coeff_natDegree], hback, hsum] at h
  linarith only [h]

theorem fiveBounds (hD : 0 < D) (hj : j ≤ D) (hA : 0 < A) (hB : 0 < B)
    (hG : 0 < G) (hH : 0 < H) (hp : p.Monic) (hd : p.natDegree = D)
    (hop : fiveOp D A B G H T p = C μ*p) (hl : located D j p) :
    0 < μ ∧ μ < fiveDiagX D A B G H T D := by
  obtain ⟨r,_,hr,he⟩ := hl
  have hrp i := interval_positive (hr i)
  have hne : (Finset.univ : Finset (Slots D j)).Nonempty := by
    rw [← Finset.card_pos]
    simpa [Slots,Nat.add_sub_of_le hj] using hD
  constructor
  · rw [fiveAt_zero hop he hrp]
    exact mul_pos (by positivity) (Finset.sum_pos (fun i _ => inv_pos.mpr (hrp i)) hne)
  · rw [← sub_pos, fiveAt_infinity hD hj hp hd hop he]
    exact mul_pos (by positivity) (Finset.sum_pos (fun i _ => hrp i) hne)

theorem fiveFull_spectrum (hD : 0 < D) (hA : 0 < A) (hB : 0 < B)
    (hG : 0 < G) (hH : 0 < H) (hT : 0 < T) :
    ∃ v : Idx D → ℝ, StrictMono v ∧
      (fiveYMatrix D A B G H T).charpoly = ∏ i, (X - C (v i)) ∧
      ∀ i, 0 < v i ∧ v i < fiveDiagX D A B G H T D ∧
      ∃! p : ℝ[X], p.Monic ∧ p.natDegree = D ∧ fiveOp D A B G H T p = C (v i)*p ∧
        located D i.val p ∧ locatedY D i.val p := by
  obtain ⟨v,hv,hc,h⟩ := fiveOrdered_locations (D := D) hA hB hG hH hT
  refine ⟨v,hv,hc,fun i => ?_⟩
  obtain ⟨p,hp,hd,hop,hl,_⟩ := (h i).exists
  have hb := fiveBounds hD (Nat.le_of_lt_succ i.isLt) hA hB hG hH hp hd hop hl
  exact ⟨hb.1,hb.2,h i⟩

/-- Only an ordered family of eigenfunctions is required in the converse. -/
def fivePattern (D : ℕ) (L : ℝ[X] → ℝ[X]) : Prop :=
  ∃ v : Idx D → ℝ, StrictMono v ∧ ∀ i, ∃ p : ℝ[X], p.Monic ∧ p.natDegree = D ∧
    L p = C (v i)*p ∧ located D i.val p

theorem fiveNecessary (hD : 0 < D) (h : fivePattern D (fiveOp D A B G H T)) : 0 < T := by
  obtain ⟨v,hv,h⟩ := h
  obtain ⟨p,_,_,hop,r,_,hr,he⟩ := h 0
  obtain ⟨q,_,_,hoq,s,_,hs,hf⟩ := h (Fin.last D)
  have h₀ : ∀ i, 4 < r i := by
    rintro (i|i)
    · exact Fin.elim0 i
    · exact hr (.inr i)
  have h₁ : ∀ i, s i < 4 := by
    rintro (i|i)
    · exact (show s (.inl i) ∈ Set.Ioo (0:ℝ) 4 from hs (.inl i)).2
    · have := i.isLt
      simp at this
  by_contra! hT
  have he₀ := fiveAt_four hop he (fun i => (h₀ i).ne)
  have he₁ := fiveAt_four hoq hf (fun i => (h₁ i).ne')
  have hz : 4*T ≤ 0 := by linarith
  have ha := mul_nonneg_of_nonpos_of_nonpos hz (Finset.sum_nonpos
    (s := Finset.univ) (fun i _ => inv_nonpos.mpr (sub_nonpos.mpr (h₀ i).le)))
  have hb := mul_nonpos_of_nonpos_of_nonneg hz (Finset.sum_nonneg
    (s := Finset.univ) (fun i _ => inv_nonneg.mpr (sub_nonneg.mpr (h₁ i).le)))
  exact (hv (show (0 : Idx D) < Fin.last D from hD)).not_ge (by linarith only [ha,hb,he₀,he₁])

theorem fiveSharp (hD : 0 < D) (hA : 0 < A) (hB : 0 < B) (hG : 0 < G) (hH : 0 < H) :
    fivePattern D (fiveOp D A B G H T) ↔ 0 < T := by
  refine ⟨fiveNecessary hD,fun hT => ?_⟩
  obtain ⟨v,hv,_,h⟩ := fiveOrdered_locations (D := D) hA hB hG hH hT
  refine ⟨v,hv,fun i => ?_⟩
  obtain ⟨p,hp,hd,hop,hl,_⟩ := (h i).exists
  exact ⟨p,hp,hd,hop,hl⟩

def fiveAlphaShift (D m α : ℝ) := 4*α*(3*D+m+α+1/2)

def fiveShift (D m e t : ℝ) := t + e*(12*D+4*m+10) + 2*(3*D+m+1)

theorem fiveShift_alpha (D m α : ℝ) :
    fiveShift D m (α-1/2) (4*(α-1/2)*(α-3/2)) = fiveAlphaShift D m α := by
  unfold fiveAlphaShift fiveShift
  ring

theorem fiveAlphaShift_pos {m α : ℝ} (hD : 0 < D) (hm : -1 < m) (hα : 0 < α) :
    0 < fiveAlphaShift D m α := by
  have h : (1:ℝ) ≤ D := by exact_mod_cast hD
  exact mul_pos (by positivity) (by linarith)

set_option maxHeartbeats 1000000 in
theorem fiveSpecialize (D m e t : ℝ) :
    fiveOp D ((m+1)/2) (1+m/2) 1 1 (fiveShift D m e t) = op D m e t := by
  funext p
  apply Polynomial.funext
  intro x
  simp only [fiveOp,fiveFirst,fiveSecond,fiveUp,fiveShift,op,second,first,
    eval_add,eval_mul,eval_C,eval_X,eval_pow,eval_sub,eval_ofNat,eval_one,eval_zero,eval_neg]
  ring

theorem fiveDiagonal_specialize (D m e t k : ℝ) :
    fiveDiagX D ((m+1)/2) (1+m/2) 1 1 (fiveShift D m e t) k = diagX D m e t k := by
  unfold fiveDiagX fiveUp fiveShift diagX beta
  ring

theorem deformation_sharp {m e t : ℝ} (hD : 0 < D) (hm : -1 < m) :
    fivePattern D (op D m e t) ↔ -2*(3*D+m+1)-e*(12*D+4*m+10) < t := by
  rw [← fiveSpecialize, fiveSharp hD (by linarith) (by linarith) zero_lt_one zero_lt_one]
  unfold fiveShift
  constructor <;> intro h <;> linarith

theorem extended_spectrum {m e t : ℝ} (hD : 0 < D) (hm : -1 < m)
    (ht : -2*(3*D+m+1)-e*(12*D+4*m+10) < t) :
    ∃ v : Idx D → ℝ, StrictMono v ∧
      (fiveYMatrix D ((m+1)/2) (1+m/2) 1 1 (fiveShift D m e t)).charpoly =
        ∏ i, (X - C (v i)) ∧
      ∀ i, 0 < v i ∧ v i < diagX D m e t D ∧
      ∃! p : ℝ[X], p.Monic ∧ p.natDegree = D ∧ op D m e t p = C (v i)*p ∧
        located D i.val p ∧ locatedY D i.val p := by
  have h := fiveFull_spectrum hD (show 0 < (m+1)/2 by linarith)
    (show 0 < 1+m/2 by linarith) zero_lt_one zero_lt_one
    (show 0 < fiveShift D m e t by unfold fiveShift; linarith)
  rw [fiveSpecialize,fiveDiagonal_specialize] at h
  exact h

theorem finite_diagonal_correction {d : ℝ} (hd : 0 < d) (m e t : ℝ) :
    let r := m/d
    diagX d m e t d / d^3 =
      r^2+4*r+8+(4+r+e*(12+4*r))/d+(2+10*e+t)/d^2 := by
  unfold diagX beta
  dsimp
  field_simp
  ring

end PolynomialEigenfunctionZeros

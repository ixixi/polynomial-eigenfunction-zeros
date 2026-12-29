module

public import PolynomialEigenfunctionZeros.QuarticEquation
public import PolynomialEigenfunctionZeros.FiveSharp

/-! Logarithmic derivatives of the finite product in the critical chart. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros.Quartic
open Polynomial Filter Topology Set

variable {ι : Type} {h a κ E w : ℝ} {p : ℝ[X]} {r : ι → ℝ}

def invSum (r : ι → ℝ) (x : ℝ) (s : Finset ι) (k : ℕ) :=
  ∑ i ∈ s, ((x-r i)⁻¹)^k

set_option maxHeartbeats 1100000 in
theorem product_jets {x : ℝ} (hx : ∀ i, x ≠ r i) (s : Finset ι) :
    let q := ∏ i ∈ s, (X-C (r i))
    let H := invSum r x s
    eval x q ≠ 0 ∧
    eval x (derivative q) = eval x q*H 1 ∧
    eval x (derivative (derivative q)) = eval x q*((H 1)^2-H 2) ∧
    eval x (derivative (derivative (derivative q))) =
      eval x q*((H 1)^3-3*H 1*H 2+2*H 3) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [invSum]
  | @insert i s hi ih =>
    obtain ⟨hn,ha,hb,hc⟩ := ih
    have hne := sub_ne_zero.mpr (hx i)
    have hs (k : ℕ) : invSum r x (insert i s) k =
        ((x-r i)⁻¹)^k + invSum r x s k := Finset.sum_insert hi
    rw [Finset.prod_insert hi]
    simp only [derivative_mul,derivative_X_sub_C,map_add,one_mul,eval_add,eval_mul,
      eval_sub,eval_X,eval_C,hs,ha,hb,hc]
    refine ⟨mul_ne_zero hne hn,?_,?_,?_⟩ <;> field_simp <;> ring

variable [Fintype ι]

def slope (r : ι → ℝ) (h w x : ℝ) :=
  -w/h + (-12*h^2*w)*invSum r (position h w x) Finset.univ 1

def moment (r : ι → ℝ) (h w x : ℝ) (k : ℕ) :=
  (-12*h^2*w)^k*invSum r (position h w x) Finset.univ k

theorem moment_sum (r : ι → ℝ) (h w x : ℝ) (k : ℕ) :
    moment r h w x k = ∑ i, ((-12*h^2*w)/(position h w x-r i))^k := by
  simp only [moment,invSum,Finset.mul_sum,div_eq_mul_inv,mul_pow]

theorem slope_sum (r : ι → ℝ) (h w x : ℝ) :
    slope r h w x = -w/h + ∑ i, (-12*h^2*w)/(position h w x-r i) := by
  simp [slope,invSum,Finset.mul_sum,div_eq_mul_inv]

theorem root_equation (hh : h ≠ 0) (he : eigen h a κ E p) (hr : p = ∏ i, (X-C (r i)))
    {x : ℝ} (hx : ∀ i, position h w x ≠ r i) :
    let l := slope r h w x
    let S := moment r h w x
    residual h a κ w (w*E) x 1 l (l^2-S 2) (l^3-3*l*S 2+2*S 3) = 0 := by
  obtain ⟨hn,h₁,h₂,h₃⟩ := product_jets hx Finset.univ
  rw [← hr] at hn h₁ h₂ h₃
  have ht := congrArg (eval (position h w x)) he
  simp only [op,third,second,first,eval_add,eval_mul,eval_sub,eval_neg,eval_pow,eval_C,eval_X,
    eval_one,eval_ofNat,h₁,h₂,h₃] at ht
  let H := invSum r (position h w x) Finset.univ
  have ht' := conjugation h a κ w E x 1 (H 1) (H 1^2-H 2) (H 1^3-3*H 1*H 2+2*H 3) hh
  dsimp only at ht'
  refine Eq.trans ?_ (ht'.trans ?_)
  · dsimp only [slope,moment]
    congr 1 <;> dsimp [H] <;> ring
  · apply mul_eq_zero_of_right
    apply mul_left_cancel₀ hn
    unfold H third second first
    linear_combination ht

theorem origin_first (hh : h ≠ 0) (he : eigen h a κ E p) (hr : p = ∏ i, (X-C (r i)))
    (hr₄ : ∀ i, 4 ≠ r i) (w : ℝ) :
    driftZero h a κ*slope r h w 0 + w*constantTerm h a κ - w*E = 0 := by
  have ht := root_equation (w := w) hh he hr
    (show ∀ i, position h w 0 ≠ r i by simpa [position] using hr₄)
  simp [residual,dispersion,diffusion,drift,offset] at ht
  linarith

theorem critical_family {D : ℕ} {m a : ℝ} (hD : 0 < D) (hm : -1 < m) (ha : 0 < a) :
    ∃ v : Idx D → ℝ, StrictMono v ∧
      (fiveYMatrix D ((m+1)/2) (1+m/2) 1 1 (fiveAlphaShift D m a)).charpoly =
        ∏ i, (X-C (v i)) ∧
      ∀ i, ∃ p : ℝ[X], p.Monic ∧ p.natDegree = D ∧
        op D m (parameter a) (shift a) p = C (v i)*p ∧ located D i.val p := by
  have ht : fiveShift D m (parameter a) (shift a) = fiveAlphaShift D m a := by
    unfold fiveShift shift parameter fiveAlphaShift
    ring
  have hp := fiveAlphaShift_pos hD hm ha
  rw [← ht] at hp ⊢
  obtain ⟨v,hv,hc,h⟩ := fiveOrdered_locations (D := D) (by linarith : 0 < (m+1)/2)
    (by linarith : 0 < 1+m/2) zero_lt_one zero_lt_one hp
  rw [fiveSpecialize] at h
  refine ⟨v,hv,hc,fun i => ?_⟩
  obtain ⟨p,hp,hd,he,hl,_⟩ := (h i).exists
  exact ⟨p,hp,hd,he,hl⟩

def speed (h κ : ℝ) := -12 - 4*κ*h^2/3 + 2*h^3/3

def firstDx (D m e t : ℝ) :=
  8*(-3*D^2 + 3*D - 1) + (12*D^2 - 6*D + m^2 + 5*m + 8 + e*(12*D+4*m+10) + t)

set_option maxHeartbeats 1500000 in
theorem endpoint_rows {D m e t μ : ℝ} (he : op D m e t p = C μ*p)
    (hr : p = ∏ i, (X-C (r i))) (hr₄ : ∀ i, 4 ≠ r i) :
    let H := invSum r 4 Finset.univ
    first D m e t 4*H 1+4*D^3-μ = 0 ∧
    (4*(12*D+4*m-2) + first D m e t 4)*(H 1^2-H 2) +
      (firstDx D m e t+4*D^3-μ)*H 1 + D^3 = 0 := by
  obtain ⟨hn,h₁,h₂,_⟩ := product_jets hr₄ Finset.univ
  rw [← hr] at hn h₁ h₂
  have ht := congrArg (eval 4) he
  have hu := congrArg (fun q => eval 4 (derivative q)) he
  simp only [op,third,second,first,derivative_mul,derivative_pow,derivative_X,derivative_C,
    derivative_ofNat,map_sub,map_add,map_neg,eval_add,eval_mul,eval_sub,eval_neg,eval_pow,
    eval_C,eval_X,eval_zero,eval_one,eval_ofNat,h₁,h₂,sub_self,mul_zero,zero_mul,
    zero_add,add_zero,one_mul,mul_one] at ht hu
  dsimp only [first,firstDx]
  constructor <;> apply mul_left_cancel₀ hn
  · linear_combination ht
  · norm_num at hu
    linear_combination hu

set_option maxHeartbeats 2800000 in
theorem origin_second (hh : h ≠ 0) (he : eigen h a κ E p) (hr : p = ∏ i, (X-C (r i)))
    (hr₄ : ∀ i, 4 ≠ r i) (w : ℝ) :
    let l := slope r h w 0
    (speed h κ + driftZero h a κ)*(l^2-moment r h w 0 2) +
      (w*driftOne h a κ + w*constantTerm h a κ-w*E)*l + w^2*linearTerm h a κ = 0 := by
  obtain ⟨ht,hu⟩ := endpoint_rows he hr hr₄
  have eq := congrArg₂ (fun y z => w*h^5*((-w/h)*y+(-12*h^2*w)*z)) ht hu
  dsimp only [slope,moment,position,mul_zero,sub_zero,speed,driftZero,driftOne,
    linearTerm,constantTerm]
  simp only [first,firstDx,mass,center,shift,parameter,mul_zero,add_zero] at eq
  refine Eq.trans ?_ eq
  field_simp
  ring_nf

end PolynomialEigenfunctionZeros.Quartic

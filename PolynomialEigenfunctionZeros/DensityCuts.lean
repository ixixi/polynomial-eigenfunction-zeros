module

public import PolynomialEigenfunctionZeros.DensityCurve

/-! All positions of the discriminant cuts, including degenerate energies. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros
open Set

def leftCut (r L : ℝ) := Ioo (0:ℝ) 4 ∩ {x | edgeQuadratic r L x < 0}
def rightCut (r L : ℝ) := Ioi (4:ℝ) ∩ {x | 0 < edgeQuadratic r L x}
def flatRoot (r : ℝ) := 4*r^3/(27*(r+2))

variable {r L x : ℝ}

theorem cut_mul_pos {a b : ℝ} (ha : 0 < a) : a*b < 0 ↔ b < 0 := by
  simp [mul_neg_iff,ha,ha.not_gt]

theorem cut_mul_neg {a b : ℝ} (ha : a < 0) : a*b < 0 ↔ 0 < b := by
  simp [mul_neg_iff,ha,ha.not_gt]

theorem cut_negative (hx : 0 < x) :
    zeroDiscriminant r L x < 0 ↔ x ∈ leftCut r L ∪ rightCut r L := by
  unfold zeroDiscriminant leftCut rightCut
  simp only [mem_union,mem_inter_iff,mem_Ioo,mem_Ioi,mem_ofPred]
  rcases lt_trichotomy x 4 with h|h|h
  · rw [cut_mul_pos (mul_pos_of_neg_of_neg (neg_lt_zero.mpr hx) (sub_neg.mpr h))]
    simp [hx,h,h.not_gt]
  · simp [h]
  rw [cut_mul_neg (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hx) (sub_pos.mpr h))]
  simp [hx,h,h.not_gt]

theorem lower_ge_cubic (r : ℝ) (hr : 0 ≤ r) : cubic r ≤ lower r := by
  unfold lower
  split
  · exact le_rfl
  unfold cubic
  linarith only [show 0 ≤ (r-6)^2*(r+3) by positivity]

theorem lower_nonnegative (r : ℝ) : 0 ≤ lower r := by
  unfold lower
  split
  · unfold cubic
    have : 0 ≤ 9-r := by linarith
    positivity
  norm_num

theorem lower_below_four (hr : 0 ≤ r) : lower r < 4 ↔ r < 6 := by
  have he : 4 - cubic r = (r-6)^2*(r+3)/27 := by unfold cubic; ring
  unfold lower
  split
  · constructor
    · intro hh
      by_contra! hn
      have hr' : r = 6 := by linarith
      norm_num [hr',cubic] at hh
    · intro hh
      have := sub_ne_zero.mpr hh.ne
      linarith only [he,show 0 < (r-6)^2*(r+3)/27 by positivity]
  · simp [show ¬r < 6 by linarith]

theorem lower_flat (hr : 6 ≤ r) : lower r = 4 := by
  rcases hr.eq_or_lt with h|h
  · norm_num [← h, lower, cubic]
  simp [lower,h.not_ge]

theorem flatRoot_below (hr : 0 ≤ r) : flatRoot r < 4 ↔ r < 6 := by
  rw [flatRoot,div_lt_iff₀ (by positivity)]
  have he : 4*(27*(r+2))-4*r^3 = 4*(6-r)*(r+3)^2 := by ring
  rw [← sub_pos,he, mul_pos_iff_of_pos_right (by positivity : 0 < (r+3)^2),
    mul_pos_iff_of_pos_left (by norm_num : (0:ℝ)<4),sub_pos]

theorem flatRoot_above (hr : 0 ≤ r) : 4 < flatRoot r ↔ 6 < r := by
  rw [flatRoot,lt_div_iff₀ (by positivity)]
  have he : 4*r^3-4*(27*(r+2)) = 4*(r-6)*(r+3)^2 := by ring
  rw [← sub_pos,he, mul_pos_iff_of_pos_right (by positivity : 0 < (r+3)^2),
    mul_pos_iff_of_pos_left (by norm_num : (0:ℝ)<4),sub_pos]

theorem cuts_flat (hr : 0 ≤ r) :
    leftCut r 4 = Ioo (flatRoot r) 4 ∧
      rightCut r 4 = Ioi (max 4 (flatRoot r)) := by
  have he (x : ℝ) : edgeQuadratic r 4 x =
      (r+2)^3*(x-4)*(27*(r+2))*(x-flatRoot r) := by
    rw [edge_flat,flatRoot]
    field_simp
  have hc : 0 ≤ flatRoot r := by unfold flatRoot; positivity
  constructor
  · ext x
    simp only [leftCut,mem_inter_iff,mem_Ioo,mem_ofPred,he]
    by_cases hx : x < 4
    · have h : (r+2)^3*(x-4)*(27*(r+2)) < 0 :=
        mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hx))
          (by positivity)
      rw [cut_mul_neg h,sub_pos]
      exact ⟨fun a => ⟨a.2,hx⟩,fun a => ⟨⟨hc.trans_lt a.1,hx⟩,a.1⟩⟩
    simp [hx]
  · ext x
    simp only [rightCut,mem_inter_iff,mem_Ioi,mem_ofPred,he,max_lt_iff]
    by_cases hx : 4 < x
    · have : 0 < x-4 := sub_pos.mpr hx
      rw [mul_pos_iff_of_pos_left (by positivity),sub_pos]
    simp [hx]

theorem cuts_cubic (hr : 0 ≤ r) (h : r ≤ 6) :
    leftCut r (cubic r) = ∅ ∧ rightCut r (cubic r) = Ioi 4 := by
  constructor
  · apply eq_empty_of_forall_notMem
    rintro x ⟨_,hx⟩
    exact (show 0 ≤ edgeQuadratic r (cubic r) x by rw [edge_cubic]; positivity).not_gt hx
  · refine Subset.antisymm inter_subset_left ?_
    intro x hx
    have hh : 0 < (r+6)^3*x-20*r^3-72*r^2 := by
      have hs := mul_nonneg (sub_nonneg.mpr h) (sq_nonneg (r+3))
      have ht := mul_pos (show 0 < (r+6)^3 by positivity)
        (sub_pos.mpr (show 4 < x from hx))
      linarith only [hs,ht]
    exact ⟨hx,show 0 < edgeQuadratic r (cubic r) x by rw [edge_cubic]; positivity⟩

theorem cuts_upper (hr : 0 ≤ r) :
    ∃ a : ℝ, 0 ≤ a ∧ a < 4 ∧ edgeQuadratic r (upper r) a = 0 ∧
      leftCut r (upper r) = Ioo a 4 ∧ rightCut r (upper r) = ∅ := by
  have hU : 4 < upper r := by unfold upper; nlinarith
  have hB : edgeQuadraticB r (upper r) < 0 := by
    have : 0 < upper r := by linarith
    unfold edgeQuadraticB
    exact mul_neg_of_neg_of_pos (by norm_num) (by positivity)
  have hC : 0 ≤ edgeQuadraticC r (upper r) := by unfold edgeQuadraticC upper; positivity
  let a := edgeQuadraticC r (upper r) / (-edgeQuadraticB r (upper r))
  have ha : 0 ≤ a := div_nonneg hC (neg_nonneg.mpr hB.le)
  have he (x : ℝ) : edgeQuadratic r (upper r) x = edgeQuadraticB r (upper r)*(x-a) := by
    unfold edgeQuadratic edgeQuadraticA a
    have := hB.ne
    field_simp
    ring
  have ha' : a < 4 := by
    have hh : edgeQuadratic r (upper r) 4 < 0 := by
      rw [edge_at_four]
      exact mul_neg_of_neg_of_pos
        (mul_neg_of_neg_of_pos (by norm_num) (sub_pos.mpr hU)) (by positivity)
    rwa [he,cut_mul_neg hB,sub_pos] at hh
  refine ⟨a,ha,ha',by simp [he],?_,?_⟩
  · ext x
    simp only [leftCut,mem_inter_iff,mem_Ioo,mem_ofPred,he,cut_mul_neg hB,sub_pos]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨ha.trans_lt h.1,h.2⟩,h.1⟩⟩
  · apply eq_empty_of_forall_notMem
    rintro x ⟨hx,hx'⟩
    exact (show edgeQuadratic r (upper r) x < 0 by
      rw [he,cut_mul_neg hB,sub_pos]; exact ha'.trans hx).not_gt hx'

theorem edge_roots (hr : 0 ≤ r) (hl : lower r < L) (hu : L < upper r) :
    ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧
      (∀ x, edgeQuadratic r L x = edgeQuadraticA r L*(x-a)*(x-b)) ∧
      a+b = -edgeQuadraticB r L/edgeQuadraticA r L := by
  let A := edgeQuadraticA r L
  let B := edgeQuadraticB r L
  let C := edgeQuadraticC r L
  have hp := (lower_nonnegative r).trans_lt hl
  have hA : 0 < A := by have := sub_pos.mpr hu; unfold A edgeQuadraticA; positivity
  have hB : B < 0 := by
    unfold B edgeQuadraticB
    exact mul_neg_of_neg_of_pos (by norm_num) (by positivity)
  have hC : 0 ≤ C := by unfold C edgeQuadraticC; positivity
  have hD : 0 < B^2-4*A*C := by
    have hc := (lower_ge_cubic r hr).trans_lt hl
    have hs : 0 < 27*L+r^3-9*r^2 := by unfold cubic at hc; linarith
    rw [edge_discr]
    positivity
  let U := Real.sqrt (B^2-4*A*C)
  have hU : 0 < U := Real.sqrt_pos.mpr hD
  have hU' : U^2 = B^2-4*A*C := Real.sq_sqrt hD.le
  have hV : U ≤ -B := by nlinarith [mul_nonneg hA.le hC]
  refine ⟨(-B-U)/(2*A),(-B+U)/(2*A),div_nonneg (sub_nonneg.mpr hV) (by positivity),
    div_lt_div_of_pos_right (by linarith) (by positivity),?_,?_⟩
  · intro x
    change A*x^2+B*x+C = A*(x-(-B-U)/(2*A))*(x-(-B+U)/(2*A))
    field_simp
    linear_combination hU'
  · change _ = -B/A
    field_simp
    ring

theorem cuts_interior (hr : 0 ≤ r) (hl : lower r < L) (hu : L < upper r)
    (hne : L ≠ 4) :
    ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ a < 4 ∧ (b < 4 ↔ L < 4) ∧ b ≠ 4 ∧
      edgeQuadratic r L a = 0 ∧ edgeQuadratic r L b = 0 ∧
      leftCut r L = Ioo a (min b 4) ∧ rightCut r L = Ioi (max b 4) := by
  obtain ⟨a,b,ha,hab,he,hs⟩ := edge_roots hr hl hu
  have hA : 0 < edgeQuadraticA r L := by
    have := sub_pos.mpr hu; unfold edgeQuadraticA; positivity
  have hf := he 4
  rw [edge_at_four] at hf
  have hp : 0 < (r+3)^3 := by positivity
  have h : (a < 4 ∧ b < 4 ∧ L < 4) ∨ (a < 4 ∧ 4 < b ∧ 4 < L) := by
    rcases hne.lt_or_gt with h|h
    · have h₁ : 0 < 8*edgeQuadraticA r L + edgeQuadraticB r L := by
        have hr' := (lower_below_four hr).mp (hl.trans h)
        have hh : 0 < 4*(r+2)^3*(6-r)*(r+3)^2 := by have := sub_pos.mpr hr'; positivity
        have ht : 0 < (4-L)*(432*(r^2+4*r)+108*(4-L)+2592+72*r^3+360*r^2+864*r) :=
          by have := sub_pos.mpr h; positivity
        unfold edgeQuadraticA edgeQuadraticB upper
        linarith only [hh,ht]
      have h₂ : a+b < 8 := by rw [hs,div_lt_iff₀ hA]; linarith
      have h₃ : a < 4 := by linarith
      have h₄ : 0 < -256*(L-4)*(r+3)^3 :=
        mul_pos (mul_pos_of_neg_of_neg (by norm_num) (sub_neg.mpr h)) hp
      rw [hf,mul_pos_iff_of_pos_left (mul_pos hA (sub_pos.mpr h₃)),sub_pos] at h₄
      exact Or.inl ⟨h₃,h₄,h⟩
    · have h₁ : -256*(L-4)*(r+3)^3 < 0 :=
        mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) (sub_pos.mpr h)) hp
      rw [hf,mul_assoc,cut_mul_pos hA,mul_neg_iff] at h₁
      exact Or.inr ⟨by rcases h₁ with hh|hh <;> linarith,
        by rcases h₁ with hh|hh <;> linarith,h⟩
  have ha' : a < 4 := h.elim And.left And.left
  refine ⟨a,b,ha,hab,ha',by rcases h with h|h <;> constructor <;> intro <;> linarith,
    by rcases h with h|h <;> linarith,by simp [he],by simp [he],?_,?_⟩
  · ext x
    simp only [leftCut,mem_inter_iff,mem_Ioo,mem_ofPred,he,mul_assoc,
      cut_mul_pos hA,mul_neg_iff,lt_min_iff,sub_pos,sub_neg]
    grind
  · ext x
    simp only [rightCut,mem_inter_iff,mem_Ioi,mem_ofPred,he,mul_assoc,
      mul_pos_iff_of_pos_left hA,mul_pos_iff,max_lt_iff,sub_pos,sub_neg]
    grind

end PolynomialEigenfunctionZeros

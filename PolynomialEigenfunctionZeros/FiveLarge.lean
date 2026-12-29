module

public import PolynomialEigenfunctionZeros.FiveRows

/-! The ordered branches at finite time and at infinity. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros
open Polynomial Filter Topology Matrix

variable {D : ℕ} {A B G H T : ℝ}

theorem fiveY_affine (D : ℕ) (A B G H T t : ℝ) :
    fiveYMatrix D A B G H (T+t) = fiveYMatrix D A B G H T + t • slope D := by
  ext i j
  simp only [fiveYMatrix, slope, tri, Matrix.of_apply, fiveDiagY, fiveDiagX,
    fiveDownY, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> ring

def fiveOrdered (D : ℕ) (A B G H T t : ℝ) (v : Idx D → ℝ) :=
  StrictMono v ∧ (fiveYMatrix D A B G H (T+t)).charpoly = ∏ i, (X - C (v i))

variable {α : Type} {l : Filter α} {s : α → ℝ} {v : α → Idx D → ℝ}

theorem fiveFinite_continuation {t : ℝ} {w : Idx D → ℝ} (hw : fiveOrdered D A B G H T t w)
    (hv : ∀ n, fiveOrdered D A B G H T (s n) (v n)) (hs : Tendsto s l (𝓝 t)) (i : Idx D) :
    Tendsto (fun n => v n i) l (𝓝 (w i)) := by
  refine ordered_limit (fun n => (hv n).1) hw.1 (fun x => ?_) i
  have hc : Continuous (fun r : ℝ => (scalar (Idx D) x - (fiveYMatrix D A B G H T + r • slope D)).det) :=
    (continuous_const.sub (continuous_const.add (continuous_id'.smul continuous_const))).matrix_det
  have h := (hc.tendsto t).comp hs
  simp only [Function.comp_def,← fiveY_affine,determinant_factored hw.2,
    fun n => determinant_factored (hv n).2] at h
  exact h

theorem fiveInfinite_continuation (hv : ∀ n, fiveOrdered D A B G H T (s n) (v n))
    (hs : Tendsto s l atTop) (hs' : ∀ n, 0 < s n) (i : Idx D) :
    Tendsto (fun n => v n i / s n) l (𝓝 (i.val:ℝ)) := by
  refine ordered_limit (v := fun j : Idx D => (j.val:ℝ))
    (w := fun n j => v n j/s n) (fun n a b h => div_lt_div_of_pos_right
      ((hv n).1 h) (hs' n)) (fun _ _ h => Nat.cast_lt.mpr h) (fun x => ?_) i
  have hc : Continuous (fun r : ℝ =>
      (scalar (Idx D) x - (r • fiveYMatrix D A B G H T + slope D)).det) :=
    (continuous_const.sub ((continuous_id'.smul continuous_const).add continuous_const)).matrix_det
  have h := (hc.tendsto 0).comp (tendsto_inv_atTop_zero.comp hs)
  simp only [Function.comp_def,zero_smul,zero_add, determinant_factored (slope_charpoly D)] at h
  apply h.congr'
  refine Eventually.of_forall fun n => ?_
  dsimp only
  rw [← scaled_factored (hv n).2 (hs' n), fiveY_affine D A B G H T (s n),smul_add,smul_smul,
    inv_mul_cancel₀ (hs' n).ne', one_smul]

variable {t μ : ℕ → ℝ}

theorem fiveBoth_limits {A B G H T : ℝ} {j : ℕ} {f : ℕ → ℝ[X]} (hA : 0 < A) (hB : 0 < B) (hG : 0 < G) (hH : 0 < H) (hj : j ≤ D)
    (ht : ∀ n, 0 < t n) (ht' : Tendsto t atTop atTop)
    (hμ : Tendsto (fun n => μ n / t n) atTop (𝓝 (j:ℝ)))
    (hf : ∀ n, f n ≠ 0) (hd : ∀ n, (f n).natDegree = D) (hop : ∀ n, fiveOp D A B G H (T+t n) (f n) = C (μ n)*f n)
    (k : ℕ) (hk : k ≤ D) :
    Tendsto (fun n => (f n).coeff k / (f n).coeff 0 / (t n)^k) atTop
      (𝓝 ((profile A B 16 j).coeff k / (profile A B 16 j).coeff 0)) ∧
    Tendsto (fun n => (f n).coeff (D-k) / (f n).coeff D / (t n)^k) atTop
      (𝓝 ((profile G H 1 (D-j)).coeff k / (profile G H 1 (D-j)).coeff 0)) := by
  have h₀ : ∀ n, (f n).coeff 0 ≠ 0 := by
    intro n
    rw [coeff_zero_eq_eval_zero]
    exact fiveEval_zero_ne (hf n) (hop n) hA hB
  have htop : ∀ n, (f n).coeff D ≠ 0 := by
    intro n
    rw [← hd n, coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (hf n)
  have hp := profile_simple hA hB (by norm_num : (0:ℝ)<16) j
  have hq := profile_simple hG hH (by norm_num : (0:ℝ)<1) (D-j)
  constructor
  · refine normalized_limit (D := D) (U := fun i => fiveDownX A B (i+1)) (A := fiveLowerBack D G H)
      (d := fun i => fiveDiagX D A B G H T i) (r := fun i => (i:ℝ)) (F := fun n => (f n).coeff)
      ht ht' hμ (fun i _ => (fiveDownX_neg hA hB (by simp)).ne) rfl h₀ ?_
      (profile_const_nonzero hp) ?_ k hk
    · intro n i hi
      rw [fiveRow_eq (hd n).le (hop n) hi.le]
      unfold fiveDiagX
      ring
    · intro i _
      unfold fiveDownX
      linarith only [fiveProfile_rec_all hA hB (by norm_num : (0:ℝ)<16) j i]
  · refine normalized_limit (D := D) (U := fun i => ((i:ℝ)+1)*(i+G)*(i+H)) (A := fiveUpperBack D A B)
      (d := fun i => fiveDiagX D A B G H T (D-(i:ℝ))) (r := fun i => D-(i:ℝ))
      (F := fun n i => (f n).coeff (D-i)) ht ht' hμ (by intros; positivity) rfl htop ?_
      (profile_const_nonzero hq) ?_ k hk
    · intro n i hi
      rw [fiveReverse_row_eq (hd n).le (hop n) hi]
      unfold fiveDiagX
      ring
    · intro i _
      have h := fiveProfile_rec_all hG hH (by norm_num : (0:ℝ)<1) (D-j) i
      rw [Nat.cast_sub hj] at h
      linarith only [h]

open Set

theorem fiveLarge_location {A B G H T : ℝ} {v : ℕ → Idx D → ℝ} {f : ℕ → ℝ[X]} (hA : 0 < A) (hB : 0 < B) (hG : 0 < G) (hH : 0 < H)
    (ht : ∀ n, 0 < t n) (ht' : Tendsto t atTop atTop) (hv : ∀ n, fiveOrdered D A B G H T (t n) (v n))
    (i : Idx D) (hf : ∀ n, (f n).Monic) (hd : ∀ n, (f n).natDegree = D)
    (hop : ∀ n, fiveOp D A B G H (T+t n) (f n) = C (v n i)*f n) :
    ∀ᶠ n in atTop, located D i.val (f n) := by
  have hj : i.val ≤ D := Nat.le_of_lt_succ i.isLt
  have h := fiveBoth_limits hA hB hG hH hj ht ht' (fiveInfinite_continuation hv ht' ht i)
    (fun n => (hf n).ne_zero) hd (hop)
  have hp := profile_simple hA hB (by norm_num : (0:ℝ)<16) i.val
  have hq := profile_simple hG hH (by norm_num : (0:ℝ)<1) (D-i.val)
  have hi := profile_zeros (a := fun n => normalized (t n) (f n).coeff)
    hp hj ht' (fun k hk => (h k hk).1)
  have ho := profile_zeros (a := fun n => normalized (t n) (fun k => (f n).coeff (D-k)))
    hq (Nat.sub_le _ _) ht' (fun k hk => (h k hk).2)
  filter_upwards [hi,ho] with n h₁ h₂
  obtain ⟨a,ha,ha'⟩ := h₁
  obtain ⟨b,hb,hb'⟩ := h₂
  let r : Slots D i.val → ℝ := Sum.elim (fun k => a k/t n) (fun k => t n / b k)
  have h₁ (k) : a k/t n ∈ Ioo 0 (4:ℝ) := by
    obtain ⟨h₁,h₂,_⟩ := ha' k
    exact ⟨div_pos h₁ (ht n),(div_lt_iff₀ (ht n)).mpr (by linarith)⟩
  have h₂ (k) : 4 < t n / b k := (lt_div_iff₀ (hb' k).1).mpr (hb' k).2.1
  have hr : Function.Injective r := by
    apply Sum.elim_injective.mpr
    refine ⟨fun x y h => ha ((div_left_inj' (ht n).ne').mp h),
      fun x y h => hb (mul_left_cancel₀ (ht n).ne'
        ((div_eq_div_iff (hb' y).1.ne' (hb' x).1.ne').mp h.symm)),
      fun x y => ((h₁ x).2.trans (h₂ y)).ne⟩
  refine ⟨r,hr,?_,full_factorization (hf n) ?_ hr ?_⟩
  · rintro (k|k)
    · exact h₁ k
    · exact h₂ k
  · simp only [Slots, Fintype.card_sum, Fintype.card_fin, hd, Nat.add_sub_of_le hj]
  · rintro (k|k)
    · have h₀ : (f n).coeff 0 ≠ 0 := by
        rw [coeff_zero_eq_eval_zero]
        exact fiveEval_zero_ne (hf n).ne_zero (hop n) hA hB
      exact inner_eval (hd n).le (ht n) h₀ (ha' k).2.2
    · have hD : (f n).coeff D ≠ 0 := by
        rw [← hd n, (hf n).coeff_natDegree]
        exact one_ne_zero
      exact outer_eval (hd n).le (ht n) (hb' k).1 hD (hb' k).2.2

end PolynomialEigenfunctionZeros

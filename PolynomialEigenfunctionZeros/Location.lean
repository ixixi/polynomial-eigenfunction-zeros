module

public import PolynomialEigenfunctionZeros.RootSets

/-! The two profiles give all D roots for sufficiently large deformation. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros
open Polynomial Filter Topology Set

abbrev Slots (D j : ℕ) := Fin j ⊕ Fin (D-j)

def interval {D j : ℕ} : Slots D j → Set ℝ := Sum.elim (fun _ => Ioo 0 4) (fun _ => Ioi 4)

def located (D j : ℕ) (p : ℝ[X]) :=
  ∃ r : Slots D j → ℝ, Function.Injective r ∧ (∀ i, r i ∈ interval (D := D) i) ∧
    p = ∏ i, (X-C (r i))

def series (D : ℕ) (a : ℕ → ℝ) (x : ℝ) := ∑ k ∈ Finset.range (D+1), a k * x^k

variable {D j : ℕ} {p : ℝ[X]} {t : ℕ → ℝ}

theorem series_limit {a : ℕ → ℕ → ℝ} {c : ℝ} (hd : p.natDegree ≤ D)
    (h : ∀ k ≤ D, Tendsto (fun n => a n k) atTop (𝓝 (p.coeff k / c))) (x : ℝ) :
    Tendsto (fun n => series D (a n) x) atTop (𝓝 (eval x p/c)) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hd), Finset.sum_div]
  unfold series
  refine tendsto_finsetSum _ (fun k hk => ?_)
  rw [mul_div_right_comm]
  exact (h k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))).mul_const _

theorem profile_zeros {a : ℕ → ℕ → ℝ} (hp : AllSimplePositive p j) (hj : j ≤ D)
    (ht : Tendsto t atTop atTop)
    (h : ∀ k ≤ D, Tendsto (fun n => a n k) atTop (𝓝 (p.coeff k / p.coeff 0))) :
    ∀ᶠ n in atTop, ∃ w : Fin j → ℝ, Function.Injective w ∧
      ∀ i, 0 < w i ∧ 4*w i < t n ∧ series D (a n) (w i) = 0 := by
  obtain ⟨r,hr,hr',he⟩ := enumerate_roots hp
  have hc := div_ne_zero (leadingCoeff_ne_zero.mpr hp.1) (profile_const_nonzero hp)
  have hl (x : ℝ) : Tendsto (fun n => series D (a n) x) atTop
      (𝓝 (p.leadingCoeff / p.coeff 0 * factored r x)) := by
    rw [← mul_div_right_comm, ← he]
    exact series_limit (hp.2.1.le.trans hj) h x
  have hu (i) : Ioo 0 (r i+1) ∈ 𝓝 (r i) := Ioo_mem_nhds (hr' i) (by linarith)
  filter_upwards [lift_roots (fun n => (show Continuous (series D (a n)) by
    unfold series; fun_prop)) hc hr hl hu, eventually_all.mpr (fun i =>
      ht.eventually (eventually_gt_atTop (4*(r i+1))))] with n hw hb
  obtain ⟨w,hw,hw'⟩ := hw
  exact ⟨w,hw,fun i => ⟨(hw' i).1.1, by linarith [(hw' i).1.2,hb i],(hw' i).2⟩⟩

theorem inner_eval {x s : ℝ} (hd : p.natDegree ≤ D) (hs : 0 < s) (h : p.coeff 0 ≠ 0)
    (hz : series D (normalized s p.coeff) x = 0) : eval (x/s) p = 0 := by
  have he : eval (x/s) p / p.coeff 0 = series D (normalized s p.coeff) x := by
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le hd), Finset.sum_div]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [div_pow]
    unfold normalized
    field_simp
  exact (div_eq_zero_iff.mp (he.trans hz)).resolve_right h

theorem outer_eval {x s : ℝ} (hd : p.natDegree ≤ D) (hs : 0 < s) (hx : 0 < x)
    (h : p.coeff D ≠ 0)
    (hz : series D (normalized s (fun i => p.coeff (D-i))) x = 0) : eval (s/x) p = 0 := by
  have he : eval (s/x) p * ((x/s)^D / p.coeff D) =
      series D (normalized s (fun i => p.coeff (D-i))) x := by
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le hd), ← Finset.sum_range_reflect,Finset.sum_mul]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    simp only [Nat.succ_sub_one, normalized, tsub_zero]
    have hk' := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    rw [show (x/s)^D = (x/s)^(D-k)*(x/s)^k by rw [← pow_add, Nat.sub_add_cancel hk'],
      div_pow,div_pow,div_pow]
    field_simp
  exact (mul_eq_zero.mp (he.trans hz)).resolve_right (div_ne_zero (by positivity) h)

set_option maxHeartbeats 440000 in
theorem large_location {m e : ℝ} {v : ℕ → Idx D → ℝ} {f : ℕ → ℝ[X]} (hm : 0 ≤ m)
    (ht : ∀ n, 0 < t n) (ht' : Tendsto t atTop atTop) (hv : ∀ n, ordered D m e (t n) (v n))
    (i : Idx D) (hf : ∀ n, (f n).Monic)
    (hop : ∀ n, op D m e (t n) (f n) = C (v n i)*f n) :
    ∀ᶠ n in atTop, located D i.val (f n) := by
  have hj : i.val ≤ D := Nat.le_of_lt_succ i.isLt
  have hd n := eigen_degree (hf n).ne_zero (hop n)
  have h := both_limits hm hj ht ht' (infinite_continuation hv ht' ht i)
    (fun n => (hf n).ne_zero) (hop)
  have hp := both_profiles hm i.val (D-i.val)
  have hi := profile_zeros (a := fun n => normalized (t n) (f n).coeff)
    hp.1 hj ht' (fun k hk => (h k hk).1)
  have ho := profile_zeros (a := fun n => normalized (t n) (fun k => (f n).coeff (D-k)))
    hp.2 (Nat.sub_le _ _) ht' (fun k hk => (h k hk).2)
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
        exact eval_zero_ne (hf n).ne_zero (hop n) hm
      exact inner_eval (hd n).le (ht n) h₀ (ha' k).2.2
    · have hD : (f n).coeff D ≠ 0 := by
        rw [← hd n, (hf n).coeff_natDegree]
        exact one_ne_zero
      exact outer_eval (hd n).le (ht n) (hb' k).1 hD (hb' k).2.2

end PolynomialEigenfunctionZeros

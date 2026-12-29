module

public import PolynomialEigenfunctionZeros.Continuation

/-! Boundedness and noncollision at a limit of real-rooted branches. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros
open Polynomial Filter Topology Set
variable {ι : Type} [Fintype ι] {w : ι → ℝ} {D j : ℕ} {p : ℝ[X]} {m e t μ : ℝ}

omit [Fintype ι] in
theorem factors_list (v : ι → ℝ) (s : Finset ι) :
    ∃ l, (∏ i ∈ s, (X-C (v i))) = rootProduct l := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨[],by simp [rootProduct]⟩
  | @insert i s hi ih =>
    obtain ⟨l,hl⟩ := ih
    exact ⟨v i :: l, by rw [Finset.prod_insert hi,hl,rootProduct]⟩

theorem factors_injective (hm : 0 ≤ m) (he : 0 ≤ e) (ht : 0 ≤ t)
    (hp : p ≠ 0) (hop : op D m e t p = C μ*p)
    (hw : p = ∏ i, (X-C (w i))) (hw₀ : ∀ i, 0 < w i) (hw₄ : ∀ i, w i ≠ 4) :
    Function.Injective w := by
  classical
  intro i j hij
  by_contra hne
  let s := Finset.univ.erase i
  have hj : j ∈ s := Finset.mem_erase.mpr ⟨Ne.symm hne,Finset.mem_univ _⟩
  obtain ⟨l,hl⟩ := factors_list w (s.erase j)
  have heq : p = (X-C (w i))^2*rootProduct l := by
    rw [hw, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← Finset.mul_prod_erase _ _ hj,
      hl, ← hij, sq, mul_assoc]
  have h₀ : eval (w i) (rootProduct l) ≠ 0 := by
    intro hz
    have hd : X-C (w i) ∣ rootProduct l := dvd_iff_isRoot.mpr hz
    have h₃ : 3 ≤ rootMultiplicity (w i) p := by
      rw [le_rootMultiplicity_iff hp, heq, pow_succ]
      exact mul_dvd_mul_left _ hd
    exact (by decide : ¬ (3:ℕ) ≤ 2) (h₃.trans
      (no_triple hp hop (hw₀ i).ne' (hw₄ i)))
  rw [heq] at hop
  exact no_collision (μ := μ) (D := D) hm he ht (hw₀ i) (hw₄ i) l h₀ hop

theorem root_bound (hw : p = ∏ i, (X-C (w i))) (hw₀ : ∀ i, 0 < w i) (i : ι) :
    w i ≤ |eval (-1) p| := by
  classical
  have h (s : Finset ι) : 1 ≤ ∏ j ∈ s, |(-1:ℝ)-w j| := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [Finset.prod_insert hj]
      exact one_le_mul_of_one_le_of_one_le (by
        rw [abs_of_neg (by linarith [hw₀ j] : (-1:ℝ)-w j < 0)]
        linarith [hw₀ j]) ih
  simp only [hw,eval_prod,eval_sub,eval_X,eval_C,Finset.abs_prod]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  exact le_trans (by rw [abs_of_neg (by linarith [hw₀ i] : (-1:ℝ)-w i < 0)]; linarith)
    (le_mul_of_one_le_right (abs_nonneg _) (h (Finset.univ.erase i)))

theorem interval_positive {i : Slots D j} {x : ℝ} (h : x ∈ interval (D := D) i) :
    0 < x := by
  cases i
  · exact (show x ∈ Ioo (0:ℝ) 4 from h).1
  · exact lt_trans (by norm_num : (0:ℝ)<4) (show 4 < x from h)

variable {f : Time → ℝ[X]}

theorem location_closed (hm : 0 ≤ m) (he : e = 0 ∨ e = 1)
    (hf : ∀ t, f t ≠ 0) (hop : ∀ t, ∃ μ, op D m e t.val (f t) = C μ*f t)
    (hc : ∀ x, Continuous (fun t => eval x (f t))) :
    IsClosed {t | located D j (f t)} := by
  apply IsSeqClosed.isClosed
  intro u a hu ha
  change ∀ n, located D j (f (u n)) at hu
  choose r _ hr heq using hu
  have hpos n i := interval_positive (hr n i)
  let B := |eval (-1) (f a)| + 1
  have hb : ∀ᶠ n in atTop, r n ∈ Icc (0 : Slots D j → ℝ) (fun _ => B) := by
    filter_upwards [(((hc (-1)).tendsto a).comp ha).abs.eventually_lt_const
      (show |eval (-1) (f a)| < B by unfold B; linarith)] with n hn
    exact ⟨fun i => (hpos n i).le, fun i => (root_bound (heq n) (hpos n) i).trans hn.le⟩
  obtain ⟨w,hw,φ,hφ,hl⟩ := isCompact_Icc.tendsto_subseq' hb.frequently
  have hlim := tendsto_pi_nhds.mp hl
  have hw' : f a = ∏ i, (X-C (w i)) := by
    apply Polynomial.funext
    intro x
    simp only [eval_prod,eval_sub,eval_X,eval_C]
    have h₁ := ((hc x).tendsto a).comp (ha.comp hφ.tendsto_atTop)
    have h₂ : Tendsto (fun n => ∏ i, (x-r (φ n) i)) atTop (𝓝 (∏ i, (x-w i))) :=
      tendsto_finsetProd _ (fun i _ => tendsto_const_nhds.sub (hlim i))
    apply tendsto_nhds_unique h₁
    simpa only [Function.comp_def,heq,eval_prod,eval_sub,eval_X,eval_C] using h₂
  obtain ⟨μ,hμ⟩ := hop a
  have hz i : eval (w i) (f a) = 0 := by
    rw [hw',eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have h₀ (i) : 0 < w i := (show 0 ≤ w i from hw.1 i).lt_of_ne (by
    intro e'
    exact eval_zero_ne (hf a) hμ hm (e' ▸ hz i))
  have h₄ (i) : w i ≠ 4 := fun h => eval_four_ne (hf a) hμ hm he a.property
    (by rw [eigen_degree (hf a) hμ]) (h ▸ hz i)
  refine ⟨w,factors_injective hm (by rcases he with rfl|rfl <;> norm_num) a.property (hf a) hμ hw' h₀ h₄,?_,hw'⟩
  rintro (i|i)
  · have hle : w (.inl i) ≤ 4 := le_of_tendsto (hlim (.inl i))
      (Eventually.of_forall fun n => (show r (φ n) (.inl i) ∈ Ioo (0:ℝ) 4
        from hr (φ n) (.inl i)).2.le)
    exact ⟨h₀ _,hle.lt_of_ne (h₄ _)⟩
  · have hle : 4 ≤ w (.inr i) := ge_of_tendsto (hlim (.inr i))
      (Eventually.of_forall fun n => (show 4 < r (φ n) (.inr i) from hr (φ n) (.inr i)).le)
    exact hle.lt_of_ne (h₄ _).symm

end PolynomialEigenfunctionZeros

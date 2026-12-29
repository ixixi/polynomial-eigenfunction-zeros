module

public import PolynomialEigenfunctionZeros.FiveLarge
public import PolynomialEigenfunctionZeros.FiveCollision

/-! Continuity of monic eigenpolynomials and openness of the zero count. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros
open Polynomial Filter Topology Set

variable {D j : ℕ} {A B G H T : ℝ} {v : Time → Idx D → ℝ} {f : Time → ℝ[X]}

theorem fiveBranch_continuous (hv : ∀ t, fiveOrdered D A B G H T t.val (v t)) (i : Idx D) :
    Continuous (fun t => v t i) :=
  continuous_iff_continuousAt.mpr fun t =>
    fiveFinite_continuation (hv t) hv (continuous_subtype_val.tendsto t) i

theorem fiveCoefficients_continuous (hA : 0 < A) (hB : 0 < B) (hv : ∀ t, fiveOrdered D A B G H T t.val (v t))
    (i : Idx D) (hf : ∀ t, (f t).Monic) (hd : ∀ t, (f t).natDegree = D)
    (hop : ∀ t, fiveOp D A B G H (T+t.val) (f t) = C (v t i)*f t) (k : ℕ) (hk : k ≤ D) :
    Continuous (fun t => (f t).coeff k) := by
  let a := fun (k : ℕ) (t : Time) => (f t).coeff k / (f t).coeff 0
  have h₀ t : (f t).coeff 0 ≠ 0 := by
    rw [coeff_zero_eq_eval_zero]
    exact fiveEval_zero_ne (hf t).ne_zero (hop t) hA hB
  have hmon t : (f t).coeff D = 1 := by
    rw [← hd t, (hf t).coeff_natDegree]
  have hc (l) (hl : l ≤ D) : Continuous (a l) := by
    induction l using Nat.strong_induction_on with
    | h l ih =>
      cases l with
      | zero =>
        simp only [a,fun t => div_self (h₀ t)]
        exact continuous_const
      | succ l =>
        have hu := (fiveDownX_neg (k := l+1) hA hB (by simp)).ne
        have he : a (l+1) = fun t => ((v t i - fiveDiagX D A B G H (T+t.val) l)*a l t -
            fiveLowerBack D G H l*a (l-1) t)/fiveDownX A B (l+1) := by
          funext t
          have h := fiveRow_eq (hd t).le (hop t) (show l ≤ D by omega)
          unfold a
          rw [eq_div_iff hu,div_mul_eq_mul_div,mul_comm ((f t).coeff (l+1)),h]
          ring
        rw [he]
        have hd : Continuous (fun t : Time => fiveDiagX D A B G H (T+t.val) l) := by unfold fiveDiagX; fun_prop
        exact (((fiveBranch_continuous hv i).sub hd |>.mul (ih l (by omega) (by omega))).sub
          (continuous_const.mul (ih (l-1) (by omega) (by omega)))).div_const _
  have hD t : a D t ≠ 0 := div_ne_zero (by rw [hmon]; exact one_ne_zero) (h₀ t)
  have he : (fun t => (f t).coeff k) = a k / a D := by
    funext t
    simp only [Pi.div_apply,a,hmon]
    have := h₀ t
    field_simp
  rw [he]
  exact (hc k hk).div (hc D le_rfl) hD

theorem fivePointwise_continuous (hA : 0 < A) (hB : 0 < B) (hv : ∀ t, fiveOrdered D A B G H T t.val (v t))
    (i : Idx D) (hf : ∀ t, (f t).Monic) (hd : ∀ t, (f t).natDegree = D)
    (hop : ∀ t, fiveOp D A B G H (T+t.val) (f t) = C (v t i)*f t) (x : ℝ) :
    Continuous (fun t => eval x (f t)) := by
  simp_rw [fun t => eval_eq_sum_range' (Nat.lt_succ_of_le
    (hd t).le) x]
  exact continuous_finsetSum _ (fun k hk =>
    (fiveCoefficients_continuous hA hB hv i hf hd hop k
      (Nat.le_of_lt_succ (Finset.mem_range.mp hk))).mul continuous_const)

variable {ι : Type} [Fintype ι] {w : ι → ℝ} {p : ℝ[X]} {μ : ℝ}

theorem fiveFactors_injective (hA : 0 < A) (hB : 0 < B) (hG : 0 < G) (hH : 0 < H) (hT : 0 < T)
    (hp : p ≠ 0) (hpD : p.natDegree = D) (hop : fiveOp D A B G H T p = C μ*p)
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
      (fiveNo_triple hp hop (hw₀ i).ne' (hw₄ i)))
  rw [heq] at hop hpD
  exact fiveNo_collision (μ := μ) (D := D) hA hB hG hH hT (hw₀ i) (hw₄ i) l h₀ hpD hop

theorem fiveLocation_closed (hA : 0 < A) (hB : 0 < B) (hG : 0 < G) (hH : 0 < H) (hT : 0 < T)
    (hf : ∀ t, f t ≠ 0) (hd : ∀ t, (f t).natDegree = D) (hop : ∀ t, ∃ μ, fiveOp D A B G H (T+t.val) (f t) = C μ*f t)
    (hc : ∀ x, Continuous (fun t => eval x (f t))) :
    IsClosed {t | located D j (f t)} := by
  apply IsSeqClosed.isClosed
  intro u a hu ha
  change ∀ n, located D j (f (u n)) at hu
  choose r _ hr heq using hu
  have hpos n i := interval_positive (hr n i)
  let lim := |eval (-1) (f a)| + 1
  have hb : ∀ᶠ n in atTop, r n ∈ Icc (0 : Slots D j → ℝ) (fun _ => lim) := by
    filter_upwards [(((hc (-1)).tendsto a).comp ha).abs.eventually_lt_const
      (show |eval (-1) (f a)| < lim by unfold lim; linarith)] with n hn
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
    exact fiveEval_zero_ne (hf a) hμ hA hB (e' ▸ hz i))
  have h₄ (i) : w i ≠ 4 := fun h => fiveEval_four_ne (hf a) hμ hA hB hG hH (add_pos_of_pos_of_nonneg hT a.property)
    (by rw [hd a]) (h ▸ hz i)
  refine ⟨w,fiveFactors_injective hA hB hG hH (add_pos_of_pos_of_nonneg hT a.property) (hf a) (hd a) hμ hw' h₀ h₄,?_,hw'⟩
  rintro (i|i)
  · have hle : w (.inl i) ≤ 4 := le_of_tendsto (hlim (.inl i))
      (Eventually.of_forall fun n => (show r (φ n) (.inl i) ∈ Ioo (0:ℝ) 4
        from hr (φ n) (.inl i)).2.le)
    exact ⟨h₀ _,hle.lt_of_ne (h₄ _)⟩
  · have hle : 4 ≤ w (.inr i) := ge_of_tendsto (hlim (.inr i))
      (Eventually.of_forall fun n => (show 4 < r (φ n) (.inr i) from hr (φ n) (.inr i)).le)
    exact hle.lt_of_ne (h₄ _).symm

theorem fiveLocation_all {v : Time → Idx D → ℝ} {f : Time → ℝ[X]}
    (hA : 0 < A) (hB : 0 < B) (hG : 0 < G) (hH : 0 < H) (hT : 0 < T)
    (hv : ∀ s, fiveOrdered D A B G H T s.val (v s)) (i : Idx D) (hf : ∀ s, (f s).Monic) (hd : ∀ s, (f s).natDegree = D)
    (hop : ∀ s, fiveOp D A B G H (T+s.val) (f s) = C (v s i)*f s) (s : Time) :
    located D i.val (f s) := by
  have hc := fivePointwise_continuous hA hB hv i hf hd hop
  have hclosed := fiveLocation_closed (j := i.val) hA hB hG hH hT (fun s => (hf s).ne_zero) hd
    (fun s => ⟨v s i,hop s⟩) hc
  have hopen := location_open (Nat.le_of_lt_succ i.isLt) hf
    hd hc
  let u : ℕ → Time := fun n => ⟨n+1, by simp; positivity⟩
  have ht : Tendsto (fun n => (u n).val) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hl := fiveLarge_location (v := fun n => v (u n)) (f := fun n => f (u n))
    hA hB hG hH (fun n => by simp [u]; positivity) ht (fun n => hv (u n)) i
    (fun n => hf (u n)) (fun n => hd (u n)) (fun n => hop (u n))
  obtain ⟨n,hn⟩ := hl.exists
  have : PreconnectedSpace Time := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ici
  have heq := IsClopen.eq_univ ⟨hclosed,hopen⟩ ⟨u n, hn⟩
  exact (show s ∈ {s | located D i.val (f s)} from heq.symm ▸ mem_univ s)

theorem fiveOrdered_locations (hA : 0 < A) (hB : 0 < B)
    (hG : 0 < G) (hH : 0 < H) (hT : 0 < T) :
    ∃ v : Idx D → ℝ, StrictMono v ∧
      (fiveYMatrix D A B G H T).charpoly = ∏ i, (X - C (v i)) ∧
      ∀ i, ∃! p : ℝ[X], p.Monic ∧ p.natDegree = D ∧ fiveOp D A B G H T p = C (v i)*p ∧
        located D i.val p ∧ locatedY D i.val p := by
  choose v hv hve hf using
    (fun s : Time => fiveFinite_spectrum D hA hB hG hH (add_pos_of_pos_of_nonneg hT s.property))
  let s : Time := ⟨0,le_rfl⟩
  have hs : T+s.val = T := add_zero _
  refine ⟨v s,hv s,hs ▸ hve s, fun i => ?_⟩
  choose f h using fun s => (hf s i).exists
  have hl := fiveLocation_all (v := v) (f := f) hA hB hG hH hT (fun s => ⟨hv s,hve s⟩) i
    (fun s => (h s).1) (fun s => (h s).2.1) (fun s => (h s).2.2.2.2) s
  refine ⟨f s,⟨(h s).1,(h s).2.1,hs ▸ (h s).2.2.2.2,hl,translate_location hl⟩,?_⟩
  rintro g ⟨hg,hd,hop,_,_⟩
  exact fiveMonic_unique hG hH hd.le (h s).2.1.le hg (h s).1 hop
    (show fiveOp D A B G H T (f s) = C (v s i)*f s from hs ▸ (h s).2.2.2.2)

end PolynomialEigenfunctionZeros

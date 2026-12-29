module

public import PolynomialEigenfunctionZeros.QuarticMontel
public import PolynomialEigenfunctionZeros.QuarticBarrier

/-! Simultaneous compactness for the critical scale and finer scales. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros.Quartic
open Polynomial Filter Topology Set

structure Sample (a : ℝ) (j : ℕ) where
  D : ℕ
  h : ℝ
  κ : ℝ
  E : ℝ
  p : ℝ[X]
  r : Slots D j → ℝ
  pos : 0 < h
  equation : eigen h a κ E p
  factor : p = ∏ i, (X-C (r i))
  places : ∀ i, r i ∈ interval (D := D) i
  distinct : Function.Injective r

variable {a κ w L : ℝ} {j : ℕ}

theorem Sample.positive (u : Sample a j) (i) : 0 < u.r i := interval_positive (u.places i)

theorem Sample.away (u : Sample a j) (i) : 4 ≠ u.r i := by
  cases i with
  | inl k => exact (show u.r (.inl k) < 4 from (u.places (.inl k)).2).ne'
  | inr k => exact (show 4 < u.r (.inr k) from u.places (.inr k)).ne

theorem Sample.value_ne (u : Sample a j) : eval 4 u.p ≠ 0 := by
  rw [u.factor]
  exact (product_jets u.away Finset.univ).1

def Sample.fn (u : Sample a j) (w : ℝ) := profile u.h w u.p

theorem sample_of_location {D : ℕ} {h E : ℝ} {p : ℝ[X]} (hh : 0 < h)
    (he : eigen h a κ E p) (hl : located D j p) :
    ∃ u : Sample a j, u.D = D ∧ u.h = h ∧ u.κ = κ ∧ u.E = E ∧ u.p = p := by
  obtain ⟨r,hd,hw,hr⟩ := hl
  exact ⟨⟨D,h,κ,E,p,r,hh,he,hr,hw,hd⟩,rfl,rfl,rfl,rfl,rfl⟩

def slopeAt (h a κ w L : ℝ) := (L-w*constantTerm h a κ)/driftZero h a κ

def squareAt (h a κ w L : ℝ) :=
  let l := slopeAt h a κ w L
  l^2 + ((w*driftOne h a κ+w*constantTerm h a κ-L)*l+w^2*linearTerm h a κ) /
    (speed h κ+driftZero h a κ)

theorem sample_bound (u : Sample a j) (w : ℝ) (h1 : driftZero u.h a u.κ ≠ 0)
    (h2 : speed u.h u.κ+driftZero u.h a u.κ ≠ 0) (z : ℂ) :
    ‖u.fn w z‖ ≤ Real.exp (slopeAt u.h a u.κ w (w*u.E)*z.re +
      squareAt u.h a u.κ w (w*u.E)*(‖z‖^2/2)) := by
  have h₁ := origin_first u.pos.ne' u.equation u.factor u.away w
  have h₂ := origin_second u.pos.ne' u.equation u.factor u.away w
  dsimp only at h₂
  have hl : slopeAt u.h a u.κ w (w*u.E) = slope u.r u.h w 0 := by
    rw [slopeAt,div_eq_iff h1]; linarith
  have hq : squareAt u.h a u.κ w (w*u.E) = moment u.r u.h w 0 2 := by
    rw [squareAt,hl]
    field_simp
    linarith
  rw [hl,hq]
  exact product_growth u.factor u.away _ _ _

theorem normal_samples {u : ℕ → Sample a j} {ws : ℕ → ℝ}
    (ha : 0 < a) (h₀ : Tendsto (fun n => (u n).h) atTop (𝓝 0))
    (hk : Tendsto (fun n => (u n).κ) atTop (𝓝 κ)) (hw : Tendsto ws atTop (𝓝 w))
    (hL : Tendsto (fun n => ws n*(u n).E) atTop (𝓝 L)) :
    ∃ (U : ℂ → ℂ) (φ : ℕ → ℕ), StrictMono φ ∧
      TendstoLocallyUniformlyOn (fun n => (u (φ n)).fn (ws (φ n))) U atTop univ ∧
      regular a κ w L U := by
  have hn₁ : driftZero 0 a κ ≠ 0 := by simp [driftZero,ha.ne']
  have hn₂ : speed 0 κ+driftZero 0 a κ ≠ 0 := by
    norm_num [speed,driftZero]; linarith
  have ht := h₀.prodMk_nhds (hk.prodMk_nhds (hw.prodMk_nhds hL))
  let b : ℝ × ℝ × ℝ × ℝ := (0,κ,w,L)
  have h1 : ContinuousAt (fun p : ℝ × ℝ × ℝ × ℝ => driftZero p.1 a p.2.1) b := by
    unfold driftZero constantTerm; fun_prop
  have h2 : ContinuousAt (fun p : ℝ × ℝ × ℝ × ℝ => speed p.1 p.2.1+driftZero p.1 a p.2.1) b := by
    unfold speed driftZero constantTerm; fun_prop
  have hl : ContinuousAt (fun p : ℝ × ℝ × ℝ × ℝ =>
      slopeAt p.1 a p.2.1 p.2.2.1 p.2.2.2) b := by
    unfold slopeAt
    exact ContinuousAt.div (by unfold constantTerm; fun_prop) h1 hn₁
  have hq : ContinuousAt (fun p : ℝ × ℝ × ℝ × ℝ =>
      squareAt p.1 a p.2.1 p.2.2.1 p.2.2.2) b := by
    unfold squareAt
    exact (hl.pow 2).add (ContinuousAt.div (by
      unfold constantTerm linearTerm driftOne
      fun_prop) h2 hn₂)
  obtain ⟨M,hlM⟩ := (hl.tendsto.comp ht).abs.bddAbove_range
  obtain ⟨B,hqB⟩ := (hq.tendsto.comp ht).abs.bddAbove_range
  have hb (R : ℝ) : ∃ M > (0:ℝ), ∀ᶠ n in atTop, ∀ z, ‖z‖ ≤ R → ‖(u n).fn (ws n) z‖ ≤ M := by
    refine ⟨Real.exp (|M| * |R|+|B| * (|R|^2/2)),Real.exp_pos _,?_⟩
    filter_upwards [(h1.tendsto.comp ht).eventually_ne hn₁,
      (h2.tendsto.comp ht).eventually_ne hn₂] with n hn1 hn2
    intro z hz
    apply le_trans (sample_bound (u n) (ws n) hn1 hn2 z)
    rw [Real.exp_le_exp]
    refine add_le_add ((le_abs_self _).trans ?_) ?_
    · rw [abs_mul]
      exact mul_le_mul ((hlM (mem_range_self n)).trans (le_abs_self _))
        ((Complex.abs_re_le_norm z).trans (hz.trans (le_abs_self _))) (abs_nonneg _) (abs_nonneg _)
    · exact mul_le_mul ((le_abs_self _).trans ((hqB (mem_range_self n)).trans (le_abs_self _)))
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hz.trans (le_abs_self _)) 2)
          (by norm_num)) (by positivity) (abs_nonneg _)
  obtain ⟨U,φ,hφ,hU⟩ := entire_subsequence (F := fun n => (u n).fn (ws n))
    (fun _ => profile_entire _ _ _) hb
  refine ⟨U,φ,hφ,hU,scaled_limit (ps := fun n => (u (φ n)).p) (es := fun n => (u (φ n)).E)
    (h₀.comp hφ.tendsto_atTop) (hk.comp hφ.tendsto_atTop) (hw.comp hφ.tendsto_atTop)
    (hL.comp hφ.tendsto_atTop) (Eventually.of_forall fun n =>
      ⟨(u (φ n)).pos.ne',(u (φ n)).value_ne,(u (φ n)).equation⟩) hU⟩

end PolynomialEigenfunctionZeros.Quartic

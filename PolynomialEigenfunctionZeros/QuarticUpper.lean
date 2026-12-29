module

public import PolynomialEigenfunctionZeros.QuarticOscillation

/-! Blow-up at the regular singular point excludes escape of the scaled
eigenvalues to positive infinity. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros.Quartic
open Polynomial Filter Topology Set

variable {a κ w L : ℝ} {j : ℕ} {U : ℂ → ℂ}

theorem slope_crossing {f : ℝ → ℝ} {x : ℝ}
    (hd : Differentiable ℝ f) (hz : f x = 0) (hs : deriv f x ≠ 0) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), f (x-r)*f (x+r) < 0 := by
  have hc : Continuous (dslope f x) := by
    refine continuous_iff_continuousAt.mpr fun y => ?_
    by_cases h : y = x
    · rw [h]; exact continuousAt_dslope_same.mpr (hd x)
    · exact (continuousAt_dslope_of_ne h).mpr (hd y).continuousAt
  have he (y) : (y-x)*dslope f x y = f y := by
    simpa [hz] using sub_smul_dslope f x y
  simpa only [he] using crossing hc (by simpa [dslope_same] using hs : dslope f x x ≠ 0)

theorem Sample.zero_iff (u : Sample a j) {w : ℝ} (_hw : 0 < w) (x : ℝ) :
    realPart (u.fn w) x = 0 ↔ ∃ i, w*x = scaledZero u.h (u.r i) := by
  have hne : u.h ≠ 0 := u.pos.ne'
  have he : u.fn w x = (Complex.ofReal (Real.exp ((-w/u.h)*x) *
      ∏ i, (1+tilt u.h w (u.r i)*x))) := by
    rw [Sample.fn,product_profile u.factor u.away]
    simp only [Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_prod,Complex.ofReal_add,
      Complex.ofReal_one]
  rw [realPart,he,Complex.ofReal_re,mul_eq_zero,or_iff_right (Real.exp_pos _).ne',
    Finset.prod_eq_zero_iff]
  refine exists_congr fun i => ?_
  rw [and_iff_right (Finset.mem_univ i)]
  have ht := sub_ne_zero.mpr (u.away i)
  unfold tilt scaledZero
  field_simp
  constructor <;> intro h <;> linarith

theorem Sample.left_zeros (u : Sample a j) {w : ℝ} (hw : 0 < w) {x : ℝ}
    (hx : 0 < x) (hz : realPart (u.fn w) x = 0) :
    ∃ i : Fin j, w*x = scaledZero u.h (u.r (.inl i)) := by
  obtain ⟨i,hi⟩ := (u.zero_iff hw x).mp hz
  cases i with
  | inl k => exact ⟨k,hi⟩
  | inr k =>
    have hr : 4 < u.r (.inr k) := u.places (.inr k)
    have ht : scaledZero u.h (u.r (.inr k)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr.le) (by positivity)
    linarith [mul_pos hw hx]

theorem finite_cap (u : Sample a j) {w : ℝ} (hw : 0 < w)
    {m : ℕ} {y : Fin m → ℝ} (hy : StrictMono y)
    (hz : ∀ i, 0 < y i ∧ realPart (u.fn w) (y i) = 0) : m ≤ j := by
  choose k hk using fun i => u.left_zeros hw (hz i).1 (hz i).2
  have hin : Function.Injective k := by
    intro b c hbc
    apply hy.injective
    apply mul_left_cancel₀ hw.ne'
    rw [hk,hk,hbc]
  simpa using Fintype.card_le_of_injective k hin

theorem limit_cap {u : ℕ → Sample a j} {ws : ℕ → ℝ}
    (ha : 0 < a) (hw : ∀ n, 0 < ws n) (h : regular a κ w L U)
    (hf : TendstoLocallyUniformlyOn (fun n => (u n).fn (ws n)) U atTop univ)
    {m : ℕ} {y : Fin m → ℝ} (hy : StrictMono y)
    (hz : ∀ i, 0 < y i ∧ realPart U (y i) = 0) : m ≤ j := by
  have hr := sample_real_limit hf
  have hc (i) := slope_crossing (realPart_smooth h.1) (hz i).2
    (h.real_simple ha hr _ (hz i).2)
  have hp (i) : ∀ᶠ r in 𝓝[>] (0:ℝ), r < y i :=
    (gt_mem_nhds (hz i).1 : ∀ᶠ r in 𝓝 (0:ℝ), r < y i).filter_mono nhdsWithin_le_nhds
  obtain ⟨r,hs,hs',hp',h₀⟩ := ((separated hy).and ((eventually_all.mpr hc).and
    ((eventually_all.mpr hp).and self_mem_nhdsWithin))).exists
  have h₁ : 0 < r := h₀
  have ht (x : ℝ) : Tendsto (fun n => realPart ((u n).fn (ws n)) x) atTop (𝓝 (realPart U x)) :=
    Complex.continuous_re.continuousAt.tendsto.comp (hf.tendsto_at (mem_univ (x:ℂ)))
  have hrt (i) := persists (fun n => (realPart_smooth (show Differentiable ℂ ((u n).fn (ws n))
    from profile_entire _ _ _)).continuous) ht (by linarith : y i-r ≤ y i+r) (hs' i)
  obtain ⟨n,hn⟩ := (eventually_all.mpr hrt).exists
  choose z hmem hzero using hn
  exact finite_cap (u n) (hw n) (y := z)
    (fun i k hik => ((hmem i).2.trans_lt (hs i k hik)).trans_le (hmem k).1)
    (fun i => ⟨(sub_pos.mpr (hp' i)).trans_le (hmem i).1,hzero i⟩)

theorem many_roots {f : ℝ → ℝ} (hf : ∀ R, ∃ x > R, f x = 0) (n : ℕ) (R : ℝ) :
    ∃ y : Fin n → ℝ, StrictMono y ∧ ∀ i, R < y i ∧ f (y i) = 0 := by
  induction n generalizing R with
  | zero => exact ⟨Fin.elim0,fun i => i.elim0,fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨x,hx,hz⟩ := hf R
    obtain ⟨y,hy,hy'⟩ := ih x
    refine ⟨Fin.cons x y,Fin.strictMono_cons.mpr ⟨fun i => (hy' i).1,hy⟩,?_⟩
    intro i
    cases i using Fin.cases with
    | zero => simpa using And.intro hx hz
    | succ k => simpa using And.intro (hx.trans (hy' k).1) (hy' k).2

theorem energy_ceiling {u : ℕ → Sample a j} (ha : 0 < a)
    (h₀ : Tendsto (fun n => (u n).h) atTop (𝓝 0))
    (hk : Tendsto (fun n => (u n).κ) atTop (𝓝 κ)) :
    ∃ R, ∀ᶠ n in atTop, (u n).E ≤ R := by
  by_contra! hb
  have hc (k : ℕ) : ∃ n ≥ k, (k:ℝ) < (u n).E := frequently_atTop.1 (hb k) k
  choose φ hφ hφ' using hc
  have ht : Tendsto φ atTop atTop := tendsto_atTop_mono hφ tendsto_id
  let ws := fun n => (u (φ n)).E⁻¹
  have hw (n) : 0 < ws n := inv_pos.mpr ((Nat.cast_nonneg _).trans_lt (hφ' n))
  have hws : Tendsto ws atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
    (tendsto_atTop_mono (fun n => (hφ' n).le) tendsto_natCast_atTop_atTop)
  have hL : Tendsto (fun n => ws n*(u (φ n)).E) atTop (𝓝 1) :=
    tendsto_const_nhds.congr' (Eventually.of_forall fun n =>
      (inv_mul_cancel₀ ((Nat.cast_nonneg _).trans_lt (hφ' n)).ne').symm)
  obtain ⟨U,ψ,_,hf,h⟩ := normal_samples (u := u ∘ φ) ha (h₀.comp ht) (hk.comp ht) hws hL
  obtain ⟨y,hy,hz⟩ := many_roots (bessel_zeros h (sample_real_limit hf)) (j+1) 0
  exact Nat.not_succ_le_self j (limit_cap ha (fun n => hw (ψ n)) h hf hy hz)

end PolynomialEigenfunctionZeros.Quartic

module

public import PolynomialEigenfunctionZeros.QuarticUpper

/-! No loss or coalescence of the positive nodes. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros.Quartic
open Polynomial Filter Topology Set

variable {a κ L : ℝ} {j : ℕ} {U : ℂ → ℂ}
variable {u : ℕ → Sample a j}

def Sample.left (t : Sample a j) (i : Fin j) := scaledZero t.h (t.r (.inl i))

theorem Sample.left_pos (t : Sample a j) (i : Fin j) : 0 < t.left i := by
  have ht : t.r (.inl i) < 4 := (t.places (.inl i)).2
  have := t.pos
  exact div_pos (sub_pos.mpr ht) (by positivity)

theorem Sample.left_zero (t : Sample a j) (i : Fin j) : realPart (t.fn 1) (t.left i) = 0 :=
  (t.zero_iff one_pos _).2 ⟨.inl i,one_mul _⟩

theorem Sample.left_injective (t : Sample a j) : Function.Injective t.left := by
  intro i k h
  have := t.pos
  unfold left scaledZero at h
  field_simp at h
  exact Sum.inl.inj (t.distinct (by linarith))

theorem moving_eval {F : ℕ → ℂ → ℂ} {x : ℕ → ℝ} {r : ℝ} {φ : ℕ → ℕ}
    (hd : ∀ n, Differentiable ℂ (F n)) (hu : Differentiable ℂ U)
    (hf : TendstoLocallyUniformlyOn F U atTop univ) (hφ : Tendsto φ atTop atTop)
    (hx : Tendsto x atTop (𝓝 r)) :
    Tendsto (fun n => realPart (F (φ n)) (x n)) atTop (𝓝 (realPart U r)) := by
  let A : ℕ → C(ℂ,ℂ) := fun n => ⟨F n,(hd n).continuous⟩
  let V : C(ℂ,ℂ) := ⟨U,hu.continuous⟩
  have hA : Tendsto A atTop (𝓝 V) :=
    ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mpr
      (tendstoLocallyUniformlyOn_univ.mp hf)
  have ht := (hA.comp hφ).prodMk_nhds ((Complex.continuous_ofReal.tendsto r).comp hx)
  exact Complex.continuous_re.continuousAt.tendsto.comp
    ((continuous_eval (F := C(ℂ,ℂ))).continuousAt.tendsto.comp ht)

theorem moving_derivative {F : ℕ → ℂ → ℂ} {x : ℕ → ℝ} {r : ℝ} {φ : ℕ → ℕ}
    (hd : ∀ n, Differentiable ℂ (F n)) (hu : Differentiable ℂ U)
    (hf : TendstoLocallyUniformlyOn F U atTop univ) (hφ : Tendsto φ atTop atTop)
    (hx : Tendsto x atTop (𝓝 r)) :
    Tendsto (fun n => deriv (realPart (F (φ n))) (x n)) atTop (𝓝 (deriv (realPart U) r)) := by
  simp only [realPart_deriv hu,realPart_deriv (hd _)]
  exact moving_eval (F := deriv ∘ F) (fun n => (hd n).deriv) hu.deriv
    (hf.deriv (Eventually.of_forall fun n => (hd n).differentiableOn) isOpen_univ) hφ hx

theorem coalescence {F : ℕ → ℂ → ℂ} {x y : ℕ → ℝ} {r : ℝ} {φ : ℕ → ℕ}
    (hd : ∀ n, Differentiable ℂ (F n)) (hu : Differentiable ℂ U)
    (hf : TendstoLocallyUniformlyOn F U atTop univ) (hφ : Tendsto φ atTop atTop)
    (hx : Tendsto x atTop (𝓝 r)) (hy : Tendsto y atTop (𝓝 r))
    (hne : ∀ n, x n ≠ y n) (hz : ∀ n, realPart (F (φ n)) (x n) = realPart (F (φ n)) (y n)) :
    deriv (realPart U) r = 0 := by
  have h (n) : ∃ t ∈ Ioo (min (x n) (y n)) (max (x n) (y n)),
      deriv (realPart (F (φ n))) t = 0 := by
    rcases (hne n).lt_or_gt with h|h
    · rw [min_eq_left h.le,max_eq_right h.le]
      exact exists_deriv_eq_zero h (realPart_smooth (hd _)).continuous.continuousOn (hz n)
    · rw [min_eq_right h.le,max_eq_left h.le]
      exact exists_deriv_eq_zero h (realPart_smooth (hd _)).continuous.continuousOn (hz n).symm
  choose z hmem hz' using h
  have ht : Tendsto z atTop (𝓝 r) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using hx.min hy)
      (by simpa using hx.max hy) (fun n => (hmem n).1.le) (fun n => (hmem n).2.le)
  exact tendsto_nhds_unique_of_eventuallyEq (moving_derivative hd hu hf hφ ht)
    tendsto_const_nhds (Eventually.of_forall hz')

theorem sorted_nodes {y : Fin j → ℝ} (hy : Function.Injective y) :
    ∃ v : Fin j → ℝ, StrictMono v ∧ range v = range y := by
  let s := Finset.univ.image y
  have hc : s.card = j := by simp [s,Finset.card_image_of_injective _ hy]
  exact ⟨s.orderEmbOfFin hc,(s.orderEmbOfFin hc).strictMono,
    by rw [Finset.range_orderEmbOfFin]; simp [s]⟩

theorem left_bound {R : ℝ} (ha : 0 < a)
    (h₀ : Tendsto (fun n => (u n).h) atTop (𝓝 0))
    (hk : Tendsto (fun n => (u n).κ) atTop (𝓝 κ))
    (hR : ∀ᶠ n in atTop, (u n).E ≤ R) :
    ∃ C : ℝ, ∀ᶠ n in atTop, ∀ i, (u n).left i ≤ C := by
  have hc : Continuous (fun t : ℝ × ℝ => floorCost t.1 a t.2) := by
    unfold floorCost constantTerm linearTerm; fun_prop
  let b := floorCost 0 a κ
  have ht : Tendsto (fun n => floorCost (u n).h a (u n).κ) atTop (𝓝 b) :=
    (hc.tendsto _).comp (h₀.prodMk_nhds hk)
  refine ⟨R-b+2,?_⟩
  filter_upwards [hR,eventually_safe ha h₀ hk R,ht.eventually_const_le
    (show b-1 < b by linarith)] with n hn hs hb
  intro i
  have hl : (u n).r (.inl i) < 4 := ((u n).places (.inl i)).2
  have h := scaledZero_barrier (u n).pos hs hn (u n).equation (u n).factor (u n).positive _ hl
  change floorCost _ _ _ + ((u n).left i)^2 ≤ _ at h
  nlinarith [sq_nonneg ((u n).left i-1)]

theorem no_loss (ha : 0 < a) (h : regular a κ 1 L U)
    (hf : TendstoLocallyUniformlyOn (fun n => (u n).fn 1) U atTop univ)
    {C : ℝ} (hb : ∀ᶠ n in atTop, ∀ i, (u n).left i ≤ C) :
    ∃ y : Fin j → ℝ, StrictMono y ∧ ∀ i, 0 < y i ∧ realPart U (y i) = 0 := by
  have hc : ∀ᶠ n in atTop, (u n).left ∈ Icc (0 : Fin j → ℝ) (fun _ => C) :=
    hb.mono fun n hn => ⟨fun i => ((u n).left_pos i).le,hn⟩
  obtain ⟨v,hv,φ,hφ,ht⟩ := isCompact_Icc.tendsto_subseq' hc.frequently
  have hlim := tendsto_pi_nhds.mp ht
  have hd (n) : Differentiable ℂ ((u n).fn 1) := profile_entire _ _ _
  have hz (i) : realPart U (v i) = 0 :=
    tendsto_nhds_unique_of_eventuallyEq (moving_eval hd h.1 hf hφ.tendsto_atTop (hlim i))
      tendsto_const_nhds (Eventually.of_forall fun n => (u (φ n)).left_zero i)
  have hi : Function.Injective v := by
    intro i k hik
    by_contra hne
    have hk := hlim k
    rw [← hik] at hk
    exact h.real_simple ha (sample_real_limit hf) _ (hz i)
      (coalescence hd h.1 hf hφ.tendsto_atTop (hlim i) hk
        (fun n => (u (φ n)).left_injective.ne hne)
        (fun n => ((u (φ n)).left_zero i).trans ((u (φ n)).left_zero k).symm))
  obtain ⟨y,hy,hv'⟩ := sorted_nodes hi
  refine ⟨y,hy,fun i => ?_⟩
  obtain ⟨k,hk⟩ := hv'.subset (mem_range_self i)
  rw [← hk]
  refine ⟨(show 0 ≤ v k from hv.1 k).lt_of_ne ?_,hz k⟩
  intro hk'
  have h₀ := hz k
  simp [realPart,← hk',h.2.1] at h₀

end PolynomialEigenfunctionZeros.Quartic

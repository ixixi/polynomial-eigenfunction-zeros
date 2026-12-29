module

public import PolynomialEigenfunctionZeros.QuarticSturm

/-! The decaying regular solution is specified uniquely by its node count. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros.Quartic
open Filter Topology Set

variable {a κ L M : ℝ} {j m : ℕ} {U V : ℂ → ℂ} {u : ℕ → Sample a j}

def nodes (f : ℝ → ℝ) (j : ℕ) :=
  ∃ y : Fin j → ℝ, StrictMono y ∧ (∀ i, 0 < y i ∧ f (y i) = 0) ∧
    (∀ x > 0, f x = 0 → x ∈ range y)

structure Level (a κ : ℝ) (j : ℕ) (L : ℝ) (U : ℂ → ℂ) : Prop where
  ode : regular a κ 1 L U
  real : realAxis U
  boundary : Tendsto (realPart U) atTop (𝓝 0)
  count : nodes (realPart U) j

theorem nodes.cap {f : ℝ → ℝ} (h : nodes f j) {y : Fin m → ℝ}
    (hy : StrictMono y) (hz : ∀ i, 0 < y i ∧ f (y i) = 0) : m ≤ j := by
  obtain ⟨z,hz',_,hc⟩ := h
  choose k hk using fun i => hc _ (hz i).1 (hz i).2
  have hin : Function.Injective k := fun i j hij => hy.injective
    ((hk i).symm.trans ((congrArg z hij).trans (hk j)))
  simpa using Fintype.card_le_of_injective k hin

theorem StateComparison {f g : ℝ → ℝ} (ha : 0 < a)
    (h : State a κ L f) (k : State a κ M g) (hf : nodes f j) (hg : nodes g m)
    (hL : L < M) : j < m := by
  obtain ⟨y,hy,hy',hc⟩ := hf
  obtain ⟨z,hz,hz'⟩ := h.nodal_comparison k ha hL le_rfl (.inl rfl) hy hy' hc
  exact hg.cap hz hz'

theorem regular.tail_of_decay (h : regular a κ 1 L U) (hr : realAxis U)
    (ht : Tendsto (realPart U) atTop (𝓝 0)) :
    ∀ᶠ x in atTop, realPart U x*deriv (realPart U) x ≤ 0 := by
  let f := realPart U
  have hd : Differentiable ℝ f := realPart_smooth h.1
  have hdd : Differentiable ℝ (deriv f) := by
    unfold f; rw [realPart_deriv h.1]; exact realPart_smooth h.1.deriv
  let g := fun x => x^a*(f x*deriv f x)
  have hderiv : ∀ᶠ x in atTop, DifferentiableAt ℝ g x ∧ 0 ≤ deriv g x := by
    filter_upwards [potential_large κ L,eventually_gt_atTop 0] with x hx hp
    have dg := (Real.hasDerivAt_rpow_const (p := a) (.inl hp.ne')).fun_mul
      ((hd x).hasDerivAt.fun_mul (hdd x).hasDerivAt)
    have heq : 12*(x*deriv (deriv f) x+a*deriv f x) = (potential κ x-L)*f x := by
      simpa only [one_mul] using h.real_equation hr x
    refine ⟨dg.differentiableAt,?_⟩
    unfold g
    rw [dg.deriv,Real.rpow_sub_one hp.ne']
    have hpos : 0 ≤ (potential κ x-L)/(12*x) := div_nonneg (by linarith) (by positivity)
    convert mul_nonneg (Real.rpow_nonneg hp.le a)
      (add_nonneg (sq_nonneg (deriv f x)) (mul_nonneg hpos (sq_nonneg (f x)))) using 1
    field_simp
    linear_combination f x * heq
  obtain ⟨B,hB⟩ := eventually_atTop.1 (hderiv.and (eventually_gt_atTop 0))
  have hm : MonotoneOn g (Ici B) :=
    monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun x hx => (hB x hx).1.1.continuousAt.continuousWithinAt)
      (fun x hx => (hB _ (interior_subset hx)).1.1.differentiableWithinAt)
      (fun x hx => (hB _ (interior_subset hx)).1.2)
  filter_upwards [eventually_ge_atTop B] with x hx
  by_contra! hp
  have hg : 0 < g x := mul_pos (Real.rpow_pos_of_pos (hB _ hx).2 a) hp
  have hm' : MonotoneOn (fun t => f t^2) (Ici x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _) (hd.continuous.pow 2).continuousOn
      (fun t _ => ((hd t).hasDerivAt.pow 2).differentiableAt.differentiableWithinAt)
    intro t ht'
    have ht : x ≤ t := interior_subset ht'
    have hq : 0 < g t := hg.trans_le (hm hx (hx.trans ht) ht)
    have hpos : 0 < f t*deriv f t :=
      pos_of_mul_pos_right hq (Real.rpow_nonneg (hB _ (hx.trans ht)).2.le _)
    erw [((hd t).hasDerivAt.pow 2).deriv]
    norm_num
    linarith
  have hle : f x^2 ≤ (0:ℝ)^2 := ge_of_tendsto (ht.pow 2)
    ((eventually_ge_atTop x).mono fun t hxt => hm' (show x ∈ Ici x from le_rfl) hxt hxt)
  exact (sq_pos_of_ne_zero (left_ne_zero_of_mul hp.ne')).not_ge (by simpa using hle)

theorem Level.state (h : Level a κ j L U) : State a κ L (realPart U) :=
  h.ode.state h.real (h.ode.tail_of_decay h.real h.boundary)

theorem Level.unique (ha : 0 < a) (h : Level a κ j L U) (k : Level a κ j M V) :
    L = M ∧ U = V := by
  rcases lt_trichotomy L M with hl|rfl|hl
  · exact (lt_irrefl _ (StateComparison ha h.state k.state h.count k.count hl)).elim
  · exact ⟨rfl,h.ode.unique k.ode ha⟩
  · exact (lt_irrefl _ (StateComparison ha k.state h.state k.count h.count hl)).elim

theorem Level.ordered (ha : 0 < a) (h : Level a κ j L U) (k : Level a κ m M V) (hl : j < m) :
    L < M := by
  rcases lt_trichotomy L M with hlt|rfl|hlt
  · exact hlt
  · have he := h.ode.unique k.ode ha
    obtain ⟨y,hy,hz,_⟩ := k.count
    rw [← he] at hz
    exact (hl.not_ge (h.count.cap hy hz)).elim
  · exact ((StateComparison ha k.state h.state k.count h.count hlt).not_gt hl).elim

theorem level_of_limit (ha : 0 < a)
    (h₀ : Tendsto (fun n => (u n).h) atTop (𝓝 0))
    (hk : Tendsto (fun n => (u n).κ) atTop (𝓝 κ))
    (h : regular a κ 1 L U)
    (hf : TendstoLocallyUniformlyOn (fun n => (u n).fn 1) U atTop univ) :
    Level a κ j L U := by
  obtain ⟨R,hR⟩ := energy_ceiling ha h₀ hk
  obtain ⟨C,hC⟩ := left_bound ha h₀ hk hR
  have hr := sample_real_limit hf
  refine ⟨h,hr,(h.state hr (sample_tail ha h₀ hk h hf)).decay ha,?_⟩
  obtain ⟨y,hy,hz⟩ := no_loss ha h hf hC
  refine ⟨y,hy,hz,fun x hx hx' => ?_⟩
  by_contra hne
  have hin : Function.Injective (Fin.cons x y : Fin (j+1) → ℝ) := by
    intro i k he
    cases i using Fin.cases <;> cases k using Fin.cases <;> simp at he ⊢
    · exact (hne ⟨_,he.symm⟩).elim
    · exact (hne ⟨_,he⟩).elim
    · exact hy.injective he
  obtain ⟨z,hm,he⟩ := sorted_nodes hin
  apply Nat.not_succ_le_self j
  refine limit_cap ha (fun _ => one_pos) h hf hm (fun i => ?_)
  obtain ⟨k,hk⟩ := he.subset (mem_range_self i)
  rw [← hk]
  cases k using Fin.cases with
  | zero => simpa using And.intro hx hx'
  | succ i => simpa using hz i

end PolynomialEigenfunctionZeros.Quartic

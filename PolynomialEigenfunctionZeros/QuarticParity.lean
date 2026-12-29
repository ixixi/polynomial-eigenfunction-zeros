module

public import PolynomialEigenfunctionZeros.QuarticDecay

/-! Comparison between complementary radial parameters. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros.Quartic
open Filter Topology Set

variable {a d κ L M c l b : ℝ} {f g : ℝ → ℝ}

def cross (a c : ℝ) (f g : ℝ → ℝ) (x : ℝ) :=
  c*(x*deriv f x*g x-x*deriv g x*f x + (a-1)*(f x*g x))

structure Pair (a d κ L M : ℝ) (f g : ℝ → ℝ) : Prop where
  first : State a κ L f
  second : State d κ M g
  pos : 0 < a
  pos' : 0 < d
  sum : a+d = 2
  init : f 0 = 1
  init' : g 0 = 1

theorem Pair.cross_continuous (h : Pair a d κ L M f g) (c : ℝ) :
    Continuous (cross a c f g) := by
  have h1 := h.first.d.continuous
  have h2 := h.first.dd.continuous
  have h3 := h.second.d.continuous
  have h4 := h.second.dd.continuous
  unfold cross
  fun_prop

theorem Pair.cross_limit (h : Pair a d κ L M f g) (c : ℝ) :
    Tendsto (cross a c f g) atTop (𝓝 0) := by
  simpa only [sub_zero,mul_zero,add_zero] using!
    (((h.first.deriv_product h.second h.pos').sub (h.second.deriv_product h.first h.pos)).add
      (((h.first.decay h.pos).mul (h.second.decay h.pos')).const_mul (a-1))).const_mul c

theorem Pair.cross_deriv (h : Pair a d κ L M f g) (c x : ℝ) :
    HasDerivAt (cross a c f g) ((M-L)/12*(c*(f x*g x))) x := by
  have dh := (((((hasDerivAt_id' x).fun_mul (h.first.dd x).hasDerivAt).fun_mul
    (h.second.d x).hasDerivAt).fun_sub
      (((hasDerivAt_id' x).fun_mul (h.second.dd x).hasDerivAt).fun_mul
        (h.first.d x).hasDerivAt)).fun_add
          (((h.first.d x).hasDerivAt.fun_mul (h.second.d x).hasDerivAt).const_mul (a-1))).const_mul c
  convert dh using 1 <;> try rfl
  linear_combination -c*g x/12*h.first.eq x + c*f x/12*h.second.eq x -
    c*deriv g x*f x*h.sum

theorem Pair.ne (h : Pair a d κ L M f g) (ha : a ≠ 1) : L ≠ M := by
  rintro rfl
  have hc : ∀ x, cross a 1 f g x = cross a 1 f g 0 := by
    exact fun y => is_const_of_deriv_eq_zero (fun x => (h.cross_deriv 1 x).differentiableAt)
      (fun x => by rw [(h.cross_deriv 1 x).deriv]; ring) y 0
  have hz := tendsto_nhds_unique (h.cross_limit 1) (tendsto_const_nhds.congr fun x => (hc x).symm)
  simp [cross,h.init,h.init'] at hz
  exact ha (by linarith)

theorem Pair.cross_positive (h : Pair a d κ L M f g) (hL : L < M)
    {x : ℝ} (hp : 0 < c*(f x*g x)) :
    0 < deriv (cross a c f g) x := by
  rw [(h.cross_deriv c x).deriv]
  exact mul_pos (div_pos (sub_pos.mpr hL) (by norm_num)) hp

theorem Pair.cross_left (h : Pair a d κ L M f g)
    (hl : 0 ≤ l) (hl' : (l = 0 ∧ 1 ≤ a) ∨ f l = 0)
    (hp : ∀ᶠ x in 𝓝[>] l, 0 < c*(f x*g x)) : 0 ≤ cross a c f g l := by
  rcases hl' with ⟨rfl,ha⟩|hz
  · have hc : 0 ≤ c*(f 0*g 0) := ge_of_tendsto
      ((continuous_const.mul (h.first.d.continuous.mul h.second.d.continuous)).continuousWithinAt
        (x := 0) (s := Ioi 0)) (hp.mono fun x hx => hx.le)
    simp only [h.init,h.init',mul_one] at hc
    simpa [cross,h.init,h.init'] using mul_nonneg hc (sub_nonneg.mpr ha)
  have hd := ((h.first.d l).hasDerivAt.fun_mul (h.second.d l).hasDerivAt).const_mul c
  have ht := hd.tendsto_slope.mono_left (nhdsGT_le_nhdsNE l)
  have hq : 0 ≤ c*(deriv f l*g l+f l*deriv g l) := by
    apply ge_of_tendsto ht
    filter_upwards [hp,self_mem_nhdsWithin] with x hx hx'
    rw [slope_def_field]
    simp only [hz,zero_mul,mul_zero,sub_zero]
    exact div_nonneg hx.le (sub_nonneg.mpr (le_of_lt hx'))
  rw [hz,zero_mul,add_zero] at hq
  unfold cross
  rw [hz]
  convert mul_nonneg hl hq using 1
  ring

theorem Pair.cross_right (h : Pair a d κ L M f g)
    (hb : 0 ≤ b) (hz : f b = 0) (hp : ∀ᶠ x in 𝓝[<] b, 0 < c*(f x*g x)) :
    cross a c f g b ≤ 0 := by
  have hd := ((h.first.d b).hasDerivAt.fun_mul (h.second.d b).hasDerivAt).const_mul c
  have ht := hd.tendsto_slope.mono_left (nhdsLT_le_nhdsNE b)
  have hq : c*(deriv f b*g b+f b*deriv g b) ≤ 0 := by
    apply le_of_tendsto ht
    filter_upwards [hp,self_mem_nhdsWithin] with x hx hx'
    rw [slope_def_field]
    simp only [hz,zero_mul,mul_zero,sub_zero]
    exact div_nonpos_of_nonneg_of_nonpos hx.le (sub_nonpos.mpr (le_of_lt hx'))
  rw [hz,zero_mul,add_zero] at hq
  unfold cross
  rw [hz]
  convert mul_nonpos_of_nonneg_of_nonpos hb hq using 1
  ring

theorem Pair.between (h : Pair a d κ L M f g) (hL : L < M)
    (hl : 0 ≤ l) (hl' : (l = 0 ∧ 1 ≤ a) ∨ f l = 0) (hb : l < b) (hz : f b = 0)
    (hn : ∀ x ∈ Ioo l b, f x ≠ 0) : ∃ x ∈ Ioo l b, g x = 0 := by
  by_contra! hu
  obtain ⟨c,hc⟩ := positive_product h.first.d.continuous h.second.d.continuous
    isPreconnected_Ioo (nonempty_Ioo.mpr hb) hn hu
  have h₁ := h.cross_left hl hl' (c := c)
    (Eventually.mono (Ioo_mem_nhdsGT hb) hc)
  have h₂ := h.cross_right (hl.trans hb.le) hz (c := c)
    (Eventually.mono (Ioo_mem_nhdsLT hb) hc)
  have hm : StrictMonoOn (cross a c f g) (Icc l b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (h.cross_continuous c).continuousOn
    rw [interior_Icc]
    exact fun x hx => h.cross_positive hL (hc x hx)
  exact (hm (left_mem_Icc.mpr hb.le) (right_mem_Icc.mpr hb.le) hb).not_ge (h₂.trans h₁)

theorem Pair.beyond (h : Pair a d κ L M f g) (hL : L < M)
    (hl : 0 ≤ l) (hl' : (l = 0 ∧ 1 ≤ a) ∨ f l = 0)
    (hn : ∀ x > l, f x ≠ 0) : ∃ x > l, g x = 0 := by
  by_contra! hu
  obtain ⟨c,hc⟩ := positive_product h.first.d.continuous h.second.d.continuous
    isPreconnected_Ioi (nonempty_Ioi (a := l)) hn hu
  have h₁ := h.cross_left hl hl' (c := c) (Eventually.mono self_mem_nhdsWithin hc)
  have hm : StrictMonoOn (cross a c f g) (Ici l) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) (h.cross_continuous c).continuousOn
    rw [interior_Ici]
    exact fun x hx => h.cross_positive hL (hc x hx)
  have hh : l < l+1 := by linarith
  have h₂ := h₁.trans_lt (hm (show l ∈ Ici l from le_rfl) hh.le hh)
  apply h₂.not_ge
  apply ge_of_tendsto (h.cross_limit c)
  exact (eventually_gt_atTop (l+1)).mono fun x hx => (hm hh.le (hh.trans hx).le hx).le

theorem Pair.nodal_comparison (h : Pair a d κ L M f g) (hL : L < M)
    (hl : 0 ≤ l) (hl' : (l = 0 ∧ 1 ≤ a) ∨ f l = 0) {j : ℕ} {y : Fin j → ℝ}
    (hy : StrictMono y) (hy' : ∀ i, l < y i ∧ f (y i) = 0)
    (hall : ∀ x > l, f x = 0 → x ∈ range y) :
    ∃ z : Fin (j+1) → ℝ, StrictMono z ∧ ∀ i, l < z i ∧ g (z i) = 0 := by
  induction j generalizing l with
  | zero =>
    obtain ⟨t,ht,hz⟩ := h.beyond hL hl hl' (fun x hx hz => by
      obtain ⟨i,_⟩ := hall x hx hz
      exact i.elim0)
    exact ⟨fun _ => t,fun i j h => by omega,fun _ => ⟨ht,hz⟩⟩
  | succ n ih =>
    obtain ⟨x,hx,hz⟩ := h.between hL hl hl' (hy' 0).1 (hy' 0).2 (fun t ht hz => by
      obtain ⟨i,hi⟩ := hall t ht.1 hz
      exact ht.2.not_ge (hi ▸ hy.monotone (Fin.zero_le i)))
    obtain ⟨z,hz',he⟩ := ih (l := y 0) (hl.trans (hy' 0).1.le) (.inr (hy' 0).2)
      (y := fun i => y i.succ) (hy.comp Fin.strictMono_succ)
      (fun i => ⟨hy (Fin.succ_pos i),(hy' i.succ).2⟩) (by
        intro t ht hzt
        obtain ⟨i,hi⟩ := hall t ((hy' 0).1.trans ht) hzt
        cases i using Fin.cases with
        | zero => exact (ht.ne hi).elim
        | succ i => exact ⟨i,hi⟩)
    refine ⟨Fin.cons x z,Fin.strictMono_cons.mpr ⟨fun i => hx.2.trans (he i).1,hz'⟩,?_⟩
    intro i
    cases i using Fin.cases with
    | zero => simpa using And.intro hx.1 hz
    | succ i => simpa using And.intro ((hy' 0).1.trans (he i).1) (he i).2


variable {j : ℕ} {U V : ℂ → ℂ}

theorem Level.pair (h : Level a κ j L U) {m : ℕ} (k : Level d κ m M V)
    (ha : 0 < a) (hd : 0 < d) (hs : a+d = 2) :
    Pair a d κ L M (realPart U) (realPart V) :=
  ⟨h.state,k.state,ha,hd,hs,by simp [realPart,h.ode.2.1],by simp [realPart,k.ode.2.1]⟩

theorem complementary_same_rank (h : Level a κ j L U) (k : Level d κ j M V)
    (ha : 0 < a) (hd : 1 < d) (hs : a+d = 2) : L < M := by
  have hp := k.pair h (by linarith) ha (by linarith)
  rcases lt_or_gt_of_ne (hp.ne hd.ne') with hlt|hlt
  · obtain ⟨y,hy,hz,hall⟩ := k.count
    obtain ⟨z,hz',ht⟩ := hp.nodal_comparison hlt le_rfl (.inl ⟨rfl,hd.le⟩) hy hz hall
    exact (Nat.not_succ_le_self j (h.count.cap hz' ht)).elim
  · exact hlt

theorem complementary_next_rank (h : Level a κ (j+1) L U) (k : Level d κ j M V)
    (ha : 0 < a) (hd : 1 < d) (hs : a+d = 2) : M < L := by
  have hp := h.pair k ha (by linarith) hs
  rcases lt_or_gt_of_ne (hp.ne (by linarith)) with hlt|hlt
  · obtain ⟨y,hy,hz,hall⟩ := h.count
    obtain ⟨z,hz',ht⟩ := hp.nodal_comparison hlt (hz 0).1.le (.inr (hz 0).2)
      (j := j) (y := fun i => y i.succ) (hy.comp Fin.strictMono_succ)
      (fun i => ⟨hy (Fin.succ_pos i),(hz i.succ).2⟩) (by
        intro t ht hzt
        obtain ⟨i,hi⟩ := hall t ((hz 0).1.trans ht) hzt
        cases i using Fin.cases with
        | zero => exact (ht.ne hi).elim
        | succ i => exact ⟨i,hi⟩)
    exact (Nat.not_succ_le_self j (k.count.cap hz'
      (fun i => ⟨(hz 0).1.trans (ht i).1,(ht i).2⟩))).elim
  · exact hlt

theorem interlace {N : ℝ} {W : ℂ → ℂ}
    (h : Level (1/2) κ j L U) (k : Level (3/2) κ j M V) (n : Level (1/2) κ (j+1) N W) :
    L < M ∧ M < N :=
  ⟨complementary_same_rank h k (by norm_num) (by norm_num) (by norm_num),
    complementary_next_rank n k (by norm_num) (by norm_num) (by norm_num)⟩

end PolynomialEigenfunctionZeros.Quartic

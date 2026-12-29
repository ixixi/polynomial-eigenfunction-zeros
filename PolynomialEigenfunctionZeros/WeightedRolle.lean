module

public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Polynomial.Basic
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-! Counting positive roots by Rolle's theorem with an exponential weight. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros
open Polynomial Filter Set Topology

def positiveRoots (p : ℝ[X]) : Finset ℝ := p.roots.toFinset.filter (0 < ·)

theorem positiveRoots_mem {p : ℝ[X]} (hp : p ≠ 0) {x : ℝ} :
    x ∈ positiveRoots p ↔ eval x p = 0 ∧ 0 < x := by
  rw [positiveRoots, Finset.mem_filter, Multiset.mem_toFinset, mem_roots hp, IsRoot]

theorem positiveRoots_le (p : ℝ[X]) : (positiveRoots p).card ≤ p.natDegree :=
  (Finset.card_filter_le _ _).trans ((Multiset.toFinset_card_le _).trans p.card_roots')

def weighted (a b : ℝ) (p : ℝ[X]) (x : ℝ) := x^a*Real.exp (-b⁻¹*x)*eval x p

theorem continuous_weighted {a : ℝ} (ha : 0 < a) (b : ℝ) (p : ℝ[X]) :
    Continuous (weighted a b p) :=
  ((Real.continuous_rpow_const ha.le).mul
    (continuous_const.mul continuous_id').rexp).mul p.continuous

theorem weighted_decay (a : ℝ) {b : ℝ} (hb : 0 < b) (p : ℝ[X]) :
    Tendsto (weighted a b p) atTop (𝓝 0) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    change Tendsto (fun x => weighted a b (p+q) x) atTop (𝓝 0)
    simpa only [weighted, eval_add, mul_add, add_zero] using hp.add hq
  | monomial n c =>
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (a+n) b⁻¹
      (inv_pos.mpr hb)).mul_const c
    rw [zero_mul] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [weighted, eval_monomial, Real.rpow_add hx, Real.rpow_natCast]; ring

private theorem tail_rolle {f f' : ℝ → ℝ} {m : ℝ}
    (hf : Continuous f) (hz : f m = 0) (ht : Tendsto f atTop (𝓝 0))
    (hd : ∀ x, m < x → HasDerivAt f (f' x) x)
    (hn : ∃ x, m < x ∧ f x ≠ 0) : ∃ x, m < x ∧ f' x = 0 := by
  obtain ⟨x,hx,hx'⟩ := hn
  have ht' : Tendsto (fun y => (f y)^2) atTop (𝓝 0) := by simpa using ht.pow 2
  obtain ⟨R,hR,hR'⟩ :=
    ((eventually_gt_atTop x).and (ht'.eventually (gt_mem_nhds (sq_pos_of_ne_zero hx')))).exists
  obtain ⟨y,hy,hy'⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc m R).Nonempty from ⟨x,hx.le,hR.le⟩) (hf.pow 2).continuousOn
  have hle : f x ^ 2 ≤ f y ^ 2 := hy' (show x ∈ Icc m R from ⟨hx.le,hR.le⟩)
  have hp := lt_of_lt_of_le (sq_pos_of_ne_zero hx') hle
  have h₁ : m < y := hy.1.lt_of_ne (by intro e; rw [← e,hz] at hp; norm_num at hp)
  have h₂ : y < R := hy.2.lt_of_ne (by intro e; rw [e] at hle; exact hR'.not_ge hle)
  have hmax := hy'.isLocalMax (Icc_mem_nhds h₁ h₂)
  have hh := hmax.hasDerivAt_eq_zero ((hd y h₁).pow 2)
  have hne : f y ≠ 0 := by intro e; rw [e] at hp; norm_num at hp
  exact ⟨y,h₁,by simpa [hne] using hh⟩

theorem weighted_count {p q : ℝ[X]} (hp : p ≠ 0) (hq : q ≠ 0)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (he : ∀ x : ℝ, eval x q = (x-a*b)*eval x p - b*x*eval x (derivative p)) :
    (positiveRoots p).card + 1 ≤ (positiveRoots q).card := by
  let f := weighted a b p
  let g := fun x : ℝ => -(x^(a-1)*Real.exp (-b⁻¹*x)/b)*eval x q
  have hf : Continuous f := continuous_weighted ha _ _
  have hd (x : ℝ) (hx : 0 < x) : HasDerivAt f (g x) x := by
    have h₁ := Real.hasDerivAt_rpow_const (p := a) (Or.inl hx.ne')
    have h₂ := ((hasDerivAt_id' x).const_mul (-b⁻¹)).exp
    convert ((h₁.mul h₂).mul (p.hasDerivAt x)) using 1
    · rfl
    unfold g
    simp only [Pi.mul_apply]
    rw [he, Real.rpow_sub_one hx.ne']
    field_simp
    ring
  have hq' {x : ℝ} (hx : 0 < x) (h : g x = 0) : x ∈ positiveRoots q := by
    apply (positiveRoots_mem hq).mpr
    exact ⟨(mul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr (by positivity)), hx⟩
  let s := insert (0 : ℝ) (positiveRoots p)
  have hs : ∀ x ∈ s, f x = 0 ∧ 0 ≤ x := by
    intro x h
    rcases Finset.mem_insert.mp h with h|h
    · subst x; simp [f, weighted, Real.zero_rpow ha.ne']
    · obtain ⟨hh,hx⟩ := (positiveRoots_mem hp).mp h
      exact ⟨by simp [f,weighted,hh], hx.le⟩
  obtain ⟨m,hm,hmax⟩ := Finset.exists_max_image s id (Finset.insert_nonempty _ _)
  have hmn := (hs m hm).2
  have htail : ∃ x, m < x ∧ f x ≠ 0 := by
    obtain ⟨x,hx,hx'⟩ := ((eventually_gt_atTop m).and (p.eventually_atTop_not_isRoot hp)).exists
    have := hmn.trans_lt hx
    exact ⟨x,hx,mul_ne_zero (by unfold IsRoot at hx'; positivity) hx'⟩
  obtain ⟨u,hu,hgu⟩ := tail_rolle (f' := g) hf (hs m hm).1 (weighted_decay a hb p)
    (fun x hx => hd x (hmn.trans_lt hx)) htail
  let t := (positiveRoots q).filter (· ≤ m)
  have ht : t ⊂ positiveRoots q :=
    ⟨Finset.filter_subset _ _,fun h => hu.not_ge
      (Finset.mem_filter.mp (h (hq' (hmn.trans_lt hu) hgu))).2⟩
  have hl : s.card ≤ (t \ s).card+1 := by
    refine Finset.card_le_sdiff_of_interleaved (fun x hx y hy hxy _ => ?_)
    have hp' (z : ℝ) (hz : z ∈ Ioo x y) : 0 < z := (hs x hx).2.trans_lt hz.1
    obtain ⟨z,hz,hg⟩ := exists_hasDerivAt_eq_zero (f' := g) hxy hf.continuousOn
      ((hs x hx).1.trans (hs y hy).1.symm) (fun z hz => hd z (hp' z hz))
    exact ⟨z, Finset.mem_filter.mpr ⟨hq' (hp' z hz) hg,hz.2.le.trans (hmax y hy)⟩, hz⟩
  have hzero : (0 : ℝ) ∉ positiveRoots p := by simp [positiveRoots]
  have hs' : s.card = (positiveRoots p).card+1 := Finset.card_insert_of_notMem hzero
  have ht' := Finset.card_lt_card ht
  have hl' : (t \ s).card ≤ t.card := Finset.card_le_card Finset.sdiff_subset
  omega

end PolynomialEigenfunctionZeros

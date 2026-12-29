module

public import PolynomialEigenfunctionZeros.QuarticConvergence

/-! Realization of every regular level, independently of a chosen sequence. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros.Quartic
open Polynomial Filter Topology Set

variable {a κ L : ℝ} {j : ℕ} {U : ℂ → ℂ}

theorem realized (ha : 0 < a) (κ : ℝ) (j : ℕ) :
    ∃ u : ℕ → Sample a j,
      Tendsto (fun n => (u n).h) atTop (𝓝 0) ∧ (∀ n, (u n).κ = κ) := by
  have hu : Tendsto (fun n : ℕ => 6+κ*(mesh n)^2) atTop (𝓝 6) := by
    simpa using (((mesh_limit (D := id) tendsto_id).pow 2).const_mul κ).const_add 6
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((hu.eventually_const_lt (by norm_num : (0:ℝ) < 6)).and
    (eventually_gt_atTop j))
  let D := fun n : ℕ => n+N
  have he (n : ℕ) : ∃ t : Sample a j, t.h = mesh (D n) ∧ t.κ = κ := by
    obtain ⟨hb,hj⟩ := hN (D n) (Nat.le_add_left N n)
    have hd : 0 < D n := by omega
    have hp := mesh_pos hd
    have hm : -1 < mass (mesh (D n)) κ := by
      have heq : mass (mesh (D n)) κ = (6+κ*(mesh (D n))^2)/(mesh (D n))^3 := by
        unfold mass; field_simp
      rw [heq]
      exact lt_trans (by norm_num : (-1:ℝ) < 0) (div_pos hb (by positivity))
    obtain ⟨v,_,_,he⟩ := critical_family hd hm ha
    let i : Idx (D n) := ⟨j,by omega⟩
    obtain ⟨p,_,_,hop,hl⟩ := he i
    let E := (v i-center (mesh (D n)) a)*(mesh (D n))^5
    have hμ : center (mesh (D n)) a+E/(mesh (D n))^5 = v i := by
      unfold E
      rw [mul_div_cancel_right₀ _ (by positivity)]
      ring
    have he' : eigen (mesh (D n)) a κ E p := by
      rw [eigen,hμ,(mesh_power hd).1]; exact hop
    obtain ⟨t,_,hh,hκ,_,_⟩ := sample_of_location hp he' hl
    exact ⟨t,hh,hκ⟩
  choose u hh hk using he
  refine ⟨u,?_,hk⟩
  simp only [hh]
  exact mesh_limit (tendsto_atTop_mono (fun n => Nat.le_add_right n N) tendsto_id)

theorem existence (ha : 0 < a) (κ : ℝ) (j : ℕ) : ∃ L U, Level a κ j L U := by
  obtain ⟨u,hh,hk⟩ := realized ha κ j
  obtain ⟨L,U,h,_⟩ := sample_limit (u := u) ha hh
    (show Tendsto (fun n => (u n).κ) atTop (𝓝 κ) from tendsto_const_nhds.congr fun n => (hk n).symm)
  exact ⟨L,U,h⟩

theorem Level.all_real (h : Level a κ j L U) (ha : 0 < a) (z : ℂ) (hz : U z = 0) :
    z.im = 0 := by
  obtain ⟨u,hh,hk⟩ := realized ha κ j
  obtain ⟨M,V,hv,_,hf⟩ := sample_limit (u := u) ha hh
    (show Tendsto (fun n => (u n).κ) atTop (𝓝 κ) from tendsto_const_nhds.congr fun n => (hk n).symm)
  obtain ⟨rfl,rfl⟩ := Level.unique ha h hv
  exact sample_real_zeros h.ode.1 h.ode.2.1 hf z hz

theorem Level.axes (h : Level a κ j L U) (ha : 0 < a) (e : ℕ) (q : ℂ)
    (hq : q^e*U (q^2) = 0) : q.re = 0 ∨ q.im = 0 :=
  quartic_axes (h.all_real ha) e q hq

theorem compact_real_zeros (hd : Differentiable ℂ U) (ho : U 0 = 1) (hr : realAxis U)
    (R : ℝ) : {x : ℝ | x ∈ Icc (-R) R ∧ realPart U x = 0}.Finite := by
  have hu : AnalyticOnNhd ℂ U univ := fun x _ => hd.analyticAt x
  have he : ¬ EqOn U 0 univ := by
    intro h
    have hz := h (mem_univ 0)
    simp [ho] at hz
  have hz := (hu.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ).resolve_left he
  let K := Complex.ofReal '' Icc (-R) R
  have hc : IsCompact K := isCompact_Icc.image Complex.continuous_ofReal
  have hK : {z : ℂ | U z ≠ 0} ∈ codiscreteWithin K :=
    codiscreteWithin_mono (subset_univ K) hz
  have hfin := hc.finite_sdiff_of_mem_codiscreteWithin hK
  apply (hfin.preimage Complex.ofReal_injective.injOn).subset
  rintro x ⟨hx,hx'⟩
  exact ⟨⟨x,hx,rfl⟩,fun h => h (by rw [hr,hx',Complex.ofReal_zero])⟩

theorem Level.classify (ha : 0 < a) (h : regular a κ 1 L U) (hr : realAxis U)
    (hb : Tendsto (realPart U) atTop (𝓝 0)) : ∃ j, Level a κ j L U := by
  have htail := h.tail_of_decay hr hb
  have hsq : ∀ᶠ x in atTop, DifferentiableAt ℝ (fun y => realPart U y^2) x ∧
      deriv (fun y => realPart U y^2) x ≤ 0 := by
    filter_upwards [htail] with x hx
    have hd := ((realPart_smooth h.1) x).hasDerivAt.pow 2
    refine ⟨hd.differentiableAt,?_⟩
    erw [hd.deriv]
    norm_num
    linarith
  obtain ⟨B,hB⟩ := eventual_decrease hsq
  have hs : {x : ℝ | 0 < x ∧ realPart U x = 0}.Finite := by
    apply (compact_real_zeros h.1 h.2.1 hr |B|).subset
    rintro x ⟨hx,hz⟩
    refine ⟨⟨by linarith [abs_nonneg B],?_⟩,hz⟩
    by_contra! hgt
    have h₀ : B < x := (le_abs_self B).trans_lt hgt
    have h' : ∀ᶠ t in 𝓝[>] x, realPart U t = 0 := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have hxt : x < t := ht
      have hle := hB h₀.le (h₀.trans hxt).le hxt.le
      simp [hz] at hle
      exact hle
    have hd := ((realPart_smooth h.1) x).hasDerivAt.tendsto_slope.mono_left (nhdsGT_le_nhdsNE x)
    have hd' : deriv (realPart U) x = 0 := tendsto_nhds_unique_of_eventuallyEq hd
      tendsto_const_nhds (h'.mono fun t ht => by simp [slope_def_field,ht,hz])
    exact h.real_simple ha hr x hz hd'
  let s := hs.toFinset
  let y := s.orderEmbOfFin rfl
  refine ⟨s.card,h,hr,hb,y,y.strictMono,fun i => ?_,fun x hx hz => ?_⟩
  · exact hs.mem_toFinset.mp (s.orderEmbOfFin_mem rfl i)
  · rw [show range ⇑y = ↑s from s.range_orderEmbOfFin rfl]
    exact hs.mem_toFinset.mpr ⟨hx,hz⟩

end PolynomialEigenfunctionZeros.Quartic

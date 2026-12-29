module

public import PolynomialEigenfunctionZeros.Compactification

/-! The cubic equation on compactified subsequential limits. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros
open Filter Topology Set MeasureTheory Polynomial

structure Observation (d : ℕ) (m e : ℝ) (j : Idx d) (τ : ℝ := 0) where
  positive : 0 < d
  values : Idx d → ℝ
  orderedValues : ordered d m e τ values
  poly : ℝ[X]
  equation : op d m e τ poly = C (values j)*poly
  roots : Slots d j.val → ℝ
  simple : Function.Injective roots
  placement : ∀ i, roots i ∈ interval (D := d) i
  factors : poly = ∏ i, (X-C (roots i))

variable {d : ℕ} {a b t₀ : ℝ} {l : Idx d}

theorem observation_exists (hd : 0 < d) (hm : -1 < a) (he : b = 0 ∨ b = 1)
    (ht : 0 < fiveShift d a b t₀) (l : Idx d) :
    Nonempty (Observation d a b l t₀) := by
  obtain ⟨v,hv,hc,h⟩ := extended_spectrum (e := b) (t := t₀) hd hm (by unfold fiveShift at ht; linarith)
  rw [fiveMatrix_specialize he] at hc
  obtain ⟨p,_,_,heq,⟨r,hr,hr',hf⟩,_⟩ := (h l).2.2.exists
  exact ⟨⟨hd,v,⟨hv,hc⟩,p,heq,r,hr,hr',hf⟩⟩

theorem slots_card (l : Idx d) : Fintype.card (Slots d l.val) = d := by
  simp [Slots,Nat.add_sub_of_le (Nat.le_of_lt_succ l.isLt)]

def packed (p : Observation d a b l t₀) : CompactLaw :=
  atoms (fun i => pack (p.roots i)) p.positive (slots_card l)

def zeros (p : Observation d a b l t₀) : ProbabilityMeasure ℝ :=
  atoms (fun i => p.roots i-4) p.positive (slots_card l)

theorem equation_packed (p : Observation d a b l t₀) {x : ℂ} (hx : away x) :
    scaledEquation x ((d:ℝ):ℂ)⁻¹ ((a/(d:ℝ):ℝ):ℂ) ((b/(d:ℝ):ℝ):ℂ)
      (scaledValue p.values l) (transformMoment (packed p) x 1)
      (transformMoment (packed p) x 2) (transformMoment (packed p) x 3) =
        0 - (((t₀/(d:ℝ)^2:ℝ):ℂ)*x*transformMoment (packed p) x 1) := by
  have hr i := interval_positive (p.placement i)
  have h := equation_exact (Nat.cast_pos.mpr p.positive) p.factors hr p.equation hx
  unfold packed scaledValue
  simp only [fun k => compact_moment_atoms hr p.positive (slots_card l) x k]
  push_cast at h ⊢
  exact h

def solves (ρ L : ℝ) (ν : CompactLaw) :=
  ∀ x : ℂ, away x → cubicEquation x ρ L (transform ν x) = 0

variable {D : ℕ → ℕ} {m e τ : ℕ → ℝ} {ρ t : ℝ} {j : ∀ n, Idx (D n)}

theorem reciprocal_growth (g : Growth D m e ρ τ) :
    Tendsto (fun n => (D n:ℝ)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp g.divergent)

theorem parity_small (g : Growth D m e ρ τ) :
    Tendsto (fun n => e n/(D n:ℝ)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (reciprocal_growth g) ?_ ?_
  · intro n
    exact div_nonneg (by rcases g.parity n with h|h <;> simp [h]) (by positivity)
  · intro n
    dsimp only
    rw [← one_div]
    exact div_le_div_of_nonneg_right (by rcases g.parity n with h|h <;> simp [h]) (by positivity)

set_option maxHeartbeats 500000 in
theorem solves_of_limit (g : Growth D m e ρ τ)
    (hj : Tendsto (fun n => site (D n) (j n).val) atTop (𝓝 t))
    (p : ∀ n, Observation (D n) (m n) (e n) (j n) (τ n)) {ν : CompactLaw}
    (hν : Tendsto (fun n => packed (p n)) atTop (𝓝 ν)) :
    solves ρ (quantile ρ t) ν := by
  intro x hx
  have hv := spectral_quantile (v := fun n => (p n).values) g
    (fun n => (p n).orderedValues) hj
  have hc : Continuous (fun z : ℂ × ℂ × ℂ × ℂ × ℂ × ℂ × ℂ =>
      scaledEquation x z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2.1 z.2.2.2.2.2.2) := by
    unfold scaledEquation
    fun_prop
  have ht := transform_tendsto hν hx
  have h := (((Complex.continuous_ofReal.tendsto _).comp (reciprocal_growth g)).prodMk_nhds
    (((Complex.continuous_ofReal.tendsto _).comp g.ratio).prodMk_nhds
    (((Complex.continuous_ofReal.tendsto _).comp (parity_small g)).prodMk_nhds
    (((Complex.continuous_ofReal.tendsto _).comp hv).prodMk_nhds
    ((ht 1).prodMk_nhds ((ht 2).prodMk_nhds (ht 3)))))))
  have hl := (hc.tendsto _).comp h
  simp only [Function.comp_def,Complex.ofReal_zero,Complex.ofReal_inv,equation_limit,
    fun n => equation_packed (p n) hx] at hl
  have hh := ((Complex.continuous_ofReal.tendsto _).comp g.small).mul_const x
  have hu := tendsto_const_nhds (x := (0:ℂ)) |>.sub (hh.mul (ht 1))
  simp only [Function.comp_def,Complex.ofReal_zero,zero_mul,sub_zero] at hu
  exact tendsto_nhds_unique hl hu

end PolynomialEigenfunctionZeros

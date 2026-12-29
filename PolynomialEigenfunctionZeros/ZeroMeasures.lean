module

public import PolynomialEigenfunctionZeros.Residues

/-! Simultaneous limits of one ranked eigenvalue and its zero probability measure. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros
open Filter Topology Set MeasureTheory
open scoped ENNReal

theorem interval_masses {d : ℕ} {a b t₀ : ℝ} {l : Idx d} (p : Observation d a b l t₀) :
    (zeros p : Measure ℝ).real (Ioo (-4) 0) = site d l.val ∧
    (zeros p : Measure ℝ).real (Ioi 0) = 1-site d l.val := by
  have hi (i) : p.roots (.inl i)-4 ∈ Ioo (-4:ℝ) 0 := by
    obtain ⟨h₁,h₂⟩ := (show p.roots (.inl i) ∈ Ioo (0:ℝ) 4 from p.placement (.inl i))
    constructor <;> linarith
  have ho (i) : p.roots (.inr i)-4 ∈ Ioi (0:ℝ) := sub_pos.mpr (p.placement (.inr i))
  have hi' (i) : p.roots (.inl i)-4 ∉ Ioi (0:ℝ) := (hi i).2.not_gt
  have ho' (i) : p.roots (.inr i)-4 ∉ Ioo (-4:ℝ) 0 := fun h => h.2.not_gt (ho i)
  have hsum (s : Set ℝ) :
      (zeros p : Measure ℝ) s = (d:ℝ≥0∞)⁻¹ *
        ((∑ i, s.indicator 1 (p.roots (.inl i)-4)) +
         ∑ i, s.indicator 1 (p.roots (.inr i)-4)) := by
    simp only [zeros,atoms,ProbabilityMeasure.coe_mk,Measure.smul_apply,
      Measure.add_apply,Measure.finsetSum_apply,Measure.dirac_apply,smul_eq_mul,Slots,Fintype.sum_sum_type]
  simp only [measureReal_def,hsum,indicator_of_mem (hi _),indicator_of_mem (ho _),
    indicator_of_notMem (hi' _),indicator_of_notMem (ho' _),Pi.one_apply,Finset.sum_const,
    mul_zero,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,
    add_zero,zero_add,ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_natCast,site]
  rw [Nat.cast_sub (Nat.le_of_lt_succ l.isLt)]
  have hn := p.positive
  constructor <;> field_simp

variable {D : ℕ → ℕ} {m e τ : ℕ → ℝ} {j : ∀ n, Idx (D n)} {ρ t : ℝ}

theorem compact_convergence (g : Growth D m e ρ τ)
    (hj : Tendsto (fun n => site (D n) (j n).val) atTop (𝓝 t))
    (p : ∀ n, Observation (D n) (m n) (e n) (j n) (τ n)) :
    ∃ ν : CompactLaw, solves ρ (quantile ρ t) ν ∧
      Tendsto (fun n => packed (p n)) atTop (𝓝 ν) := by
  let u := fun n => packed (p n)
  have hc (φ : ℕ → ℕ) (hφ : StrictMono φ) :
      ∃ ν : CompactLaw, solves ρ (quantile ρ t) ν ∧
        ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto ((u ∘ φ) ∘ ψ) atTop (𝓝 ν) := by
    obtain ⟨ν,_,ψ,hψ,ht⟩ := isCompact_univ.tendsto_subseq
      (x := u ∘ φ) (fun n => mem_univ _)
    have h := (hφ.comp hψ).tendsto_atTop
    exact ⟨ν,solves_of_limit (j := fun n => j (φ (ψ n))) (growth_subsequence g h)
      (hj.comp h) (fun n => p (φ (ψ n))) ht,ψ,hψ,ht⟩
  obtain ⟨ν,hν,_⟩ := hc id strictMono_id
  refine ⟨ν,hν,tendsto_iff_forall_eventually_mem.mpr ?_⟩
  intro s hs
  by_contra hh
  obtain ⟨φ,hφ,hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp hh)
  obtain ⟨μ,hμ,ψ,_,ht⟩ := hc φ hφ
  rw [compact_unique (ratio_nonnegative g) hμ hν] at ht
  obtain ⟨n,hn⟩ := (ht.eventually (eventually_mem_set.mpr hs)).exists
  exact hbad (ψ n) hn

theorem mass_limit {u : ℕ → RealLaw} {μ : RealLaw} {s : Set ℝ} {x : ℝ}
    (hu : Tendsto u atTop (𝓝 μ)) (hs : (μ : Measure ℝ) (frontier s) = 0)
    (hx : Tendsto (fun n => (u n : Measure ℝ).real s) atTop (𝓝 x)) :
    (μ : Measure ℝ).real s = x :=
  tendsto_nhds_unique ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hu hs)) hx

theorem joint_limit (g : Growth D m e ρ τ)
    (hj : Tendsto (fun n => site (D n) (j n).val) atTop (𝓝 t))
    (p : ∀ n, Observation (D n) (m n) (e n) (j n) (τ n)) :
    ∃ μ : RealLaw, realSolves ρ (quantile ρ t) μ ∧
      (∀ ξ, realSolves ρ (quantile ρ t) ξ → ξ = μ) ∧
      (∀ a : ℝ, (μ : Measure ℝ) {a} = 0) ∧
      (μ : Measure ℝ).real (Ioo (-4) 0) = t ∧
      (μ : Measure ℝ).real (Ioi 0) = 1-t ∧
      Tendsto (fun n => (scaledValue (p n).values (j n),zeros (p n)))
        atTop (𝓝 (quantile ρ t,μ)) := by
  obtain ⟨ν,hν,hp⟩ := compact_convergence g hj p
  have he := release_solves hν
  have hz := atomless (ratio_nonnegative g) he
  have hl : Tendsto (fun n => zeros (p n)) atTop (𝓝 (release ν)) := by
    simpa only [release_packed] using release_tendsto hν hp
  refine ⟨release ν,he,fun _ hh => real_unique (ratio_nonnegative g) hh he,hz,?_,?_,?_⟩
  · apply mass_limit hl
    · rw [frontier_Ioo (by norm_num : (-4:ℝ) < 0)]
      exact measure_union_null (hz (-4)) (hz 0)
    · simp_rw [fun n => (interval_masses (p n)).1]
      exact hj
  · apply mass_limit hl
    · rw [frontier_Ioi]
      exact hz 0
    · simp_rw [fun n => (interval_masses (p n)).2]
      exact tendsto_const_nhds.sub hj
  · exact (spectral_quantile (v := fun n => (p n).values) g
      (fun n => (p n).orderedValues) hj).prodMk_nhds hl

theorem spectral_and_zero_limit (g : Growth D m e ρ τ)
    (hj : Tendsto (fun n => site (D n) (j n).val) atTop (𝓝 t)) :
    Nonempty (∀ n, Observation (D n) (m n) (e n) (j n) (τ n)) ∧
    ∃ μ : RealLaw, realSolves ρ (quantile ρ t) μ ∧
      (∀ ξ, realSolves ρ (quantile ρ t) ξ → ξ = μ) ∧
      (∀ a : ℝ, (μ : Measure ℝ) {a} = 0) ∧
      (μ : Measure ℝ).real (Ioo (-4) 0) = t ∧ (μ : Measure ℝ).real (Ioi 0) = 1-t ∧
      ∀ p : ∀ n, Observation (D n) (m n) (e n) (j n) (τ n),
        Tendsto (fun n => (scaledValue (p n).values (j n),zeros (p n)))
          atTop (𝓝 (quantile ρ t,μ)) := by
  let p := fun n => Classical.choice (observation_exists (g.positive n) (g.mass n)
    (g.parity n) (g.admissible n) (j n))
  obtain ⟨μ,hμ,hu,ha,h₁,h₂,_⟩ := joint_limit g hj p
  refine ⟨⟨p⟩,μ,hμ,hu,ha,h₁,h₂,fun q => ?_⟩
  obtain ⟨ξ,hξ,_,_,_,_,hl⟩ := joint_limit g hj q
  rwa [hu ξ hξ] at hl

end PolynomialEigenfunctionZeros

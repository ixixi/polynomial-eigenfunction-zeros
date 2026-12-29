module

public import PolynomialEigenfunctionZeros.DensitySelection
public import PolynomialEigenfunctionZeros.DensityCuts

/-! The discriminant determines the physical cuts on both sides of four. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros
open Filter Topology Set MeasureTheory
open scoped ENNReal

structure RankedLaw (r t : ℝ) (μ : RealLaw) : Prop where
  nonnegative : 0 ≤ r
  rank : t ∈ Icc (0:ℝ) 1
  equation : realSolves r (quantile r t) μ
  massLeft : (μ : Measure ℝ).real (Ioo (-4) 0) = t
  massRight : (μ : Measure ℝ).real (Ioi 0) = 1-t

variable {μ : RealLaw} {r L t x : ℝ}

theorem ranked_zero_limit {D : ℕ → ℕ} {m e τ : ℕ → ℝ} {j : ∀ n, Idx (D n)}
    (g : Growth D m e r τ) (hj : Tendsto (fun n => site (D n) (j n).val) atTop (𝓝 t)) :
    ∃ ν : RealLaw, RankedLaw r t ν ∧
      ∀ p : ∀ n, Observation (D n) (m n) (e n) (j n) (τ n),
        Tendsto (fun n => (scaledValue (p n).values (j n),zeros (p n)))
          atTop (𝓝 (quantile r t,ν)) := by
  obtain ⟨_,ν,hν,_,_,hl,hu,ht⟩ := spectral_and_zero_limit g hj
  exact ⟨ν,⟨ratio_nonnegative g,rank_fraction hj,hν,hl,hu⟩,ht⟩

theorem cuts_preconnected (hr : 0 ≤ r) (hl : lower r ≤ L) (hu : L ≤ upper r) :
    IsPreconnected (leftCut r L) ∧ IsPreconnected (rightCut r L) := by
  rcases hu.eq_or_lt with h|h
  · subst L
    obtain ⟨a,_,_,_,h₁,h₂⟩ := cuts_upper hr
    rw [h₁,h₂]
    exact ⟨isPreconnected_Ioo,isPreconnected_empty⟩
  by_cases hf : L = 4
  · rw [hf,(cuts_flat hr).1,(cuts_flat hr).2]
    exact ⟨isPreconnected_Ioo,isPreconnected_Ioi⟩
  rcases hl.eq_or_lt with hh|hh
  · have hc : r ≤ 6 := le_of_not_gt fun h' => hf (hh.symm.trans (lower_flat h'.le))
    rw [← hh,lower,ite_eq_left hc,(cuts_cubic hr hc).1,(cuts_cubic hr hc).2]
    exact ⟨isPreconnected_empty,isPreconnected_Ioi⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,h₁,h₂⟩ := cuts_interior hr hh h hf
  rw [h₁,h₂]
  exact ⟨isPreconnected_Ioo,isPreconnected_Ioi⟩

theorem zeroDensity_mem_support (hr : 0 ≤ r) (h : realSolves r L μ)
    (hp : 0 < zeroDensity μ x) : x ∈ (zeroXLaw μ : Measure ℝ).support := by
  have h₁ : x ≠ 0 := by intro he; simp [zeroDensity,he] at hp
  have h₂ : x ≠ 4 := by intro he; simp [zeroDensity,he] at hp
  rw [Measure.mem_support_iff_forall]
  intro U hU
  have hv : {x | ENNReal.ofReal (zeroDensity μ x) ≠ 0} ∈ 𝓝 x := by
    simp only [ENNReal.ofReal_ne_zero_iff]
    exact (zeroDensity_continuous h h₁ h₂).preimage_mem_nhds (lt_mem_nhds hp)
  have hx : x ∈ (volume : Measure ℝ).support := by simp [Measure.support_eq_univ]
  apply pos_iff_ne_zero.mpr
  rw [zeroXLaw_density hr h,ne_eq,withDensity_apply_eq_zero (zeroDensity_measurable h).ennreal_ofReal]
  exact ((Measure.mem_support_iff_forall _).mp hx _ (inter_mem hv hU)).ne'

theorem zeroDensity_positive_ae (hr : 0 ≤ r) (h : realSolves r L μ) :
    ∀ᵐ x ∂(zeroXLaw μ : Measure ℝ), 0 < zeroDensity μ x := by
  rw [zeroXLaw_density hr h,ae_withDensity_iff (zeroDensity_measurable h).ennreal_ofReal]
  exact Eventually.of_forall fun _ => ENNReal.ofReal_ne_zero_iff.mp

theorem zeroDensity_positive_left (hr : 0 ≤ r) (h : realSolves r L μ)
    (hp : 0 < zeroDensity μ x) : 0 < x := by
  have hs : (zeroXLaw μ : Measure ℝ).support ⊆ Ici 0 := by
    apply Measure.support_subset_of_isClosed isClosed_Ici
    rw [zeroXLaw,ProbabilityMeasure.toMeasure_map]
    change ∀ᵐ x ∂_, 0 ≤ x
    rw [ae_map_iff (by fun_prop) measurableSet_Ici]
    exact h.1.mono (fun y hy => show 0 ≤ y+4 by linarith)
  have hx : 0 ≤ x := hs (zeroDensity_mem_support hr h hp)
  exact lt_of_le_of_ne hx fun he => by simp [zeroDensity,← he] at hp

theorem zeroXLaw_masses (h : RankedLaw r t μ) :
    (zeroXLaw μ : Measure ℝ).real (Ioo 0 4) = t ∧
      (zeroXLaw μ : Measure ℝ).real (Ioi 4) = 1-t := by
  have ha : (fun y : ℝ => y+4) ⁻¹' Ioo 0 4 = Ioo (-4) 0 := by
    ext x; simp only [mem_preimage,mem_Ioo]; constructor <;> intro <;> constructor <;> linarith
  have hb : (fun y : ℝ => y+4) ⁻¹' Ioi 4 = Ioi 0 := by
    ext x; simp only [mem_preimage,mem_Ioi]; constructor <;> intro <;> linarith
  rw [zeroXLaw,ProbabilityMeasure.toMeasure_map, measureReal_def, measureReal_def,
    Measure.map_apply (by fun_prop) measurableSet_Ioo, Measure.map_apply (by fun_prop) measurableSet_Ioi,
    ha,hb]
  exact ⟨h.massLeft,h.massRight⟩

theorem zeroDensity_positive_on (h : RankedLaw r t μ) {s : Set ℝ}
    (hs : 0 < (zeroXLaw μ : Measure ℝ).real s) : ∃ x ∈ s, 0 < zeroDensity μ x := by
  by_contra! hn
  have hz : (zeroXLaw μ : Measure ℝ) s = 0 := by
    apply measure_mono_null _ (ae_iff.mp (zeroDensity_positive_ae h.nonnegative h.equation))
    exact fun x hx => (hn x hx).not_gt
  exact hs.ne' ((measureReal_eq_zero_iff (measure_ne_top _ _)).mpr hz)

theorem zeroDensity_iff_cut (h : RankedLaw r t μ) (x : ℝ) :
    0 < zeroDensity μ x ↔ x ∈ leftCut r (quantile r t) ∪ rightCut r (quantile r t) := by
  have hr := h.nonnegative
  have eq := h.equation
  have hb := (quantile_spec hr h.rank).1
  have hc := cuts_preconnected hr hb.1 hb.2
  have hpos (y : ℝ) (hp : 0 < zeroDensity μ y) :
      y ∈ leftCut r (quantile r t) ∪ rightCut r (quantile r t) :=
    (cut_negative (zeroDensity_positive_left hr eq hp)).mp (density_discr_negative eq hp)
  constructor
  · exact hpos x
  rintro (hx|hx)
  · have ht : 0 < t := by
      apply lt_of_le_of_ne h.rank.1
      intro he
      rw [← he,quantile_zero hr] at hx
      by_cases hh : r ≤ 6
      · rw [lower,ite_eq_left hh,(cuts_cubic hr hh).1] at hx
        exact hx
      rw [lower_flat (le_of_not_ge hh),(cuts_flat hr).1] at hx
      exact hh (((flatRoot_below hr).mp (hx.1.trans hx.2)).le)
    obtain ⟨y,hy,hp⟩ := zeroDensity_positive_on h
      (show 0 < (zeroXLaw μ : Measure ℝ).real (Ioo 0 4) by rwa [(zeroXLaw_masses h).1])
    exact density_component eq hc.1
      (fun _ hz => (cut_negative hz.1.1).mpr (Or.inl hz))
      ⟨y,(hpos y hp).resolve_right fun hz => hy.2.not_gt hz.1,hp⟩ x hx
  · have ht : t < 1 := by
      apply lt_of_le_of_ne h.rank.2
      intro he
      obtain ⟨_,_,_,_,_,hu⟩ := cuts_upper hr
      rw [he,quantile_one hr,hu] at hx
      exact hx
    obtain ⟨y,hy,hp⟩ := zeroDensity_positive_on h
      (show 0 < (zeroXLaw μ : Measure ℝ).real (Ioi 4) by
        rw [(zeroXLaw_masses h).2]; exact sub_pos.mpr ht)
    exact density_component eq hc.2
      (fun _ hz => (cut_negative ((show (0:ℝ)<4 by norm_num).trans hz.1)).mpr (Or.inr hz))
      ⟨y,(hpos y hp).resolve_left fun hz => hz.1.2.not_gt hy,hp⟩ x hx

theorem zeroDensity_iff_discr (h : RankedLaw r t μ) (x : ℝ) :
    0 < zeroDensity μ x ↔ 0 < x ∧ zeroDiscriminant r (quantile r t) x < 0 := by
  exact ⟨fun hp => ⟨zeroDensity_positive_left h.nonnegative h.equation hp,
    density_discr_negative h.equation hp⟩,fun hh =>
    (zeroDensity_iff_cut h x).mpr ((cut_negative hh.1).mp hh.2)⟩

theorem zeroXLaw_support (h : RankedLaw r t μ) :
    (zeroXLaw μ : Measure ℝ).support =
      closure (leftCut r (quantile r t) ∪ rightCut r (quantile r t)) := by
  apply Subset.antisymm
  · apply Measure.support_subset_of_isClosed isClosed_closure
    exact (zeroDensity_positive_ae h.nonnegative h.equation).mono fun x hx =>
      subset_closure ((zeroDensity_iff_cut h x).mp hx)
  apply closure_minimal _ Measure.isClosed_support
  exact fun x hx => zeroDensity_mem_support h.nonnegative h.equation
    ((zeroDensity_iff_cut h x).mpr hx)

end PolynomialEigenfunctionZeros

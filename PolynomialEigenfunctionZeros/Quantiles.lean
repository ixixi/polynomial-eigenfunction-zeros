module

public import PolynomialEigenfunctionZeros.Ramp

/-! Spectral ranks in the bulk and at both edges. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros
open Filter Topology Set

def quantile (ρ t : ℝ) : ℝ :=
  if h : 0 ≤ ρ ∧ t ∈ Icc (0:ℝ) 1 then (quantile_unique h.1 h.2).exists.choose else 0

variable {ρ t : ℝ}

theorem quantile_spec (hr : 0 ≤ ρ) (ht : t ∈ Icc (0:ℝ) 1) :
    quantile ρ t ∈ Icc (lower ρ) (upper ρ) ∧ lawCDF ρ (quantile ρ t) = t := by
  rw [quantile,dite_eq_left ⟨hr,ht⟩]
  exact (quantile_unique hr ht).exists.choose_spec

theorem quantile_zero (hr : 0 ≤ ρ) : quantile ρ 0 = lower ρ :=
  (quantile_unique hr (left_mem_Icc.mpr zero_le_one)).unique
    (quantile_spec hr (left_mem_Icc.mpr zero_le_one))
    ⟨left_mem_Icc.mpr (lower_lt_upper hr).le,lawCDF_lower hr⟩

theorem quantile_one (hr : 0 ≤ ρ) : quantile ρ 1 = upper ρ :=
  (quantile_unique hr (right_mem_Icc.mpr zero_le_one)).unique
    (quantile_spec hr (right_mem_Icc.mpr zero_le_one))
    ⟨right_mem_Icc.mpr (lower_lt_upper hr).le,lawCDF_upper hr⟩

variable {D : ℕ → ℕ} {m e τ : ℕ → ℝ} {v : ∀ n, Idx (D n) → ℝ} {j : ∀ n, Idx (D n)}

theorem rank_limit (h : Growth D m e ρ τ)
    (hj : Tendsto (fun n => site (D n) (j n).val) atTop (𝓝 t)) :
    Tendsto (fun n => ((j n).val:ℝ)/((D n:ℝ)+1)) atTop (𝓝 t) := by
  have ht : Tendsto (fun n => (D n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp h.divergent
  have hz : Tendsto (fun n => 1+1/(D n:ℝ)) atTop (𝓝 1) := by
    simpa only [Function.comp_def,one_div,add_zero] using
      (tendsto_inv_atTop_zero.comp ht).const_add 1
  have hl := hj.div hz one_ne_zero
  rw [div_one] at hl
  apply hl.congr'
  refine Eventually.of_forall fun n => ?_
  dsimp only [Pi.div_apply,site]
  have hd := h.positive n
  field_simp

theorem rank_fraction {j : ∀ n, Idx (D n)}
    (hj : Tendsto (fun n => site (D n) (j n).val) atTop (𝓝 t)) :
    t ∈ Icc (0:ℝ) 1 :=
  isClosed_Icc.mem_of_tendsto hj (Eventually.of_forall fun n => site_mem (j n))

theorem spectral_quantile (h : Growth D m e ρ τ)
    (hv : ∀ n, ordered (D n) (m n) (e n) (τ n) (v n))
    (hj : Tendsto (fun n => site (D n) (j n).val) atTop (𝓝 t)) :
    Tendsto (fun n => scaledValue (v n) (j n)) atTop (𝓝 (quantile ρ t)) := by
  have hr := ratio_nonnegative h
  obtain ⟨hx,hx'⟩ := quantile_spec hr (rank_fraction hj)
  have ht := rank_limit h hj
  rw [tendsto_order]
  constructor
  · intro a ha
    by_cases hl : a < lower ρ
    · filter_upwards [no_outliers h hv (sub_pos.mpr hl)] with n hn
      have h' := (hn (j n)).1
      rwa [sub_sub_cancel] at h'
    obtain ⟨b,hab,hb⟩ := exists_between ha
    have hf : lawCDF ρ b < t := (lawCDF_strict hr
      ⟨(le_of_not_gt hl).trans hab.le,hb.le.trans hx.2⟩ hx hb).trans_eq hx'
    have hu := (ramp_sandwich ρ hab).2.trans_lt hf
    filter_upwards [(spectral_weak h hv (ramp_continuous a b)).eventually_lt ht hu]
      with n hn
    exact lt_of_not_ge fun he => hn.not_ge (rank_lower (h.positive n) (hv n).1 hab he)
  · intro b hb
    by_cases hu : upper ρ < b
    · filter_upwards [no_outliers h hv (sub_pos.mpr hu)] with n hn
      have h' := (hn (j n)).2
      rwa [add_sub_cancel] at h'
    obtain ⟨a,ha,hab⟩ := exists_between hb
    have hf : t < lawCDF ρ a := hx'.symm.trans_lt (lawCDF_strict hr hx
      ⟨hx.1.trans ha.le,hab.le.trans (le_of_not_gt hu)⟩ ha)
    have hl := hf.trans_le (ramp_sandwich ρ hab).1
    filter_upwards [ht.eventually_lt (spectral_weak h hv (ramp_continuous a b)) hl]
      with n hn
    exact lt_of_not_ge fun he => hn.not_ge (rank_upper (h.positive n) (hv n).1 hab he)

theorem spectral_edges (h : Growth D m e ρ τ)
    (hv : ∀ n, ordered (D n) (m n) (e n) (τ n) (v n)) :
    Tendsto (fun n => scaledValue (v n) 0) atTop (𝓝 (lower ρ)) ∧
    Tendsto (fun n => scaledValue (v n) (Fin.last (D n))) atTop (𝓝 (upper ρ)) := by
  rw [← quantile_zero (ratio_nonnegative h),← quantile_one (ratio_nonnegative h)]
  constructor
  · exact spectral_quantile (j := fun n => 0) h hv (by simp [site])
  · apply spectral_quantile (j := fun n => Fin.last (D n)) h hv
    have hn n : (D n:ℝ) ≠ 0 := (Nat.cast_pos.mpr (h.positive n)).ne'
    simp [site,hn]

end PolynomialEigenfunctionZeros

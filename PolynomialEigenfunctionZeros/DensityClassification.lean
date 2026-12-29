module

public import PolynomialEigenfunctionZeros.DensitySupport

/-! Support table and the unique rank where the gap closes. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros
open Set MeasureTheory

variable {μ : RealLaw} {r t : ℝ}

theorem quantile_interior (hr : 0 ≤ r) (ht : t ∈ Ioo (0:ℝ) 1) :
    quantile r t ∈ Ioo (lower r) (upper r) := by
  obtain ⟨hb,he⟩ := quantile_spec hr (Ioo_subset_Icc_self ht)
  constructor
  · apply lt_of_le_of_ne hb.1
    intro hh
    rw [← hh,lawCDF_lower hr] at he
    exact ht.1.ne he
  · apply lt_of_le_of_ne hb.2
    intro hh
    rw [hh,lawCDF_upper hr] at he
    exact ht.2.ne' he

theorem flat_quantile (hr : 0 ≤ r) (ht : t ∈ Icc (0:ℝ) 1) :
    quantile r t = 4 ↔ t = lawCDF r 4 := by
  have hU : 4 < upper r := by unfold upper; nlinarith
  have hL : lower r ≤ 4 := by
    rcases lt_or_ge r 6 with h|h
    · exact ((lower_below_four hr).mpr h).le
    exact (lower_flat h).le
  constructor
  · intro h
    rw [← h,(quantile_spec hr ht).2]
  · intro h
    exact (quantile_unique hr ht).unique (quantile_spec hr ht) ⟨⟨hL,hU.le⟩,h.symm⟩

theorem critical_rank_interior (hr : 0 ≤ r) (h : r < 6) :
    lawCDF r 4 ∈ Ioo (0:ℝ) 1 := by
  have hU : 4 < upper r := by unfold upper; nlinarith
  have hL := (lower_below_four hr).mpr h
  have hc : (4:ℝ) ∈ Icc (lower r) (upper r) := ⟨hL.le,hU.le⟩
  constructor
  · rw [← lawCDF_lower hr]
    exact lawCDF_strict hr (left_mem_Icc.mpr (lower_lt_upper hr).le) hc hL
  · rw [← lawCDF_upper hr]
    exact lawCDF_strict hr hc (right_mem_Icc.mpr (lower_lt_upper hr).le) hU

theorem critical_rank_zero (h : 6 ≤ r) : lawCDF r 4 = 0 := by
  rw [← lower_flat h,lawCDF_lower (by linarith : 0 ≤ r)]

theorem support_flat (h : RankedLaw r t μ) (hf : quantile r t = 4) :
    (zeroXLaw μ : Measure ℝ).support = Ici (flatRoot r) := by
  have hr := h.nonnegative
  rw [zeroXLaw_support h,hf,(cuts_flat hr).1,(cuts_flat hr).2,closure_union,closure_Ioi]
  rcases lt_or_ge (flatRoot r) 4 with h|h
  · rw [max_eq_left h.le,closure_Ioo h.ne]
    ext x
    simp only [mem_union,mem_Icc,mem_Ici]
    grind
  rw [max_eq_right h,Ioo_eq_empty_of_le h,closure_empty,empty_union]

theorem support_lower (h : RankedLaw r 0 μ) (hh : r ≤ 6) :
    (zeroXLaw μ : Measure ℝ).support = Ici 4 := by
  have hr := h.nonnegative
  rw [zeroXLaw_support h,quantile_zero hr,lower,ite_eq_left hh,
    (cuts_cubic hr hh).1,(cuts_cubic hr hh).2,empty_union,closure_Ioi]

theorem support_lower_above (h : RankedLaw r 0 μ) (hh : 6 < r) :
    4 < flatRoot r ∧ (zeroXLaw μ : Measure ℝ).support = Ici (flatRoot r) :=
  ⟨(flatRoot_above h.nonnegative).mpr hh,
    support_flat h ((quantile_zero h.nonnegative).trans (lower_flat hh.le))⟩

theorem support_upper (h : RankedLaw r 1 μ) :
    ∃ a : ℝ, 0 ≤ a ∧ a < 4 ∧ edgeQuadratic r (upper r) a = 0 ∧
      (zeroXLaw μ : Measure ℝ).support = Icc a 4 := by
  obtain ⟨a,ha,ha',he,hl,hu⟩ := cuts_upper h.nonnegative
  exact ⟨a,ha,ha',he,by rw [zeroXLaw_support h,quantile_one h.nonnegative,hl,hu,
    union_empty,closure_Ioo ha'.ne]⟩

theorem support_interior (h : RankedLaw r t μ) (ht : t ∈ Ioo (0:ℝ) 1)
    (hf : quantile r t ≠ 4) :
    ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ a < 4 ∧ (b < 4 ↔ quantile r t < 4) ∧ b ≠ 4 ∧
      edgeQuadratic r (quantile r t) a = 0 ∧ edgeQuadratic r (quantile r t) b = 0 ∧
      (zeroXLaw μ : Measure ℝ).support = Icc a (min b 4) ∪ Ici (max b 4) := by
  have hi := quantile_interior h.nonnegative ht
  obtain ⟨a,b,ha,hab,ha',hb,hb',he₁,he₂,h₁,h₂⟩ :=
    cuts_interior h.nonnegative hi.1 hi.2 hf
  exact ⟨a,b,ha,hab,ha',hb,hb',he₁,he₂,by
    rw [zeroXLaw_support h,h₁,h₂,closure_union,closure_Ioo (lt_min hab ha').ne,closure_Ioi]⟩

theorem support_connected (h : RankedLaw r t μ) (ht : t ∈ Ioo (0:ℝ) 1) :
    IsConnected (zeroXLaw μ : Measure ℝ).support ↔ t = lawCDF r 4 := by
  rw [← flat_quantile h.nonnegative h.rank]
  by_cases hf : quantile r t = 4
  · rw [support_flat h hf]
    exact iff_of_true isConnected_Ici hf
  obtain ⟨a,b,_,hab,ha,_,hb,_,_,he⟩ := support_interior h ht hf
  rw [he]
  apply iff_of_false _ hf
  intro hc
  have hs := isPreconnected_iff_ordConnected.mp hc.isPreconnected
  have hu : min b 4 < max b 4 := by rcases hb.lt_or_gt with h|h <;> simp [h.le,h]
  obtain ⟨x,hx,hx'⟩ := exists_between hu
  have h₁ : min b 4 ∈ Icc a (min b 4) ∪ Ici (max b 4) :=
    Or.inl (right_mem_Icc.mpr (lt_min hab ha).le)
  have h₂ : max b 4 ∈ Icc a (min b 4) ∪ Ici (max b 4) := Or.inr le_rfl
  exact (hs.out h₁ h₂ (show x ∈ Icc (min b 4) (max b 4) from ⟨hx.le,hx'.le⟩)).elim
    (fun hh => hx.not_ge hh.2) (fun hh => hx'.not_ge hh)

end PolynomialEigenfunctionZeros

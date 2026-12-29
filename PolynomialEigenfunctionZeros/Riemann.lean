module

public import PolynomialEigenfunctionZeros.Diagonal

/-! A moving-site limit determines the average over all D+1 sites. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros
open Filter Topology Set Matrix

def node (d i : ℕ) := (i:ℝ)/((d:ℝ)+1)

def mean {d : ℕ} (v : Idx d → ℝ) := (∑ i, v i)/((d:ℝ)+1)

theorem node_gap (d i : ℕ) : node d (i+1) - node d i = 1/((d:ℝ)+1) := by
  simp [node, ← sub_div]

theorem node_mono (d i : ℕ) : node d i ≤ node d (i+1) :=
  sub_nonneg.mp (by rw [node_gap]; positivity)

theorem site_in_cell {d : ℕ} (hd : 0 < d) (i : Idx d) :
    site d i.val ∈ Icc (node d i.val) (node d (i.val+1)) := by
  have hi : (i.val:ℝ) ≤ d := Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt)
  unfold site node
  constructor
  · exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  · rw [Nat.cast_add,Nat.cast_one,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith

theorem sum_cells (g : ℝ → ℝ) (hg : Continuous g) (d : ℕ) :
    (∑ i : Idx d, ∫ x in node d i.val..node d (i.val+1), g x) = ∫ x in (0:ℝ)..1, g x := by
  rw [Fin.sum_univ_eq_sum_range (fun i => ∫ x in node d i..node d (i+1), g x),
    intervalIntegral.sum_integral_adjacent_intervals (a := node d) (fun _ _ =>
      hg.intervalIntegrable _ _)]
  have hd : (d:ℝ)+1 ≠ 0 := by positivity
  simp [node,div_self hd]

theorem cell_error {d : ℕ} {v : Idx d → ℝ} {g : ℝ → ℝ} (hg : Continuous g)
    {ε : ℝ} (h : ∀ i, ∀ x ∈ Icc (node d i.val) (node d (i.val+1)), |v i - g x| < ε) :
    |mean v - ∫ x in (0:ℝ)..1, g x| ≤ ε := by
  have hcell (i : Idx d) : |v i / ((d:ℝ)+1) -
      ∫ x in node d i.val..node d (i.val+1), g x| ≤ ε / ((d:ℝ)+1) := by
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := node d i.val) (b := node d (i.val+1)) (f := fun x => v i-g x) (C := ε) (by
        intro x hx
        rw [uIoc_of_le (node_mono _ _)] at hx
        rw [Real.norm_eq_abs]
        exact (h i x ⟨hx.1.le,hx.2⟩).le)
    rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      (hg.intervalIntegrable _ _),intervalIntegral.integral_const,Real.norm_eq_abs,
      smul_eq_mul,node_gap,abs_of_pos (by positivity : 0 < 1/((d:ℝ)+1))] at hh
    simpa only [one_div,one_mul,div_eq_mul_inv,mul_comm (v i)] using hh
  rw [mean,Finset.sum_div,← sum_cells g hg d,← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine (Finset.sum_le_card_nsmul _ _ _ (fun i _ => hcell i)).trans ?_
  simp only [Finset.card_univ,Idx,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  exact le_of_eq (by field_simp)

variable {D : ℕ → ℕ} {m e τ : ℕ → ℝ} {ρ s : ℝ} {i : ∀ n, Idx (D n)}

theorem cell_limit (g : Growth D m e ρ τ)
    (hi : Tendsto (fun n => site (D n) (i n).val) atTop (𝓝 s))
    {x : ℕ → ℝ}
    (hx : ∀ n, x n ∈ Icc (node (D n) (i n).val) (node (D n) ((i n).val+1))) :
    Tendsto x atTop (𝓝 s) := by
  have ht : Tendsto (fun n => (D n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 (tendsto_natCast_atTop_atTop.comp g.divergent)
  have hz : Tendsto (fun n => 1/((D n:ℝ)+1)) atTop (𝓝 0) := by
    simpa only [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa only [sub_zero] using hi.sub hz)
    (by simpa only [add_zero] using hi.add hz) ?_ ?_
  all_goals
    intro n
    have hs := site_in_cell (g.positive n) (i n)
    dsimp only
    linarith only [hs.1,hs.2,(hx n).1,(hx n).2,node_gap (D n) (i n).val]

theorem moving_average (g : Growth D m e ρ τ) {v : ∀ n, Idx (D n) → ℝ} {F : ℝ → ℝ}
    (hF : Continuous F)
    (h : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ i : ∀ n, Idx (D (φ n)),
      ∀ s ∈ Icc (0:ℝ) 1, Tendsto (fun n => site (D (φ n)) (i n).val) atTop (𝓝 s) →
      Tendsto (fun n => v (φ n) (i n)) atTop (𝓝 (F s))) :
    Tendsto (fun n => mean (v n)) atTop (𝓝 (∫ x in (0:ℝ)..1, F x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hb : ∀ᶠ n in atTop, ∀ i : Idx (D n),
      ∀ x ∈ Icc (node (D n) i.val) (node (D n) (i.val+1)), |v n i-F x| < ε/2 := by
    apply compact_sites
    intro φ hφ i s hs hi
    by_contra hh
    obtain ⟨ψ,hψ,hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp hh)
    push Not at hbad
    choose x hx hx' using hbad
    have hl := cell_limit (i := fun n => i (ψ n))
      (growth_subsequence g (hφ.comp hψ).tendsto_atTop) (hi.comp hψ.tendsto_atTop) hx
    have hv := (h φ hφ i s hs hi).comp hψ.tendsto_atTop
    obtain ⟨n,hn⟩ := ((hv.sub ((hF.tendsto s).comp hl)).abs.eventually_lt_const
      (show |F s-F s| < ε/2 by simp; positivity)).exists
    exact (hx' n).not_gt hn
  filter_upwards [hb] with n hn
  rw [Real.dist_eq]
  exact (cell_error hF hn).trans_lt (by linarith)

theorem trace_limit (g : Growth D m e ρ τ) (l : ℕ) :
    Tendsto (fun n => Matrix.trace (scaledJac (D n) (m n) (e n) (τ n) ^ l) / ((D n:ℝ)+1))
      atTop (𝓝 (∫ x in (0:ℝ)..1, siteMoment ρ l x)) := by
  exact moving_average (v := fun n i => (scaledJac (D n) (m n) (e n) (τ n) ^ l) i i)
    g (siteMoment_continuous ρ l) (fun φ hφ i _ _ hi =>
      diagonal_limit (i := i) (growth_subsequence g hφ.tendsto_atTop) hi l)

end PolynomialEigenfunctionZeros

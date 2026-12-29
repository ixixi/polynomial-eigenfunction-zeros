module
public import PolynomialEigenfunctionZeros.Enclosure

/-! From arbitrary degrees (allowing repetitions) to arrays indexed by every positive size. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros
open Filter Topology Function

def fillSizes (D : ℕ → ℕ) (m : ℕ → ℝ) (ρ : ℝ) :=
  Function.extend D m (fun d => ρ*d)

theorem fill_hit {D : ℕ → ℕ} (hd : StrictMono D) (m : ℕ → ℝ) (ρ : ℝ) (n : ℕ) :
    fillSizes D m ρ (D n) = m n := hd.injective.extend_apply _ _ _

theorem fill_gap {D : ℕ → ℕ} {d : ℕ} (hd : ¬ ∃ n, D n = d) (m : ℕ → ℝ) (ρ : ℝ) :
    fillSizes D m ρ d = ρ*d := Function.extend_apply' _ _ _ hd

variable {D : ℕ → ℕ} {m e τ : ℕ → ℝ} {ρ : ℝ}

theorem fill_growth (g : Growth D m e ρ τ) (hd : StrictMono D) :
    Growth Nat.succ (fillSizes D m ρ ∘ Nat.succ) (fillSizes D e 0 ∘ Nat.succ) ρ
      (fillSizes D τ 0 ∘ Nat.succ) := by
  have hr := ratio_nonnegative g
  refine ⟨Nat.succ_pos,strictMono_nat_of_lt_succ (f := Nat.succ) (fun n => by omega)
    |>.tendsto_atTop,?_,?_,?_,?_,?_⟩
  · intro n
    simp only [comp_apply]
    by_cases h : ∃ i, D i = n.succ
    · obtain ⟨i,hi⟩ := h
      rw [← hi,fill_hit hd]
      exact g.mass _
    rw [fill_gap h]
    exact lt_of_lt_of_le (by norm_num : (-1:ℝ) < 0) (by positivity)
  · intro n
    simp only [comp_apply]
    by_cases h : ∃ i, D i = n.succ
    · obtain ⟨i,hi⟩ := h
      rw [← hi,fill_hit hd]
      exact g.parity _
    simp [fill_gap h]
  · intro n
    simp only [comp_apply]
    by_cases h : ∃ i, D i = n.succ
    · obtain ⟨i,hi⟩ := h
      simp only [← hi,fill_hit hd]
      exact g.admissible _
    simp only [fill_gap h,zero_mul,fiveShift]; positivity
  · rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp g.small ε hε)
    filter_upwards [eventually_ge_atTop (D N)] with n hn
    simp only [comp_apply]
    by_cases h : ∃ i, D i = n.succ
    · obtain ⟨i,hi⟩ := h
      rw [← hi,fill_hit hd]
      exact hN i (hd.le_iff_le.mp (by omega))
    simpa [fill_gap h] using hε
  · rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp g.ratio ε hε)
    filter_upwards [eventually_ge_atTop (D N)] with n hn
    simp only [comp_apply]
    by_cases h : ∃ i, D i = n.succ
    · obtain ⟨i,hi⟩ := h
      rw [← hi,fill_hit hd]
      exact hN i (hd.le_iff_le.mp (by omega))
    rw [fill_gap h,mul_div_cancel_right₀ _ (by positivity),dist_self]
    exact hε

theorem array_extraction (g : Growth D m e ρ τ) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ StrictMono (D ∘ φ ∘ ψ) ∧
      Growth Nat.succ
        (fillSizes (D ∘ φ ∘ ψ) (m ∘ φ ∘ ψ) ρ ∘ Nat.succ)
        (fillSizes (D ∘ φ ∘ ψ) (e ∘ φ ∘ ψ) 0 ∘ Nat.succ) ρ
        (fillSizes (D ∘ φ ∘ ψ) (τ ∘ φ ∘ ψ) 0 ∘ Nat.succ) := by
  obtain ⟨ψ,hψ,hs⟩ := strictMono_subseq_of_tendsto_atTop (g.divergent.comp hφ.tendsto_atTop)
  exact ⟨ψ,hψ,hs,fill_growth (growth_subsequence g (hφ.comp hψ).tendsto_atTop) hs⟩

theorem recover_dimensions {Y : Type*} [TopologicalSpace Y] (g : Growth D m e ρ τ)
    (F : ℕ → ℝ → ℝ → ℝ → Y) (y : Y)
    (h : ∀ M E T : ℕ → ℝ, Growth Nat.succ (M ∘ Nat.succ) (E ∘ Nat.succ) ρ (T ∘ Nat.succ) →
      Tendsto (fun n : ℕ => F n.succ (M n.succ) (E n.succ) (T n.succ)) atTop (𝓝 y)) :
    Tendsto (fun n => F (D n) (m n) (e n) (τ n)) atTop (𝓝 y) := by
  intro s hs
  by_contra hn
  obtain ⟨φ,hφ,hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp hn)
  obtain ⟨ψ,hψ,he,hg⟩ := array_extraction g hφ
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((h _ _ _ hg).eventually hs)
  obtain ⟨i,hi⟩ := (he.tendsto_atTop.eventually (eventually_ge_atTop (N+1))).exists
  have hh := hN ((D ∘ φ ∘ ψ) i - 1) (by omega)
  simp only [Nat.succ_eq_add_one,Nat.sub_add_cancel (show 1 ≤ (D ∘ φ ∘ ψ) i by omega),
    fill_hit he] at hh
  exact hbad (ψ i) hh

end PolynomialEigenfunctionZeros

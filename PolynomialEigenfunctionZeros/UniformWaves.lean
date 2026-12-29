module
public import PolynomialEigenfunctionZeros.Waves

/-! The moving base site is independent of the row. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros
open Filter Topology Set

variable {D : ℕ → ℕ} {m e τ : ℕ → ℝ} {ρ s : ℝ} {i : ∀ n, Idx (D n)}

theorem uniform_sites_angles {F : ∀ n, Idx (D n) → ℝ → ℝ}
    (h : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ p : ∀ n, Idx (D (φ n)),
      ∀ u : ℝ, ∀ θ : ℕ → ℝ, Tendsto θ atTop (𝓝 u) →
      Tendsto (fun n => F (φ n) (p n) (θ n)) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ p, ∀ θ ∈ Icc (0:ℝ) Real.pi, |F n p θ| < ε := by
  by_contra hh
  obtain ⟨φ,hφ,hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp hh)
  push Not at hbad
  choose p θ hθ hb using hbad
  obtain ⟨u,_,ψ,hψ,hlim⟩ := isCompact_Icc.tendsto_subseq hθ
  have ht := h (φ ∘ ψ) (hφ.comp hψ) (fun n => p (ψ n)) u (θ ∘ ψ) hlim
  obtain ⟨n,hn⟩ := (ht.abs.eventually_lt_const (by simpa using hε : |(0:ℝ)| < ε)).exists
  exact (hb (ψ n)).not_gt hn

theorem uniform_propagation (g : Growth D m e ρ τ)
    (hi : Tendsto (fun n => site (D n) (i n).val) atTop (𝓝 s))
    (l : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ p, ∀ θ ∈ Icc (0:ℝ) Real.pi,
      |defect (m n) (e n) (τ n) p θ ρ s l (i n)| < ε := by
  apply uniform_sites_angles (D := D) _ hε
  intro φ hφ p u θ hθ
  exact propagation (i := fun n => i (φ n)) (growth_subsequence g hφ.tendsto_atTop)
    (hi.comp hφ.tendsto_atTop) p hθ l

def waveRemainder {d : ℕ} (m e τ : ℝ) (p : Idx d) (θ ρ s : ℝ) (l : ℕ) (i : Idx d) :=
  (symbol ρ s θ)^l * ((diagonalEntry d m e τ i.val-centre ρ s)*Real.cos (phase p θ i) +
    (off d m e τ i.val-link ρ s)*Real.cos (phase p θ i-θ) +
    (off d m e τ (i.val+1)-link ρ s)*Real.cos (phase p θ i+θ))

theorem uniform_remainder (g : Growth D m e ρ τ)
    (hi : Tendsto (fun n => site (D n) (i n).val) atTop (𝓝 s))
    (l : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ p, ∀ θ ∈ Icc (0:ℝ) Real.pi,
      |waveRemainder (m n) (e n) (τ n) p θ ρ s l (i n)| < ε := by
  apply uniform_sites_angles (D := D) _ hε
  intro φ hφ p u θ hθ
  obtain ⟨hb,ha,ha'⟩ := moving_row (k := fun n => (i n).val) g hi
  have hz : Tendsto (fun n => symbol ρ s (θ n)) atTop (𝓝 (symbol ρ s u)) :=
    ((symbol_continuous ρ).tendsto (s,u)).comp (tendsto_const_nhds.prodMk_nhds hθ)
  have h₁ := zero_cos (by simpa only [sub_self,Function.comp_def] using
    (hb.comp hφ.tendsto_atTop).sub_const (centre ρ s) :
    Tendsto (fun n => diagonalEntry (D (φ n)) (m (φ n)) (e (φ n)) (τ (φ n))
      (i (φ n)).val - centre ρ s) atTop (𝓝 0))
    (fun n => phase (p n) (θ n) (i (φ n)))
  have h₂ := zero_cos (by simpa only [sub_self,Function.comp_def] using
    (ha.comp hφ.tendsto_atTop).sub_const (link ρ s) :
    Tendsto (fun n => off (D (φ n)) (m (φ n)) (e (φ n)) (τ (φ n))
      (i (φ n)).val - link ρ s) atTop (𝓝 0))
    (fun n => phase (p n) (θ n) (i (φ n))-θ n)
  have h₃ := zero_cos (by simpa only [sub_self,Function.comp_def] using
    (ha'.comp hφ.tendsto_atTop).sub_const (link ρ s) :
    Tendsto (fun n => off (D (φ n)) (m (φ n)) (e (φ n)) (τ (φ n))
      ((i (φ n)).val+1) - link ρ s) atTop (𝓝 0))
    (fun n => phase (p n) (θ n) (i (φ n))+θ n)
  simpa only [add_zero,mul_zero,waveRemainder] using (hz.pow l).mul ((h₁.add h₂).add h₃)

theorem uniform_diagonals (g : Growth D m e ρ τ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ i : Idx (D n),
      |diagonalEntry (D n) (m n) (e n) (τ n) i.val - centre ρ (site (D n) i.val)| < ε ∧
      |off (D n) (m n) (e n) (τ n) i.val - link ρ (site (D n) i.val)| < ε ∧
      |off (D n) (m n) (e n) (τ n) (i.val+1) - link ρ (site (D n) i.val)| < ε := by
  apply compact_sites
  intro φ hφ k x _ hk
  obtain ⟨hb,ha,ha'⟩ := moving_row (k := fun n => (k n).val)
    (growth_subsequence g hφ.tendsto_atTop) hk
  have hc := ((show Continuous (centre ρ) by unfold centre; fun_prop).tendsto x).comp hk
  have hd := ((show Continuous (link ρ) by unfold link radicand; fun_prop).tendsto x).comp hk
  exact ((hb.sub hc).abs.eventually_lt_const (by simpa using hε)).and
    (((ha.sub hd).abs.eventually_lt_const (by simpa using hε)).and
      ((ha'.sub hd).abs.eventually_lt_const (by simpa using hε)))

end PolynomialEigenfunctionZeros

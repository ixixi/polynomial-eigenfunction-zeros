module

public import PolynomialEigenfunctionZeros.ShiftScaling

/-! Spectral confinement under simultaneous dimension and parameter growth. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros
open Filter Topology Set

structure Growth (D : ℕ → ℕ) (m e : ℕ → ℝ) (ρ : ℝ) (τ : ℕ → ℝ := fun _ => 0) : Prop where
  positive : ∀ n, 0 < D n
  divergent : Tendsto D atTop atTop
  mass : ∀ n, -1 < m n
  parity : ∀ n, e n = 0 ∨ e n = 1
  admissible : ∀ n, 0 < fiveShift (D n) (m n) (e n) (τ n)
  small : Tendsto (fun n => τ n / (D n:ℝ)^2) atTop (𝓝 0)
  ratio : Tendsto (fun n => m n / (D n:ℝ)) atTop (𝓝 ρ)

variable {D : ℕ → ℕ} {m e τ : ℕ → ℝ} {ρ s : ℝ} {k : ℕ → ℕ}

def site (d k : ℕ) := (k:ℝ)/(d:ℝ)

theorem unshifted_growth (hD : ∀ n, 0 < D n) (ht : Tendsto D atTop atTop)
    (hm : ∀ n, 0 ≤ m n) (he : ∀ n, e n = 0 ∨ e n = 1)
    (hr : Tendsto (fun n => m n / (D n:ℝ)) atTop (𝓝 ρ)) :
    Growth D m e ρ := by
  refine ⟨hD,ht,fun n => by linarith [hm n],he,?_,?_,hr⟩
  · intro n
    have := hm n
    have h : 0 ≤ e n := by rcases he n with h|h <;> simp [h]
    unfold fiveShift
    positivity
  · simp

theorem growth_subsequence (g : Growth D m e ρ τ) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    Growth (D ∘ φ) (m ∘ φ) (e ∘ φ) ρ (τ ∘ φ) :=
  ⟨fun n => g.positive (φ n),g.divergent.comp hφ,fun n => g.mass (φ n),
    fun n => g.parity (φ n),fun n => g.admissible (φ n),g.small.comp hφ,g.ratio.comp hφ⟩

theorem ratio_nonnegative (g : Growth D m e ρ τ) : 0 ≤ ρ :=
  by
    have hn : Tendsto (fun n => -(D n:ℝ)⁻¹) atTop (𝓝 0) := by
      simpa only [neg_zero,Function.comp_def] using
        (tendsto_inv_atTop_zero.comp (show Tendsto (fun n => (D n:ℝ)) atTop atTop from
          tendsto_natCast_atTop_atTop.comp g.divergent)).neg
    refine le_of_tendsto_of_tendsto hn g.ratio (Eventually.of_forall fun n => ?_)
    simpa [div_eq_mul_inv] using
      (div_le_div_of_nonneg_right (g.mass n).le (Nat.cast_nonneg (D n) : (0:ℝ) ≤ D n))

theorem site_mem {d : ℕ} (i : Idx d) : site d i.val ∈ Icc (0:ℝ) 1 :=
  ⟨div_nonneg (by positivity) (by positivity), div_le_one_of_le₀
    (Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt)) (by positivity)⟩

theorem moving_row (g : Growth D m e ρ τ)
    (hk : Tendsto (fun n => site (D n) (k n)) atTop (𝓝 s)) :
    Tendsto (fun n => diagonalEntry (D n) (m n) (e n) (τ n) (k n)) atTop (𝓝 (centre ρ s)) ∧
    Tendsto (fun n => off (D n) (m n) (e n) (τ n) (k n)) atTop (𝓝 (link ρ s)) ∧
    Tendsto (fun n => off (D n) (m n) (e n) (τ n) (k n+1)) atTop (𝓝 (link ρ s)) := by
  have hd : ∀ n, (0:ℝ) < D n := fun n => Nat.cast_pos.mpr (g.positive n)
  have ht : Tendsto (fun n => (D n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp g.divergent
  have h₁ := jacobi_shift_limit (k := fun n => (k n:ℝ)) hd ht g.parity g.small g.ratio hk
  have h₂ : Tendsto (fun n => ((k n+1:ℕ):ℝ)/(D n:ℝ)) atTop (𝓝 s) := by
    simpa only [site,Nat.cast_add,Nat.cast_one,add_div,one_div,Function.comp_def,add_zero] using
      hk.add (tendsto_inv_atTop_zero.comp ht)
  exact ⟨h₁.1,h₁.2,(jacobi_shift_limit hd ht g.parity g.small g.ratio h₂).2⟩

theorem compact_sites {P : ∀ n, Idx (D n) → Prop}
    (hp : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ i : ∀ n, Idx (D (φ n)),
      ∀ s ∈ Icc (0:ℝ) 1, Tendsto (fun n => site (D (φ n)) (i n).val) atTop (𝓝 s) →
      ∀ᶠ n in atTop, P (φ n) (i n)) :
    ∀ᶠ n in atTop, ∀ i, P n i := by
  by_contra hh
  obtain ⟨φ,hφ,hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp hh)
  push Not at hbad
  choose i hi using hbad
  obtain ⟨s,hs,ψ,hψ,hlim⟩ := isCompact_Icc.tendsto_subseq (fun n => site_mem (i n))
  obtain ⟨n,hn⟩ := (hp (φ ∘ ψ) (hφ.comp hψ) (fun n => i (ψ n)) s hs hlim).exists
  exact hi (ψ n) hn

theorem row_enclosure (g : Growth D m e ρ τ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ i : Idx (D n),
    lower ρ - ε < diagonalEntry (D n) (m n) (e n) (τ n) i.val -
      (off (D n) (m n) (e n) (τ n) i.val + off (D n) (m n) (e n) (τ n) (i.val+1)) ∧
    diagonalEntry (D n) (m n) (e n) (τ n) i.val +
      (off (D n) (m n) (e n) (τ n) i.val + off (D n) (m n) (e n) (τ n) (i.val+1)) < upper ρ + ε := by
  apply compact_sites
  intro φ hφ i s hs hlim
  obtain ⟨hb,ha,ha'⟩ := moving_row (k := fun n => (i n).val)
    (growth_subsequence g hφ.tendsto_atTop) hlim
  obtain ⟨hl,hu⟩ := band_bounds (ratio_nonnegative g) hs.1 hs.2
  exact ((hb.sub (ha.add ha')).eventually_const_lt (show lower ρ - ε < _ by linarith)).and
    ((hb.add (ha.add ha')).eventually_lt_const (show _ < upper ρ + ε by linarith))

theorem no_outliers (g : Growth D m e ρ τ) {v : ∀ n, Idx (D n) → ℝ}
    (hv : ∀ n, ordered (D n) (m n) (e n) (τ n) (v n)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ j, v n j/(D n:ℝ)^3 ∈ Ioo (lower ρ - ε) (upper ρ + ε) := by
  filter_upwards [row_enclosure g hε] with n hn j
  obtain ⟨i,hi⟩ := row_bound (g.mass n) (g.parity n) (g.admissible n) (hv n) j
  obtain ⟨h₁,h₂⟩ := abs_le.mp hi
  obtain ⟨h₃,h₄⟩ := hn i
  constructor <;> linarith

end PolynomialEigenfunctionZeros

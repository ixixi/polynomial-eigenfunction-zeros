module

public import PolynomialEigenfunctionZeros.BandLaurent
public import PolynomialEigenfunctionZeros.ArrayLimits

/-! Inputs to the finite-band theorem, including endpoints. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros
open Filter Topology Matrix Set

def BandApproximation {D : ℕ → ℕ} (B : ∀ n, Matrix (Idx (D n)) (Idx (D n)) ℝ)
    (b a : ℝ → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ i j : Idx (D n),
    (i.val = j.val → |B n i j - b (site (D n) i.val)| < ε) ∧
    (i.val = j.val+1 → |B n i j - a (site (D n) i.val)| < ε) ∧
    (j.val = i.val+1 → |B n i j - a (site (D n) i.val)| < ε)

variable {D : ℕ → ℕ} {m e τ : ℕ → ℝ} {ρ : ℝ} {v : ∀ n, Idx (D n) → ℝ}

theorem tridiagonal_band_width (d : ℕ) (m e τ : ℝ) (i j : Idx d)
    (h : i.val+1 < j.val ∨ j.val+1 < i.val) : scaledJac d m e τ i j = 0 := by
  rw [scaledJac_cut,jacobiCut,of_apply]
  split_ifs <;> first | omega | rfl

theorem band_approximation (g : Growth D m e ρ τ) :
    BandApproximation (D := D) (fun n => scaledJac (D n) (m n) (e n) (τ n)) (centre ρ) (link ρ) := by
  intro ε hε
  filter_upwards [uniform_diagonals g hε] with n hn i j
  obtain ⟨hb,hl,hr⟩ := hn i
  rw [scaledJac_cut,jacobiCut,of_apply]
  refine ⟨fun h => ?_,fun h => ?_,fun h => ?_⟩
  · rw [ite_eq_left h]; exact hb
  · rw [ite_eq_right (show i.val ≠ j.val by omega),ite_eq_left h]; exact hl
  · rw [ite_eq_right (show i.val ≠ j.val by omega),
      ite_eq_right (show i.val ≠ j.val+1 by omega),ite_eq_left h,h]
    exact hr

theorem band_bounded (g : Growth D m e ρ τ) :
    ∃ C : ℝ, ∀ n, ∀ i j : Idx (D n), |scaledJac (D n) (m n) (e n) (τ n) i j| ≤ C := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (row_enclosure g zero_lt_one)
  let F (p : Σ k : Fin N, Idx (D k.val) × Idx (D k.val)) :=
    |scaledJac (D p.1.val) (m p.1.val) (e p.1.val) (τ p.1.val) p.2.1 p.2.2|
  obtain ⟨K,hK⟩ := (finite_range F).bddAbove
  refine ⟨max K (|upper ρ|+|lower ρ|+2), fun n i j => ?_⟩
  rcases lt_or_ge n N with hn|hn
  · exact le_trans (hK ⟨⟨⟨n,hn⟩,i,j⟩,rfl⟩) (le_max_left _ _)
  apply le_trans _ (le_max_right _ _)
  obtain ⟨hl,hr⟩ := hN n hn i
  have hu := off_nonneg (D n) (m n) (e n) (τ n) i.val
  have hv := off_nonneg (D n) (m n) (e n) (τ n) (i.val+1)
  rw [scaledJac_cut,jacobiCut,of_apply]
  split_ifs with h h h
  · rw [abs_le]; constructor <;> linarith [le_abs_self (upper ρ),neg_le_abs (lower ρ),
      abs_nonneg (upper ρ),abs_nonneg (lower ρ)]
  · rw [abs_of_nonneg hu]
    linarith [le_abs_self (upper ρ),neg_le_abs (lower ρ),abs_nonneg (upper ρ),abs_nonneg (lower ρ)]
  · rw [h,abs_of_nonneg hv]
    linarith [le_abs_self (upper ρ),neg_le_abs (lower ρ),abs_nonneg (upper ρ),abs_nonneg (lower ρ)]
  · rw [abs_zero]; positivity

/-- Shapiro's finite-band theorem, restricted to real three-diagonal arrays
with the same limiting function on the two off-diagonals. -/
def FiniteBandTheorem : Prop :=
  ∀ (B : ∀ n : ℕ, Matrix (Idx n.succ) (Idx n.succ) ℝ) (b a : ℝ → ℝ),
    (∃ C : ℝ, ∀ n i j, |B n i j| ≤ C) →
    (∀ n i j, i.val+1 < j.val ∨ j.val+1 < i.val → B n i j = 0) →
    Continuous b → Continuous a → BandApproximation (D := Nat.succ) B b a →
    ∀ l : ℕ, 1 ≤ l →
      Tendsto (fun n : ℕ => Matrix.trace (B n ^ l) / ((n.succ:ℝ)+1)) atTop
        (𝓝 (∫ s in (0:ℝ)..1,
          ((AddMonoidAlgebra.single 0 (b s) + AddMonoidAlgebra.single 1 (a s) +
            AddMonoidAlgebra.single (-1) (a s) : LaurentPolynomial ℝ) ^ l).coeff 0))

theorem from_finite_band (h : FiniteBandTheorem) (g : Growth D m e ρ τ)
    (hv : ∀ n, ordered (D n) (m n) (e n) (τ n) (v n)) (l : ℕ) :
    Tendsto (fun n => empirical (v n) (fun x => x^l)) atTop (𝓝 (mixture ρ (fun x => x^l))) := by
  cases l with
  | zero => exact moments g hv 0
  | succ l =>
    have ht : Tendsto (fun n => Matrix.trace (scaledJac (D n) (m n) (e n) (τ n) ^ (l+1)) /
        ((D n:ℝ)+1)) atTop (𝓝 (∫ s in (0:ℝ)..1, siteMoment ρ (l+1) s)) := by
      apply recover_dimensions g (fun d m e τ =>
        Matrix.trace (scaledJac d m e τ ^ (l+1)) / ((d:ℝ)+1))
      intro M E T hg
      have ht := h _ _ _ (band_bounded hg) (fun n => tridiagonal_band_width _ _ _ _)
        (by unfold centre; fun_prop) (by unfold link radicand; fun_prop) (band_approximation hg)
        (l+1) (by omega)
      simp_rw [← band_constant]
      exact ht
    simp_rw [fun n => scaled_trace (g.mass n) (g.parity n) (g.admissible n) (hv n) (l+1)] at ht
    exact ht

end PolynomialEigenfunctionZeros

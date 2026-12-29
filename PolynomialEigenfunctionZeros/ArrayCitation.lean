module
public import PolynomialEigenfunctionZeros.ArrayArcsine

/-! The citation is isolated as a general implication. For these matrices
the conclusions are also proved without it, in array_limits. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros
open Filter Topology Set Polynomial

/-- The varying-recurrence theorems at ratio one, with compactly supported tests.
Column n denotes scale n+1 and degree n+2. -/
def VaryingRecurrenceTheorems : Prop :=
  ∀ (b a : ℕ → ℕ → ℝ) (P : ℕ → ℕ → ℝ[X]) (B A : ℝ → ℝ),
  Tendsto (fun n : ℕ => ((n.succ:ℝ)+1)/(n.succ:ℝ)) atTop (𝓝 1) →
  (∀ n k, 0 < k → 0 < a n k) →
  (∀ n, P n 0 = 1 ∧ X = C (a n 1) * P n 1 + C (b n 0) ∧
    ∀ k, X * P n (k+1) = C (a n (k+2)) * P n (k+2) +
      C (b n (k+1)) * P n (k+1) + C (a n (k+1)) * P n k) →
  Continuous B → Continuous A → (∀ s, 0 ≤ A s) →
  (∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → ∀ k : ℕ → ℕ, ∀ s : ℝ,
    Tendsto (fun n => site (φ n).succ (k n)) atTop (𝓝 s) →
      Tendsto (fun n => b (φ n) (k n)) atTop (𝓝 (B s)) ∧
      Tendsto (fun n => a (φ n) (k n)) atTop (𝓝 (A s))) →
  ∀ f : ℝ → ℝ, Continuous f → (∃ c d : ℝ, ∀ x ∉ Icc c d, f x = 0) →
  Tendsto (fun n => zeroMean f (P n (n+2)).roots) atTop
    (𝓝 (∫ s in (0:ℝ)..1, arcsineTest (B s) (A s) f)) ∧
  Tendsto (fun n => leastZero (P n (n+2)).roots) atTop
    (𝓝 (sInf ((fun s => B s - 2*A s) '' Icc (0:ℝ) 1))) ∧
  Tendsto (fun n => greatestZero (P n (n+2)).roots) atTop
    (𝓝 (sSup ((fun s => B s + 2*A s) '' Icc (0:ℝ) 1)))

variable {D : ℕ → ℕ} {m e τ : ℕ → ℝ} {ρ : ℝ} {v : ∀ n, Idx (D n) → ℝ}

theorem from_varying_recurrence (h : VaryingRecurrenceTheorems) (g : Growth D m e ρ τ)
    (hv : ∀ n, ordered (D n) (m n) (e n) (τ n) (v n)) {f : ℝ → ℝ} (hf : Continuous f) :
    Tendsto (fun n => empirical (v n) f) atTop (𝓝 (mixture ρ f)) ∧
    Tendsto (fun n => scaledValue (v n) 0) atTop (𝓝 (lower ρ)) ∧
    Tendsto (fun n => scaledValue (v n) (Fin.last (D n))) atTop (𝓝 (upper ρ)) := by
  have hr := ratio_nonnegative g
  have hc : ArrayConclusion ρ D m e τ (bandCutoff ρ f) := by
    apply array_recover g
    intro M E T hG
    obtain ⟨hn,hp,hb,ha,hq,hl⟩ := array_hypotheses hG
    let B := fun n : ℕ => arrayB ρ n.succ (M n.succ) (E n.succ) (T n.succ)
    let A := fun n : ℕ => arrayA n.succ (M n.succ) (E n.succ) (T n.succ)
    have hh := h B A (fun n => arrayPoly (B n) (A n)) _ _ hn hp
      (fun n => array_recurrence (B n) (hp n)) hb ha hq hl _ (bandCutoff_continuous ρ hf)
      ⟨_,_,bandCutoff_support ρ f⟩
    rw [array_arcsine_mean hr] at hh
    exact hh
  obtain ⟨hz,he⟩ := (array_iff g hv _).mp hc
  refine ⟨?_,he⟩
  have hi := cutoff_integral hr f
  rw [array_mixture,array_mixture] at hi
  rw [hi] at hz
  apply hz.congr'
  filter_upwards [no_outliers g hv (by norm_num : (0:ℝ) < 1)] with n hN
  unfold empirical
  apply congrArg mean
  funext i
  exact bandCutoff_eq _ _ (Ioo_subset_Icc_self (hN i))

end PolynomialEigenfunctionZeros

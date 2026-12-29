module

public import PolynomialEigenfunctionZeros.ArrayLimits
public import PolynomialEigenfunctionZeros.Quantiles

/-! Both sides of the recurrence comparison, with the actual polynomial zeros. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros
open Filter Topology Set Polynomial

def arrayZeros (ρ : ℝ) (D : ℕ) (m e τ : ℝ) :=
  (arrayPoly (arrayB ρ D m e τ) (arrayA D m e τ) (D+1)).roots

def zeroMean (f : ℝ → ℝ) (z : Multiset ℝ) := (z.map f).sum / (z.card : ℝ)

def leastZero (z : Multiset ℝ) := sInf {x | x ∈ z}
def greatestZero (z : Multiset ℝ) := sSup {x | x ∈ z}

theorem array_values {D : ℕ} {m e τ : ℝ} {v : Idx D → ℝ} (ρ : ℝ)
    (hd : 0 < D) (hm : -1 < m) (he : e = 0 ∨ e = 1)
    (ht : 0 < fiveShift D m e τ) (hv : ordered D m e τ v) :
    (∀ f, zeroMean f (arrayZeros ρ D m e τ) = empirical v f) ∧
    leastZero (arrayZeros ρ D m e τ) = scaledValue v 0 ∧
    greatestZero (arrayZeros ρ D m e τ) = scaledValue v (Fin.last D) := by
  unfold arrayZeros
  rw [array_roots ρ hd hm he ht hv]
  have h := (scaled_monotone hd hv.1).monotone
  refine ⟨?_, IsLeast.csInf_eq ?_, IsGreatest.csSup_eq ?_⟩
  · intro f
    simp only [zeroMean,Multiset.map_map,Multiset.card_map,← Finset.card_def,
      Finset.card_univ,Fintype.card_fin,Nat.cast_add,Nat.cast_one,empirical,mean]
    rfl
  · refine ⟨by simp,?_⟩
    intro x hx
    change x ∈ Finset.univ.val.map (scaledValue v) at hx
    obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hx
    exact h (Fin.zero_le i)
  · refine ⟨Multiset.mem_map.mpr ⟨Fin.last D,Finset.mem_univ _,rfl⟩,?_⟩
    intro x hx
    change x ∈ Finset.univ.val.map (scaledValue v) at hx
    obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hx
    exact h (Fin.le_last i)

def arrayMixture (ρ : ℝ) (f : ℝ → ℝ) := ∫ s in (0:ℝ)..1,
  angleMean (fun θ => f (arrayBlim ρ s + 2*arrayAlim ρ s*Real.cos θ))

theorem array_mixture (ρ : ℝ) (f : ℝ → ℝ) : arrayMixture ρ f = mixture ρ f := by
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le zero_le_one] at hx
  simp only [symbol,arrayBlim,arrayAlim,min_eq_left hx.2]

variable {D : ℕ → ℕ} {m e τ : ℕ → ℝ} {ρ : ℝ} {v : ∀ n, Idx (D n) → ℝ}

theorem array_hypotheses (g : Growth D m e ρ τ) :
    Tendsto (fun n => ((D n:ℝ)+1)/(D n:ℝ)) atTop (𝓝 1) ∧
    (∀ n, ∀ k, 0 < k → 0 < arrayA (D n) (m n) (e n) (τ n) k) ∧
    Continuous (arrayBlim ρ) ∧ Continuous (arrayAlim ρ) ∧ (∀ x, 0 ≤ arrayAlim ρ x) ∧
    ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → ∀ k : ℕ → ℕ, ∀ s : ℝ,
      Tendsto (fun n => site (D (φ n)) (k n)) atTop (𝓝 s) →
      Tendsto (fun n => arrayB ρ (D (φ n)) (m (φ n)) (e (φ n)) (τ (φ n)) (k n)) atTop (𝓝 (arrayBlim ρ s)) ∧
      Tendsto (fun n => arrayA (D (φ n)) (m (φ n)) (e (φ n)) (τ (φ n)) (k n)) atTop (𝓝 (arrayAlim ρ s)) := by
  obtain ⟨hb,ha,hp⟩ := array_continuous ρ
  exact ⟨size_ratio g, fun n _ hk => array_positive (g.positive n) (g.mass n) (g.parity n)
    (g.admissible n) hk,hb,ha,hp,fun φ hφ k s hk =>
      array_moving (k := k) (growth_subsequence g hφ) hk⟩

theorem ordered_family (g : Growth D m e ρ τ) :
    ∃ w : ∀ n, Idx (D n) → ℝ, ∀ n, ordered (D n) (m n) (e n) (τ n) (w n) := by
  apply Classical.axiomOfChoice
  intro n
  have h := g.admissible n
  obtain ⟨w,hw,hc,_⟩ := extended_spectrum (e := e n) (t := τ n) (g.positive n) (g.mass n)
    (by unfold fiveShift at h; linarith)
  exact ⟨w, hw, (fiveMatrix_specialize (g.parity n) _ _ _).symm ▸ hc⟩

def ArrayConclusion (ρ : ℝ) (D : ℕ → ℕ) (m e τ : ℕ → ℝ) (f : ℝ → ℝ) :=
  let z n := arrayZeros ρ (D n) (m n) (e n) (τ n)
  Tendsto (fun n => zeroMean f (z n)) atTop (𝓝 (arrayMixture ρ f)) ∧
    Tendsto (fun n => leastZero (z n)) atTop
      (𝓝 (sInf ((fun s => arrayBlim ρ s - 2*arrayAlim ρ s) '' Icc (0:ℝ) 1))) ∧
    Tendsto (fun n => greatestZero (z n)) atTop
      (𝓝 (sSup ((fun s => arrayBlim ρ s + 2*arrayAlim ρ s) '' Icc (0:ℝ) 1)))

theorem array_iff (g : Growth D m e ρ τ) (hv : ∀ n, ordered (D n) (m n) (e n) (τ n) (v n))
    (f : ℝ → ℝ) :
    ArrayConclusion ρ D m e τ f ↔
      Tendsto (fun n => empirical (v n) f) atTop (𝓝 (mixture ρ f)) ∧
      Tendsto (fun n => scaledValue (v n) 0) atTop (𝓝 (lower ρ)) ∧
      Tendsto (fun n => scaledValue (v n) (Fin.last (D n))) atTop (𝓝 (upper ρ)) := by
  have hz n := array_values ρ (g.positive n) (g.mass n) (g.parity n) (g.admissible n) (hv n)
  have he := array_extremes (ratio_nonnegative g)
  simp only [ArrayConclusion,array_mixture,he.1.csInf_eq,he.2.csSup_eq,
    fun n => (hz n).1 f,fun n => (hz n).2.1,fun n => (hz n).2.2]

theorem array_recover (g : Growth D m e ρ τ) (f : ℝ → ℝ)
    (ha : ∀ M E T : ℕ → ℝ, Growth Nat.succ (M ∘ Nat.succ) (E ∘ Nat.succ) ρ (T ∘ Nat.succ) →
      ArrayConclusion ρ Nat.succ (M ∘ Nat.succ) (E ∘ Nat.succ) (T ∘ Nat.succ) f) :
    ArrayConclusion ρ D m e τ f := by
  refine ⟨recover_dimensions g (fun d u v t => zeroMean f (arrayZeros ρ d u v t)) _
    (fun M E T hg => (ha M E T hg).1), ?_, ?_⟩
  · exact recover_dimensions g (fun d u v t => leastZero (arrayZeros ρ d u v t)) _
      (fun M E T hg => (ha M E T hg).2.1)
  · exact recover_dimensions g (fun d u v t => greatestZero (arrayZeros ρ d u v t)) _
      (fun M E T hg => (ha M E T hg).2.2)

theorem array_limits (g : Growth D m e ρ τ) {f : ℝ → ℝ} (hf : Continuous f) :
    ArrayConclusion ρ D m e τ f := by
  apply array_recover g f
  intro M E T hg
  obtain ⟨w,hw⟩ := ordered_family hg
  exact (array_iff hg hw f).mpr ⟨spectral_weak hg hw hf,spectral_edges hg hw⟩

end PolynomialEigenfunctionZeros

module

public import PolynomialEigenfunctionZeros.Enclosure
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Cosine generating functions for nearest-neighbour walks. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros
open Filter Topology Matrix

def symbol (ρ s θ : ℝ) := centre ρ s + 2*link ρ s*Real.cos θ

def phase {d : ℕ} (p : Idx d) (θ : ℝ) (i : Idx d) := ((i.val:ℝ)-p.val)*θ

def wave {d : ℕ} (p : Idx d) (θ : ℝ) (i : Idx d) := Real.cos (phase p θ i)

def defect {d : ℕ} (m e τ : ℝ) (p : Idx d) (θ ρ s : ℝ) (l : ℕ) (i : Idx d) :=
  ((scaledJac d m e τ)^l *ᵥ wave p θ) i - (symbol ρ s θ)^l * wave p θ i

variable {d : ℕ}

theorem left_wave (m e τ : ℝ) (p : Idx d) (θ : ℝ) (i : Idx d) :
    off d m e τ i.val * wave p θ (prev i) =
      off d m e τ i.val * Real.cos (phase p θ i - θ) := by
  by_cases h : i.val = 0
  · simp [off,h,entry_zero]
  have h' : phase p θ (prev i) = phase p θ i - θ := by
    unfold phase prev
    simp only [Nat.cast_sub (show 1 ≤ i.val by omega), Nat.cast_one]
    ring
  rw [wave,h']

theorem right_wave (m e τ : ℝ) (p : Idx d) (θ : ℝ) (i : Idx d) :
    off d m e τ (i.val+1) * wave p θ (nextSite i) =
      off d m e τ (i.val+1) * Real.cos (phase p θ i + θ) := by
  by_cases h : i.val = d
  · simp [off,h,entry_last]
  have h' : phase p θ (nextSite i) = phase p θ i + θ := by
    unfold phase nextSite
    simp only [min_eq_left (by omega : i.val+1 ≤ d),Nat.cast_add,Nat.cast_one]
    ring
  rw [wave,h']

set_option maxHeartbeats 520000 in
theorem defect_step (m e τ : ℝ) (p : Idx d) (θ ρ s : ℝ) (l : ℕ) (i : Idx d) :
    defect m e τ p θ ρ s (l+1) i =
      diagonalEntry d m e τ i.val * defect m e τ p θ ρ s l i +
      off d m e τ i.val * defect m e τ p θ ρ s l (prev i) +
      off d m e τ (i.val+1) * defect m e τ p θ ρ s l (nextSite i) +
      (symbol ρ s θ)^l * ((diagonalEntry d m e τ i.val-centre ρ s)*Real.cos (phase p θ i) +
        (off d m e τ i.val-link ρ s)*Real.cos (phase p θ i-θ) +
        (off d m e τ (i.val+1)-link ρ s)*Real.cos (phase p θ i+θ)) := by
  have h : symbol ρ s θ * wave p θ i = centre ρ s * Real.cos (phase p θ i) +
      link ρ s * Real.cos (phase p θ i-θ) + link ρ s * Real.cos (phase p θ i+θ) := by
    rw [symbol,wave,Real.cos_add,Real.cos_sub]
    ring
  unfold defect
  rw [pow_succ',← Matrix.mulVec_mulVec,scaled_action,pow_succ]
  have h' : wave p θ i = Real.cos (phase p θ i) := rfl
  linear_combination (symbol ρ s θ)^l * (left_wave m e τ p θ i) +
    (symbol ρ s θ)^l * (right_wave m e τ p θ i) -
    (symbol ρ s θ)^l * h + diagonalEntry d m e τ i.val * (symbol ρ s θ)^l * h'

variable {D : ℕ → ℕ} {m e τ θ : ℕ → ℝ} {ρ s : ℝ} {i : ∀ n, Idx (D n)}

theorem adjacent_site (g : Growth D m e ρ τ)
    (hi : Tendsto (fun n => site (D n) (i n).val) atTop (𝓝 s))
    (k : ∀ n, Idx (D n)) (h : ∀ n, (i n).val ≤ (k n).val+1 ∧ (k n).val ≤ (i n).val+1) :
    Tendsto (fun n => site (D n) (k n).val) atTop (𝓝 s) := by
  have ht : Tendsto (fun n => (D n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp g.divergent
  have hz : Tendsto (fun n => (1:ℝ)/(D n:ℝ)) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa only [sub_zero] using hi.sub hz)
    (by simpa only [add_zero] using hi.add hz) ?_ ?_
  · intro n
    dsimp only [site]
    rw [← sub_div]
    exact div_le_div_of_nonneg_right
      (sub_le_iff_le_add.mpr (by exact_mod_cast (h n).1)) (by positivity)
  · intro n
    dsimp only [site]
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast (h n).2) (by positivity)

theorem zero_cos {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) (u : ℕ → ℝ) :
    Tendsto (fun n => a n * Real.cos (u n)) atTop (𝓝 0) := by
  apply squeeze_zero_norm (a := fun n => |a n|)
  · intro n
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  · simpa using ha.abs

theorem symbol_continuous (ρ : ℝ) :
    Continuous (fun x : ℝ × ℝ => symbol ρ x.1 x.2) := by
  unfold symbol centre link radicand
  fun_prop

theorem propagation (g : Growth D m e ρ τ)
    (hi : Tendsto (fun n => site (D n) (i n).val) atTop (𝓝 s))
    (p : ∀ n, Idx (D n)) {u : ℝ} (hθ : Tendsto θ atTop (𝓝 u)) (l : ℕ) :
    Tendsto (fun n => defect (m n) (e n) (τ n) (p n) (θ n) ρ s l (i n)) atTop (𝓝 0) := by
  induction l generalizing i with
  | zero => simp [defect]
  | succ l ih =>
    obtain ⟨hb,ha,ha'⟩ := moving_row (k := fun n => (i n).val) g hi
    have hp := adjacent_site g hi (fun n => prev (i n)) (by intro n; unfold prev; simp; omega)
    have hq := adjacent_site g hi (fun n => nextSite (i n)) (by
      intro n; unfold nextSite; simp; omega)
    have hz : Tendsto (fun n => symbol ρ s (θ n)) atTop (𝓝 (symbol ρ s u)) :=
      ((symbol_continuous ρ).tendsto (s,u)).comp (tendsto_const_nhds.prodMk_nhds hθ)
    have hb' := zero_cos ((by simpa only [sub_self] using hb.sub_const (centre ρ s)) :
      Tendsto (fun n => diagonalEntry (D n) (m n) (e n) (τ n) (i n).val-centre ρ s) atTop (𝓝 0))
      (fun n => phase (p n) (θ n) (i n))
    have hl := zero_cos ((by simpa only [sub_self] using ha.sub_const (link ρ s)) :
      Tendsto (fun n => off (D n) (m n) (e n) (τ n) (i n).val-link ρ s) atTop (𝓝 0))
      (fun n => phase (p n) (θ n) (i n)-θ n)
    have hr := zero_cos ((by simpa only [sub_self] using ha'.sub_const (link ρ s)) :
      Tendsto (fun n => off (D n) (m n) (e n) (τ n) ((i n).val+1)-link ρ s) atTop (𝓝 0))
      (fun n => phase (p n) (θ n) (i n)+θ n)
    simp_rw [defect_step]
    simpa only [mul_zero,add_zero] using
      (((hb.mul (ih hi)).add (ha.mul (ih hp))).add (ha'.mul (ih hq))).add
        ((hz.pow l).mul ((hb'.add hl).add hr))

theorem wave_limit (g : Growth D m e ρ τ)
    (hi : Tendsto (fun n => site (D n) (i n).val) atTop (𝓝 s))
    {u : ℝ} (hθ : Tendsto θ atTop (𝓝 u)) (l : ℕ) :
    Tendsto (fun n => (scaledJac (D n) (m n) (e n) (τ n) ^ l *ᵥ wave (i n) (θ n)) (i n))
      atTop (𝓝 ((symbol ρ s u)^l)) := by
  have hz : Tendsto (fun n => symbol ρ s (θ n)) atTop (𝓝 (symbol ρ s u)) :=
    ((symbol_continuous ρ).tendsto (s,u)).comp (tendsto_const_nhds.prodMk_nhds hθ)
  simpa only [defect,wave,phase,sub_self,zero_mul,Real.cos_zero,mul_one,sub_add_cancel,zero_add]
    using (propagation g hi i hθ l).add (hz.pow l)

end PolynomialEigenfunctionZeros

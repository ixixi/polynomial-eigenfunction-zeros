module

public import PolynomialEigenfunctionZeros.ZeroMeasures

/-! Reparametrization by the single coefficient of the Euler operator. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros
open Polynomial Filter Topology

def effectiveShift (D m e t : ℝ) := t + e*(12*D+4*m+10)

theorem op_effective (D m e t : ℝ) :
    op D m e t = op D m 0 (effectiveShift D m e t) := by
  funext p
  simp only [op,first,effectiveShift,map_add,map_mul,map_zero,C_ofNat]
  ring

theorem fiveShift_effective (D m e t : ℝ) :
    fiveShift D m 0 (effectiveShift D m e t) = fiveShift D m e t := by
  simp [fiveShift,effectiveShift]

variable {D : ℕ → ℕ} {m e τ : ℕ → ℝ} {ρ : ℝ}

theorem effective_growth (hD : ∀ n, 0 < D n) (ht : Tendsto D atTop atTop)
    (hm : ∀ n, -1 < m n) (hr : Tendsto (fun n => m n / (D n:ℝ)) atTop (𝓝 ρ))
    (hadm : ∀ n, 0 < fiveShift (D n) (m n) (e n) (τ n))
    (hs : Tendsto (fun n => effectiveShift (D n) (m n) (e n) (τ n)/(D n:ℝ)^2)
      atTop (𝓝 0)) :
    Growth D m (fun _ => 0) ρ (fun n => effectiveShift (D n) (m n) (e n) (τ n)) :=
  ⟨hD,ht,hm,fun _ => .inl rfl,fun n => by rw [fiveShift_effective]; exact hadm n,hs,hr⟩

theorem effective_small (hD : ∀ n, 0 < D n) (ht : Tendsto D atTop atTop)
    (hr : Tendsto (fun n => m n / (D n:ℝ)) atTop (𝓝 ρ))
    (he : Tendsto (fun n => e n / (D n:ℝ)) atTop (𝓝 0))
    (hs : Tendsto (fun n => τ n / (D n:ℝ)^2) atTop (𝓝 0)) :
    Tendsto (fun n => effectiveShift (D n) (m n) (e n) (τ n)/(D n:ℝ)^2)
      atTop (𝓝 0) := by
  have hd : Tendsto (fun n => (D n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp ht)
  have h := hs.add (he.mul (((tendsto_const_nhds (x := (12:ℝ))).add
    (hr.const_mul 4)).add (hd.const_mul 10)))
  rw [zero_mul,add_zero] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  have : (0:ℝ) < D n := Nat.cast_pos.mpr (hD n)
  unfold effectiveShift
  field_simp

end PolynomialEigenfunctionZeros

module

public import PolynomialEigenfunctionZeros.Riemann

/-! The limiting moments of the ordered spectrum. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros
open Filter Topology Matrix Polynomial

def scaledValue {d : ℕ} (v : Idx d → ℝ) (i : Idx d) := v i/(d:ℝ)^3

theorem factored_roots {d : ℕ} (v : Idx d → ℝ) :
    (∏ i, (X-C (v i))).roots = Finset.univ.val.map v := by
  have h := roots_multiset_prod_X_sub_C (Finset.univ.val.map v)
  rw [Multiset.map_map] at h
  exact h

theorem trace_power {d : ℕ} {A : Matrix (Idx d) (Idx d) ℝ} (h : A.IsHermitian) (l : ℕ) :
    Matrix.trace (A ^ l) = ∑ i, (h.eigenvalues i)^l := by
  conv_lhs => rw [h.spectral_theorem,← map_pow,Unitary.conjStarAlgAut_apply,diagonal_pow]
  rw [Matrix.trace_mul_comm,← Matrix.mul_assoc]
  simp [trace_diagonal]

theorem scaled_trace {d : ℕ} {m e τ : ℝ} {v : Idx d → ℝ}
    (hm : -1 < m) (he : e = 0 ∨ e = 1) (ht : 0 < fiveShift d m e τ) (hv : ordered d m e τ v) (l : ℕ) :
    Matrix.trace (scaledJac d m e τ ^ l) = ∑ i, (scaledValue v i)^l := by
  have h : (sym d m e τ).IsHermitian := jacobi_hermitian d _ _
  have hc : (sym d m e τ).charpoly = ∏ i, (X-C (h.eigenvalues i)) := by simpa using h.charpoly_eq
  have hroots := congrArg roots (hc.symm.trans ((sym_charpoly d hm he ht).symm.trans hv.2))
  rw [factored_roots,factored_roots] at hroots
  have hs : (∑ i, (h.eigenvalues i)^l) = ∑ i, (v i)^l := by
    have hh := congrArg (fun s : Multiset ℝ => (s.map (fun x => x^l)).sum) hroots
    simp only [Multiset.map_map] at hh
    exact hh
  rw [scaledJac,smul_pow,trace_smul,trace_power h,hs,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by unfold scaledValue; ring

def mixture (ρ : ℝ) (f : ℝ → ℝ) :=
  ∫ x in (0:ℝ)..1, angleMean (fun θ => f (symbol ρ x θ))

def empirical {d : ℕ} (v : Idx d → ℝ) (f : ℝ → ℝ) :=
  mean (fun i => f (scaledValue v i))

theorem moments {D : ℕ → ℕ} {m e τ : ℕ → ℝ} {ρ : ℝ} {v : ∀ n, Idx (D n) → ℝ}
    (g : Growth D m e ρ τ) (hv : ∀ n, ordered (D n) (m n) (e n) (τ n) (v n)) (l : ℕ) :
    Tendsto (fun n => empirical (v n) (fun x => x^l)) atTop (𝓝 (mixture ρ (fun x => x^l))) := by
  have h := trace_limit g l
  simp_rw [fun n => scaled_trace (g.mass n) (g.parity n) (g.admissible n) (hv n) l] at h
  exact h

end PolynomialEigenfunctionZeros

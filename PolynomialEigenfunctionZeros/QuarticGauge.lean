module

public import PolynomialEigenfunctionZeros.QuarticDecay

/-! Endpoint condition, inverse-square potential on the open half-line and energy gaps. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros.Quartic
open Filter Topology Set

variable {a κ L : ℝ} {f : ℝ → ℝ}

theorem State.origin_flux (h : State a κ L f) (ha : 0 < a) :
    Tendsto (flux a f) (𝓝[>] 0) (𝓝 0) := by
  have ht := (Real.continuous_rpow_const ha.le).mul h.dd.continuous
  change Tendsto ((fun x : ℝ => x^a) * deriv f) _ _
  simpa [Real.zero_rpow ha.ne'] using (ht.tendsto 0).mono_left
    (nhdsWithin_le_nhds (s := Ioi 0))

def gauge (a : ℝ) (f : ℝ → ℝ) (q : ℝ) := q^(a-1/2)*f (q^2)

theorem State.gauge_equation (h : State a κ L f) {q : ℝ} (hq : 0 < q) :
    -3*deriv (deriv (gauge a f)) q +
      (potential κ (q^2)+3*(a-1/2)*(a-3/2)/q^2)*gauge a f q = L*gauge a f q := by
  let b := a-1/2
  have hd {g : ℝ → ℝ} (hg : Differentiable ℝ g) (x : ℝ) :
      HasDerivAt (fun t => g (t^2)) (deriv g (x^2)*(2*x)) x := by
    convert (hg (x^2)).hasDerivAt.comp x ((hasDerivAt_id' x).pow 2) using 1 <;> simp [Function.comp_def]
  let F := fun x : ℝ => b*x^(b-1)*f (x^2) + x^b*(deriv f (x^2)*(2*x))
  have he : deriv (gauge a f) =ᶠ[𝓝 q] F := by
    filter_upwards [lt_mem_nhds hq] with x hx
    exact ((Real.hasDerivAt_rpow_const (p := b) (Or.inl hx.ne')).fun_mul (hd h.d x)).deriv
  have H := (((Real.hasDerivAt_rpow_const (p := b-1) (Or.inl hq.ne')).const_mul b).fun_mul
      (hd h.d q)).fun_add
    ((Real.hasDerivAt_rpow_const (p := b) (Or.inl hq.ne')).fun_mul
      ((hd h.dd q).fun_mul ((hasDerivAt_id' q).const_mul 2)))
  rw [he.deriv_eq]
  unfold F
  erw [H.deriv]
  rw [Real.rpow_sub_one hq.ne' (b-1),Real.rpow_sub_one hq.ne' b]
  unfold gauge b
  field_simp
  linear_combination -4*q^2*h.eq (q^2)

theorem gap_limit {D : ℕ → ℕ} {μ ν : ℕ → ℝ} {M : ℝ}
    (h : Tendsto (fun n => energy (D n) a (μ n)) atTop (𝓝 L))
    (k : Tendsto (fun n => energy (D n) a (ν n)) atTop (𝓝 M)) :
    Tendsto (fun n => (ν n-μ n)/(D n:ℝ)^(5/3:ℝ)) atTop (𝓝 (M-L)) := by
  refine (k.sub h).congr (fun n => ?_)
  simp only [energy,← sub_div]
  ring

end PolynomialEigenfunctionZeros.Quartic

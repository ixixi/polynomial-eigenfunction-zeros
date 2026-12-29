module

public import PolynomialEigenfunctionZeros.QuarticLevel

/-! Simultaneous convergence at any fixed spectral rank. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros.Quartic
open Polynomial Filter Topology Set

variable {a κ L : ℝ} {j : ℕ} {U : ℂ → ℂ} {u : ℕ → Sample a j}

theorem energy_subsequence (ha : 0 < a)
    (h₀ : Tendsto (fun n => (u n).h) atTop (𝓝 0))
    (hk : Tendsto (fun n => (u n).κ) atTop (𝓝 κ)) :
    ∃ L : ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun n => (u (φ n)).E) atTop (𝓝 L) := by
  obtain ⟨R,hR⟩ := energy_ceiling ha h₀ hk
  have hc : Continuous (fun t : ℝ × ℝ => min 0 (floorCost t.1 a t.2)) := by
    unfold floorCost constantTerm linearTerm; fun_prop
  let b := min 0 (floorCost 0 a κ)
  have ht : Tendsto (fun n => min 0 (floorCost (u n).h a (u n).κ)) atTop (𝓝 b) :=
    (hc.tendsto _).comp (h₀.prodMk_nhds hk)
  have hb : ∀ᶠ n in atTop, (u n).E ∈ Icc (b-1) R := by
    filter_upwards [hR,eventually_safe ha h₀ hk 0,ht.eventually_const_le
      (show b-1 < b by linarith)] with n hn hs hl
    exact ⟨hl.trans (energy_floor (u n).pos hs (u n).equation (u n).factor
      (u n).positive (u n).away),hn⟩
  obtain ⟨L,_,φ,hφ,he⟩ := isCompact_Icc.tendsto_subseq' hb.frequently
  exact ⟨L,φ,hφ,he⟩

theorem level_subsequence (ha : 0 < a)
    (h₀ : Tendsto (fun n => (u n).h) atTop (𝓝 0))
    (hk : Tendsto (fun n => (u n).κ) atTop (𝓝 κ)) :
    ∃ L U, Level a κ j L U ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => (u (φ n)).E) atTop (𝓝 L) ∧
      TendstoLocallyUniformlyOn (fun n => (u (φ n)).fn 1) U atTop univ := by
  obtain ⟨L,φ,hφ,he⟩ := energy_subsequence ha h₀ hk
  obtain ⟨U,ψ,hψ,hf,h⟩ := normal_samples (u := u ∘ φ) (ws := fun _ => 1) (L := L) ha
    (h₀.comp hφ.tendsto_atTop) (hk.comp hφ.tendsto_atTop) tendsto_const_nhds
    (by simpa [Function.comp_def] using he)
  have ht := (hφ.comp hψ).tendsto_atTop
  exact ⟨L,U,level_of_limit (u := u ∘ (φ ∘ ψ)) ha (h₀.comp ht) (hk.comp ht) h hf,
    φ ∘ ψ,hφ.comp hψ,he.comp hψ.tendsto_atTop,hf⟩

theorem sample_limit (ha : 0 < a)
    (h₀ : Tendsto (fun n => (u n).h) atTop (𝓝 0))
    (hk : Tendsto (fun n => (u n).κ) atTop (𝓝 κ)) :
    ∃ L U, Level a κ j L U ∧ Tendsto (fun n => (u n).E) atTop (𝓝 L) ∧
      TendstoLocallyUniformlyOn (fun n => (u n).fn 1) U atTop univ := by
  obtain ⟨L,U,h,_⟩ := level_subsequence ha h₀ hk
  let A : ℕ → C(ℂ,ℂ) := fun n => ⟨(u n).fn 1,(profile_entire _ _ _).continuous⟩
  let V : C(ℂ,ℂ) := ⟨U,h.ode.1.continuous⟩
  have ht : Tendsto (fun n => ((u n).E,A n)) atTop (𝓝 (L,V)) := by
    refine tendsto_iff_forall_eventually_mem.mpr ?_
    intro S hS
    by_contra hh
    obtain ⟨φ,hφ,hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp hh)
    obtain ⟨M,W,h',ψ,_,he,hf⟩ := level_subsequence (u := u ∘ φ) ha
      (h₀.comp hφ.tendsto_atTop) (hk.comp hφ.tendsto_atTop)
    obtain ⟨rfl,rfl⟩ := Level.unique ha h h'
    have hf' : Tendsto (A ∘ φ ∘ ψ) atTop (𝓝 V) :=
      ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mpr (tendstoLocallyUniformlyOn_univ.mp hf)
    obtain ⟨n,hn⟩ := ((he.prodMk_nhds hf').eventually (eventually_mem_set.mpr hS)).exists
    exact hbad (ψ n) hn
  exact ⟨L,U,h,((continuous_fst.tendsto (L,V)).comp ht),(ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp
    (show Tendsto A atTop (𝓝 V) from (continuous_snd.tendsto (L,V)).comp ht)).tendstoLocallyUniformlyOn⟩

def mesh (D : ℕ) := ((D:ℝ)^(1/3:ℝ))⁻¹

def energy (D : ℕ) (a μ : ℝ) := (μ - 4*(D:ℝ)^3 + 12*a*D^2)/(D:ℝ)^(5/3:ℝ)

theorem mesh_pos {D : ℕ} (hD : 0 < D) : 0 < mesh D := by unfold mesh; positivity

theorem mesh_power {D : ℕ} (_hD : 0 < D) :
    1/(mesh D)^3 = (D:ℝ) ∧ (mesh D)^5 = ((D:ℝ)^(5/3:ℝ))⁻¹ := by
  unfold mesh
  have hx : 0 ≤ (D:ℝ) := Nat.cast_nonneg _
  rw [inv_pow,one_div,inv_inv,← Real.rpow_mul_natCast hx,inv_pow,← Real.rpow_mul_natCast hx]
  norm_num

theorem mesh_limit {D : ℕ → ℕ} (hD : Tendsto D atTop atTop) :
    Tendsto (fun n => mesh (D n)) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp
    (tendsto_natCast_atTop_atTop.comp hD))

theorem eigen_at_mesh {D : ℕ} {μ k : ℝ} {p : ℝ[X]} (hD : 0 < D)
    (he : op D (6*D+k*(D:ℝ)^(1/3:ℝ)) (parameter a) (shift a) p = C μ*p) :
    eigen (mesh D) a k (energy D a μ) p := by
  have h₀ := (mesh_pos hD).ne'
  obtain ⟨hd,hp⟩ := mesh_power hD
  have hm : mass (mesh D) k = 6*D+k*(D:ℝ)^(1/3:ℝ) := by
    unfold mass
    rw [show 6/(mesh D)^3 = 6*D by linear_combination 6*hd]
    unfold mesh
    rw [div_inv_eq_mul]
  have hc : center (mesh D) a = 4*(D:ℝ)^3-12*a*D^2 := by
    unfold center
    rw [← hd]
    field_simp
  have ht : center (mesh D) a+energy D a μ/(mesh D)^5 = μ := by
    rw [hc,energy,hp,div_inv_eq_mul,div_mul_cancel₀ _ (by positivity)]
    ring
  rw [eigen,ht,hd,hm]
  exact he

theorem critical_limit {D : ℕ → ℕ} {k μ : ℕ → ℝ} {p : ℕ → ℝ[X]} (ha : 0 < a)
    (hd : ∀ n, 0 < D n) (hD : Tendsto D atTop atTop) (hk : Tendsto k atTop (𝓝 κ))
    (he : ∀ n, op (D n) (6*D n+k n*(D n:ℝ)^(1/3:ℝ)) (parameter a) (shift a) (p n) = C (μ n)*p n)
    (hl : ∀ n, located (D n) j (p n)) :
    ∃ L U, Level a κ j L U ∧
      Tendsto (fun n => energy (D n) a (μ n)) atTop (𝓝 L) ∧
      TendstoLocallyUniformlyOn (fun n => profile (mesh (D n)) 1 (p n)) U atTop univ ∧
      (∀ z, U z = 0 → z.im = 0 ∧ deriv U z ≠ 0) ∧
      (∀ R : ℝ, ∃ x > R, U (-↑x) = 0) := by
  choose u _ hh hκ hE hp using fun n =>
    sample_of_location (mesh_pos (hd n)) (eigen_at_mesh (hd n) (he n)) (hl n)
  obtain ⟨L,U,h,ht,hf⟩ := sample_limit (u := u) ha
    (by simp only [hh]; exact mesh_limit hD) (by simp only [hκ]; exact hk)
  refine ⟨L,U,h,?_,?_,fun z hz => ⟨sample_real_zeros h.ode.1 h.ode.2.1 hf z hz,
    h.ode.simple ha z hz⟩,negative_zeros h.ode h.real⟩
  · simpa only [hE] using ht
  · simpa only [Sample.fn,hh,hp] using hf

end PolynomialEigenfunctionZeros.Quartic

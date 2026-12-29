module

public import PolynomialEigenfunctionZeros.Large

/-! Persistence of separated real roots from pointwise convergence. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros
open Filter Topology Set

variable {ι : Type} [LinearOrder ι] [Fintype ι] {v : ι → ℝ}
variable {α : Type} {l : Filter α}

def factored (v : ι → ℝ) (x : ℝ) := ∏ i, (x - v i)

theorem crossing {x : ℝ} {g : ℝ → ℝ} (hg : Continuous g) (hx : g x ≠ 0) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ((x-r-x)*g (x-r))*((x+r-x)*g (x+r)) < 0 := by
  have h : Continuous (fun r => g (x-r)*g (x+r)) := by fun_prop
  have h' := (h.continuousWithinAt (s := Ioi 0) (x := 0)).eventually
    (lt_mem_nhds (a := (0:ℝ)) (by simpa using mul_self_pos.mpr hx))
  filter_upwards [h',self_mem_nhdsWithin] with r hr hr'
  have hp : 0 < r := hr'
  change 0 < g (x-r)*g (x+r) at hr
  convert neg_neg_of_pos (mul_pos (mul_pos hp hp) hr) using 1
  ring

theorem simple_crossing (hv : StrictMono v) (i : ι) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), factored v (v i-r)*factored v (v i+r) < 0 := by
  let g := fun x : ℝ => ∏ j ∈ Finset.univ.erase i, (x - v j)
  have hn : g (v i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j hj =>
    sub_ne_zero.mpr (hv.injective.ne (Finset.mem_erase.mp hj).1.symm)
  have he (x : ℝ) : factored v x = (x-v i)*g x :=
    (Finset.mul_prod_erase _ (fun j => x-v j) (Finset.mem_univ i)).symm
  simpa only [he] using crossing (g := g) (by unfold g; fun_prop) hn

theorem persists {f : α → ℝ → ℝ} {p : ℝ → ℝ}
    (hc : ∀ n, Continuous (f n)) (ht : ∀ x, Tendsto (fun n => f n x) l (𝓝 (p x)))
    {a b : ℝ} (hab : a ≤ b) (hs : p a*p b < 0) :
    ∀ᶠ n in l, ∃ x ∈ Icc a b, f n x = 0 := by
  filter_upwards [((ht a).mul (ht b)).eventually (gt_mem_nhds hs)] with n hn
  rcases mul_neg_iff.mp hn with h|h
  · exact intermediate_value_Icc' hab (hc n).continuousOn ⟨h.2.le,h.1.le⟩
  · exact intermediate_value_Icc hab (hc n).continuousOn ⟨h.1.le,h.2.le⟩

theorem separated (hv : StrictMono v) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ i j, i < j → v i+r < v j-r := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases h : i < j
  · have h₁ : Continuous (fun r => v i + r) := by fun_prop
    have h₂ : Continuous (fun r => v j - r) := by fun_prop
    filter_upwards [(h₁.continuousWithinAt (s := Ioi 0) (x := 0)).eventually_lt
      (h₂.continuousWithinAt (s := Ioi 0) (x := 0)) (by simpa using hv h)] with r hr _
    exact hr
  · exact Eventually.of_forall fun _ h' => (h h').elim

theorem ordered_limit {w : α → ι → ℝ}
    (hw : ∀ n, StrictMono (w n)) (hv : StrictMono v)
    (ht : ∀ x, Tendsto (fun n => factored (w n) x) l (𝓝 (factored v x))) (i : ι) :
    Tendsto (fun n => w n i) l (𝓝 (v i)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨r,hr,hs,hr',hp⟩ := ((separated hv).and ((eventually_all.mpr
    (simple_crossing hv)).and (((gt_mem_nhds hε : ∀ᶠ r in 𝓝 (0:ℝ), r < ε).filter_mono
      nhdsWithin_le_nhds).and self_mem_nhdsWithin))).exists
  have hrp : 0 < r := hp
  have hroot : ∀ᶠ n in l, ∀ j, ∃ k, w n k ∈ Icc (v j-r) (v j+r) := by
    refine eventually_all.mpr fun j => ?_
    filter_upwards [persists (fun n => (show Continuous (factored (w n)) by
      unfold factored; fun_prop)) ht (by linarith : v j-r ≤ v j+r) (hs j)] with n hn
    obtain ⟨x,hx,h⟩ := hn
    obtain ⟨k,_,hk⟩ := Finset.prod_eq_zero_iff.mp h
    exact ⟨k, (sub_eq_zero.mp hk) ▸ hx⟩
  filter_upwards [hroot] with n hn
  choose k hk using hn
  have hmon : StrictMono k := fun a b h => (hw n).lt_iff_lt.mp
    (((hk a).2.trans_lt (hr a b h)).trans_le (hk b).1)
  rw [hmon.eq_id] at hk
  obtain ⟨h₁,h₂⟩ := hk i
  rw [Real.dist_eq, abs_lt]
  change v i-r ≤ w n i at h₁
  change w n i ≤ v i+r at h₂
  constructor <;> linarith

end PolynomialEigenfunctionZeros

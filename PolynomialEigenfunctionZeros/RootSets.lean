module

public import PolynomialEigenfunctionZeros.Deformation
public import PolynomialEigenfunctionZeros.Consequences

/-! Distinct real roots, factorizations, and persistence in prescribed open sets. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros
open Polynomial Filter Topology Set
variable {ι : Type} [Fintype ι] {v : ι → ℝ} {p : ℝ[X]}

theorem full_factorization (hp : p.Monic) (hd : p.natDegree = Fintype.card ι)
    (hv : Function.Injective v) (hz : ∀ i, eval (v i) p = 0) :
    p = ∏ i, (X-C (v i)) := by
  apply eq_of_monic_of_dvd_of_natDegree_le (monic_prod_X_sub_C v _) hp
  · have hl : Finset.univ.val.map v ≤ p.roots := by
      apply (Multiset.le_iff_subset (Multiset.Nodup.map hv Finset.univ.nodup)).mpr
      intro x hx
      obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hx
      exact (mem_roots hp.ne_zero).mpr (hz i)
    have h := (Multiset.prod_X_sub_C_dvd_iff_le_roots hp.ne_zero _).mpr hl
    rw [Multiset.map_map] at h
    exact h
  · rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C (v i))]
    simp [hd]

theorem enumerate_roots {n : ℕ} (hp : AllSimplePositive p n) :
    ∃ v : Fin n → ℝ, Function.Injective v ∧ (∀ i, 0 < v i) ∧
      ∀ x, eval x p = p.leadingCoeff * factored v x := by
  have hc : p.roots.toFinset.card = n := by
    rw [Multiset.toFinset_card_of_nodup hp.2.2.2.1,
      ← hp.2.2.1.natDegree_eq_card_roots, hp.2.1]
  let e := (Finset.equivFinOfCardEq hc).symm
  refine ⟨fun i => e i, Subtype.val_injective.comp e.injective, fun i =>
    hp.2.2.2.2 _ (Multiset.mem_toFinset.mp (e i).2), fun x => ?_⟩
  rw [hp.2.2.1.eval_eq_prod_roots]
  congr 1
  unfold factored
  rw [e.prod_comp (fun y => x-y.val), Finset.univ_eq_attach, Finset.prod_attach _ (fun y => x-y)]
  change _ = (p.roots.toFinset.val.map (fun y => x-y)).prod
  rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hp.2.2.2.1]

private theorem isolate (hv : Function.Injective v) {U : ι → Set ℝ}
    (hu : ∀ i, U i ∈ 𝓝 (v i)) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), (∀ i, Icc (v i-r) (v i+r) ⊆ U i) ∧
      ∀ i j, i ≠ j → 2*r < |v i-v j| := by
  refine Eventually.and (eventually_all.mpr fun i => ?_) (eventually_all.mpr fun i =>
    eventually_all.mpr fun j => ?_)
  · obtain ⟨ε,hε,h⟩ := Metric.mem_nhds_iff.mp (hu i)
    filter_upwards [(gt_mem_nhds hε : ∀ᶠ r in 𝓝 (0:ℝ), r < ε).filter_mono
      nhdsWithin_le_nhds] with r hr x hx
    apply h
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith [hx.1,hx.2]
  · by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => (h hij).elim
    have h : 0 < |v i-v j|/2 := by
      have := abs_pos.mpr (sub_ne_zero.mpr (hv.ne hij))
      positivity
    filter_upwards [(gt_mem_nhds h : ∀ᶠ r in 𝓝 (0:ℝ), r < _).filter_mono
      nhdsWithin_le_nhds] with r hr _
    linarith

theorem lift_roots {α : Type} {l : Filter α} {f : α → ℝ → ℝ} {c : ℝ}
    (hc : ∀ n, Continuous (f n)) (h : c ≠ 0) (hv : Function.Injective v)
    (ht : ∀ x, Tendsto (fun n => f n x) l (𝓝 (c*factored v x)))
    {U : ι → Set ℝ} (hu : ∀ i, U i ∈ 𝓝 (v i)) :
    ∀ᶠ n in l, ∃ w : ι → ℝ, Function.Injective w ∧ ∀ i, w i ∈ U i ∧ f n (w i) = 0 := by
  classical
  have hs (i : ι) : ∀ᶠ r in 𝓝[>] (0:ℝ),
      c*factored v (v i-r)*(c*factored v (v i+r)) < 0 := by
    let g := fun x : ℝ => c*∏ j ∈ Finset.univ.erase i, (x - v j)
    have hn : g (v i) ≠ 0 := mul_ne_zero h <| Finset.prod_ne_zero_iff.mpr fun j hj =>
      sub_ne_zero.mpr (hv.ne (Finset.mem_erase.mp hj).1.symm)
    have he (x : ℝ) : c*factored v x = (x-v i)*g x := by
      rw [factored, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      unfold g
      ring
    simpa only [he] using crossing (g := g) (by unfold g; fun_prop) hn
  obtain ⟨r,⟨hr,hsep⟩,hs',hp⟩ :=
    ((isolate hv hu).and ((eventually_all.mpr hs).and self_mem_nhdsWithin)).exists
  have hrp : 0 < r := hp
  filter_upwards [eventually_all.mpr (fun i => persists hc ht
    (show v i-r ≤ v i+r by linarith) (hs' i))] with n hn
  choose w hw using hn
  refine ⟨w, ?_, fun i => ⟨hr i (hw i).1, (hw i).2⟩⟩
  intro i j he
  by_contra hne
  have hs := hsep i j hne
  apply hs.not_ge
  rw [abs_le]
  constructor <;> linarith [(hw i).1.1,(hw i).1.2,(hw j).1.1,(hw j).1.2]

end PolynomialEigenfunctionZeros

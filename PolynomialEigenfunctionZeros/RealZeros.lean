module

public import PolynomialEigenfunctionZeros.Closed

/-! Global real-root classification with the ordered spectral label. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros
open Polynomial Filter Topology Set

variable {D j : ℕ} {m e t : ℝ}

theorem location_all {v : Time → Idx D → ℝ} {f : Time → ℝ[X]}
    (hm : 0 ≤ m) (he : e = 0 ∨ e = 1)
    (hv : ∀ s, ordered D m e s.val (v s)) (i : Idx D) (hf : ∀ s, (f s).Monic)
    (hop : ∀ s, op D m e s.val (f s) = C (v s i)*f s) (s : Time) :
    located D i.val (f s) := by
  have hc := pointwise_continuous hm hv i hf hop
  have hclosed := location_closed (j := i.val) hm he (fun s => (hf s).ne_zero)
    (fun s => ⟨v s i,hop s⟩) hc
  have hopen := location_open (Nat.le_of_lt_succ i.isLt) hf
    (fun s => eigen_degree (hf s).ne_zero (hop s)) hc
  let u : ℕ → Time := fun n => ⟨n+1, by simp; positivity⟩
  have ht : Tendsto (fun n => (u n).val) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hl := large_location (v := fun n => v (u n)) (f := fun n => f (u n))
    hm (fun n => by simp [u]; positivity) ht (fun n => hv (u n)) i
    (fun n => hf (u n)) (fun n => hop (u n))
  obtain ⟨n,hn⟩ := hl.exists
  have : PreconnectedSpace Time := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ici
  have heq := IsClopen.eq_univ ⟨hclosed,hopen⟩ ⟨u n, hn⟩
  exact (show s ∈ {s | located D i.val (f s)} from heq.symm ▸ mem_univ s)

def locatedY (D j : ℕ) (p : ℝ[X]) :=
  ∃ r : Slots D j → ℝ, Function.Injective r ∧ (∀ i, r (.inl i) ∈ Ioo (-4:ℝ) 0) ∧
    (∀ i, 0 < r (.inr i)) ∧ p.comp (X+C 4) = ∏ i, (X-C (r i))

theorem translate_location {p : ℝ[X]} (h : located D j p) : locatedY D j p := by
  obtain ⟨r,hr,hr',he⟩ := h
  refine ⟨fun i => r i-4,fun _ _ h => hr (sub_left_inj.mp h),?_,?_,?_⟩
  · intro i
    obtain ⟨h₁,h₂⟩ := (show r (.inl i) ∈ Ioo (0:ℝ) 4 from hr' (.inl i))
    constructor <;> linarith
  · intro i
    exact sub_pos.mpr (hr' (.inr i))
  · rw [he,prod_comp]
    exact Finset.prod_congr rfl fun i _ => by rw [sub_comp,X_comp,C_comp,map_sub]; ring

theorem ordered_locations (hD : 0 < D) (hm : 0 ≤ m) (he : e = 0 ∨ e = 1) (ht : 0 ≤ t) :
    ∃ v : Idx D → ℝ, StrictMono v ∧
      (yMatrix D m e t).charpoly = ∏ i, (X - C (v i)) ∧
      ∀ i, 0 < v i ∧ v i < diagX D m e t D ∧
      ∃! p : ℝ[X], p.Monic ∧ p.natDegree = D ∧ op D m e t p = C (v i)*p ∧
        located D i.val p ∧ locatedY D i.val p := by
  choose v hv hve hf using
    (fun s : Time => ordered_eigenpairs hD hm he s.property)
  let s : Time := ⟨t,ht⟩
  refine ⟨v s,hv s,hve s,fun i => ⟨(hf s i).1,(hf s i).2.1,?_⟩⟩
  choose f h using fun s => (hf s i).2.2.exists
  have hl := location_all (v := v) (f := f) hm he (fun s => ⟨hv s,hve s⟩) i
    (fun s => (h s).1) (fun s => (h s).2.2.2.2) s
  refine ⟨f s,⟨(h s).1,(h s).2.1,(h s).2.2.2.2,hl,translate_location hl⟩,?_⟩
  rintro g ⟨hg,hd,hop,_,_⟩
  exact (hf s i).2.2.unique ⟨hg,hd,eval_zero_ne hg.ne_zero hop hm,
    eval_four_ne hg.ne_zero hop hm he ht (by rw [hd]),hop⟩ (h s)

end PolynomialEigenfunctionZeros

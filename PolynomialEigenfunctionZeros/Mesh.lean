module

public import PolynomialEigenfunctionZeros.MeshPencil

/-! The minimum ratio of successive absolute roots and the quantitative
Laguerre bound for the inverse rising-factorial multiplier. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros
open Polynomial

/-- For simple negative roots, the minimum is attained at successive
absolute roots and bounds the ratio of every ordered pair. -/
def SimpleLogMesh (p : ℝ[X]) (m : ℝ) : Prop :=
  p.roots.Nodup ∧ 1 < m ∧
  (∃ x ∈ p.roots, ∃ y ∈ p.roots, |x| < |y| ∧
    (∀ z ∈ p.roots, ¬ (|x| < |z| ∧ |z| < |y|)) ∧ m = |y| / |x|) ∧
  ∀ x ∈ p.roots, ∀ y ∈ p.roots, |x| < |y| → m ≤ |y| / |x|

theorem simpleLogMesh_exists {p : ℝ[X]} (hd : 2 ≤ p.natDegree)
    (hs : p.Splits) (hn : p.roots.Nodup) (hr : ∀ r ∈ p.roots, r < 0) :
    ∃ m, SimpleLogMesh p m := by
  let pairs := (p.roots.toFinset ×ˢ p.roots.toFinset).filter
    (fun t => |t.1| < |t.2|)
  have mem (x y : ℝ) : (x,y) ∈ pairs ↔ x ∈ p.roots ∧ y ∈ p.roots ∧ |x| < |y| := by
    simp only [pairs, Finset.mem_filter, Finset.mem_product, Multiset.mem_toFinset, and_assoc]
  have hpair : pairs.Nonempty := by
    have hc : 1 < p.roots.toFinset.card := by
      rw [Multiset.toFinset_card_eq_card_iff_nodup.mpr hn, ← hs.natDegree_eq_card_roots]
      exact hd
    obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp hc
    rw [Multiset.mem_toFinset] at hx hy
    have hab : |x| ≠ |y| := by simpa [abs_of_neg (hr _ hx), abs_of_neg (hr _ hy)] using hxy
    rcases lt_or_gt_of_ne hab with h | h
    · exact ⟨_, (mem x y).mpr ⟨hx,hy,h⟩⟩
    · exact ⟨_, (mem y x).mpr ⟨hy,hx,h⟩⟩
  obtain ⟨⟨x,y⟩,hm,hmin⟩ := Finset.exists_min_image pairs (fun t => |t.2| / |t.1|) hpair
  obtain ⟨hx,hy,hxy⟩ := (mem _ _).mp hm
  have hpos := abs_pos.mpr (hr _ hx).ne
  refine ⟨|y| / |x|, hn, (one_lt_div hpos).mpr hxy, ⟨x,hx,y,hy,hxy,?_,rfl⟩,?_⟩
  · rintro z hz ⟨hxz,hzy⟩
    exact (div_lt_div_of_pos_right hzy hpos).not_ge (hmin (x,z) ((mem _ _).mpr ⟨hx,hz,hxz⟩))
  · exact fun u hu v hv huv => hmin (u,v) ((mem _ _).mpr ⟨hu,hv,huv⟩)

theorem simpleLogMesh_reflect {p : ℝ[X]} {m : ℝ} (h : SimpleLogMesh p m) :
    SimpleLogMesh (p.comp (-X)) m := by
  obtain ⟨hn,hm,⟨x,hx,y,hy,hxy,hno,he⟩,hmin⟩ := h
  unfold SimpleLogMesh
  rw [roots_comp_neg_X]
  refine ⟨hn.map neg_injective,hm,⟨-x,Multiset.mem_map.mpr ⟨_,hx,rfl⟩,
    -y,Multiset.mem_map.mpr ⟨_,hy,rfl⟩,by simpa using hxy,?_,by simpa using he⟩,?_⟩
  · intro z hz
    obtain ⟨w,hw,rfl⟩ := Multiset.mem_map.mp hz
    simpa only [abs_neg] using hno _ hw
  · intro u hu v hv
    obtain ⟨w,hw,rfl⟩ := Multiset.mem_map.mp hu
    obtain ⟨t,ht,rfl⟩ := Multiset.mem_map.mp hv
    simpa only [abs_neg] using hmin _ hw _ ht

/-- The side of Katkova–Shapiro–Vishnyakova, Theorem 6, used here.
The first factor may have multiple roots. -/
theorem schurSzego_mesh {p q : ℝ[X]} {m l : ℝ} (hp : p ≠ 0)
    (hd : p.natDegree = q.natDegree) (hs : p.Splits) (hr : ∀ r ∈ p.roots, r < 0)
    (hq : q ≠ 0) (hqs : q.Splits) (hqr : ∀ r ∈ q.roots, r < 0)
    (hm : SimpleLogMesh q m)
    (hneg : ∀ r ∈ (schurSzego p.natDegree p q).roots, r < 0)
    (hl : SimpleLogMesh (schurSzego p.natDegree p q) l) : m ≤ l := by
  obtain ⟨_,_,⟨x,hx,y,hy,hxy,_,rfl⟩,_⟩ := hl
  by_contra! hlt
  have hxr := hneg x hx
  have hyr := hneg y hy
  have hqr' : ∀ r ∈ (q.comp (-X)).roots, 0 < r := by
    rw [roots_comp_neg_X]
    intro r h
    obtain ⟨t,ht,rfl⟩ := Multiset.mem_map.mp h
    exact neg_pos.mpr (hqr _ ht)
  have hm' := simpleLogMesh_reflect hm
  have hsep : ∀ r ∈ (q.comp (-X)).roots, ∀ s ∈ (q.comp (-X)).roots, r < s → (|y|/|x|)*r < s := by
    intro r h₁ s h₂ h₃
    have h₄ := hm'.2.2.2 _ h₁ _ h₂
    rw [abs_of_pos (hqr' _ h₁), abs_of_pos (hqr' _ h₂)] at h₄
    exact (lt_div_iff₀ (hqr' _ h₁)).mp (hlt.trans_le (h₄ h₃))
  have h := schurSzego_separation hp (by simpa [natDegree_comp] using hd)
    hs (fun r hr' => (hr _ hr').ne) (mt comp_neg_X_eq_zero_iff.mp hq)
    hqs.comp_neg_X hm'.1 hqr' (abs_pos.mpr hxr.ne) hxy hsep
  rw [comp_neg_X_comp_neg_X, abs_of_neg hxr, abs_of_neg hyr, neg_neg, neg_neg] at h
  exact h (isRoot_of_mem_roots hx) (isRoot_of_mem_roots hy)

/-- A uniform quantitative bound, with the Laguerre minimum chosen before
the input of degree `n`. Repetitions in the input are allowed. -/
theorem multiplier_mesh {a : ℝ} (ha : 0 < a) {n : ℕ} (hd : 2 ≤ n) :
    ∃ m, SimpleLogMesh (normalizedLaguerre a n) m ∧ 1 < m ∧
      ∀ p : ℝ[X], p ≠ 0 → p.natDegree = n → p.Splits → (∀ r ∈ p.roots, 0 < r) →
        schurSzego n (p.comp (-X)) (normalizedLaguerre a n) = (multiplier a p).comp (-X) ∧
        (multiplier a p).natDegree = n ∧ (multiplier a p).Splits ∧
        (∀ r ∈ (multiplier a p).roots, 0 < r) ∧
        ∃ l, SimpleLogMesh ((multiplier a p).comp (-X)) l ∧
          SimpleLogMesh (multiplier a p) l ∧ m ≤ l := by
  obtain ⟨hqd,hqs,hqr,hqn⟩ := normalizedLaguerre_negative ha n
  have hq : normalizedLaguerre a n ≠ 0 := by
    intro h
    rw [h,natDegree_zero] at hqd
    omega
  obtain ⟨m,hm⟩ := simpleLogMesh_exists (hqd.symm ▸ hd) hqs hqn hqr
  refine ⟨m,hm,hm.2.1,?_⟩
  intro p hp hpd hps hpr
  have he := schurSzego_multiplier ha p
  rw [hpd] at he
  obtain ⟨hts,htn,htr,htd⟩ := multiplier_simple hp hps hpr ha
  obtain ⟨hd',hs',hr',_⟩ := negative_reflection hps hpr
  obtain ⟨hdd,hss,hrr,hnn⟩ := negative_reflection hts htr
  have hdd' := hdd.trans (htd.trans hpd)
  obtain ⟨l,hl⟩ := simpleLogMesh_exists (hdd'.symm ▸ hd) hss (hnn htn) hrr
  refine ⟨he,htd.trans hpd,hts,htr,l,hl,?_,?_⟩
  · simpa only [comp_neg_X_comp_neg_X] using simpleLogMesh_reflect hl
  · have hpd' := hd'.trans hpd
    apply schurSzego_mesh (mt comp_neg_X_eq_zero_iff.mp hp) (hpd'.trans hqd.symm)
      hs' hr' hq hqs hqr hm
    · rw [hpd', he]; exact hrr
    · rw [hpd', he]; exact hl

end PolynomialEigenfunctionZeros

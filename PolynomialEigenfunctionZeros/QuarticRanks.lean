module

public import PolynomialEigenfunctionZeros.QuarticWindows

/-! Initial segments of the positive and negative zero sets. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros.Quartic
open Filter Topology Set

variable {r m : ℕ} {R : ℝ} {y z : Fin m → ℝ} {P Q : ℝ → Prop}

/-- The first m positive solutions in increasing order, without skipping any. -/
structure First (P : ℝ → Prop) (y : Fin m → ℝ) : Prop where
  mono : StrictMono y
  pos : ∀ i, 0 < y i
  root : ∀ i, P (y i)
  complete : ∀ i, ∀ x ∈ Ioc 0 (y i), P x → x ∈ range y

theorem First.unique (h : First P y) (k : First P z) : y = z := by
  by_cases hs : range y ⊆ range z
  · choose n hn using fun i => hs (mem_range_self i)
    have hm : StrictMono n := fun i j hij => k.mono.lt_iff_lt.mp (by rw [hn,hn]; exact h.mono hij)
    rw [hm.eq_id] at hn
    exact (funext hn).symm
  · obtain ⟨x,⟨i,rfl⟩,hnot⟩ := not_subset.mp hs
    have hlt (j) : z j < y i :=
      lt_of_not_ge fun hle => hnot (k.complete _ _ ⟨h.pos i,hle⟩ (h.root i))
    choose n hn using fun j => h.complete _ _ ⟨k.pos j,(hlt j).le⟩ (k.root j)
    have hm : StrictMono n := fun i j hij => h.mono.lt_iff_lt.mp (by rw [hn,hn]; exact k.mono hij)
    rw [hm.eq_id] at hn
    exact funext hn

theorem Window.take (h : Window P R y) (hr : r ≤ m) :
    First P (fun i => y (Fin.castLE hr i)) := by
  refine ⟨fun _ _ hij => h.mono hij,fun i => (h.inside _).1,fun i => h.root _,?_⟩
  intro i x hx hp
  obtain ⟨k,rfl⟩ := h.complete _ ⟨hx.1.le,hx.2.trans (h.inside _).2.le⟩ hp
  have hk := h.mono.le_iff_le.mp hx.2
  exact ⟨⟨k.val,by simpa using lt_of_le_of_lt (show k.val ≤ i.val from hk) i.isLt⟩,rfl⟩

theorem First.scale (h : First P y) {d : ℝ} (hd : 0 < d)
    (he : ∀ x, P x ↔ Q (d*x)) : First Q (fun i => d*y i) := by
  refine ⟨fun i j hij => mul_lt_mul_of_pos_left (h.mono hij) hd,fun i => mul_pos hd (h.pos i),
    fun i => (he _).mp (h.root i),?_⟩
  intro i x hx hp
  have hx' : x/d ∈ Ioc 0 (y i) := ⟨div_pos hx.1 hd,(div_le_iff₀ hd).mpr (by rw [mul_comm]; exact hx.2)⟩
  obtain ⟨k,hk⟩ := h.complete i _ hx' ((he _).mpr (by rw [mul_div_cancel₀ _ hd.ne']; exact hp))
  exact ⟨k,by dsimp only; rw [hk,mul_div_cancel₀ _ hd.ne']⟩

variable {a κ L : ℝ} {j : ℕ} {U : ℂ → ℂ}

theorem Level.positive_window (h : Level a κ j L U) :
    ∃ R, ∃ y : Fin j → ℝ, Window (fun x => realPart U x = 0) R y := by
  obtain ⟨y,hy,hz,hall⟩ := h.count
  obtain ⟨R,hR⟩ := (finite_range y).bddAbove
  refine ⟨R+1,y,hy,fun i => ⟨(hz i).1,lt_add_of_le_of_pos (hR (mem_range_self i)) one_pos⟩,
    fun i => (hz i).2,fun x hx hx' => hall x (hx.1.lt_of_ne ?_) hx'⟩
  intro he
  simp [realPart,← he,h.ode.2.1] at hx'

theorem Level.negative_window (h : Level a κ j L U) (ha : 0 < a) (r : ℕ) :
    ∃ R m, r ≤ m ∧ ∃ y : Fin m → ℝ, Window (fun x => realPart U (-x) = 0) R y := by
  have hz (R : ℝ) : ∃ x > R, realPart U (-x) = 0 := by
    obtain ⟨x,hx,hx'⟩ := negative_zeros h.ode h.real R
    exact ⟨x,hx,by simp [realPart,hx']⟩
  obtain ⟨v,hv,hv'⟩ := many_roots (f := fun x => realPart U (-x)) hz r 0
  obtain ⟨B,hB⟩ := (finite_range v).bddAbove
  obtain ⟨x,hx,hx'⟩ := hz |B|
  obtain ⟨s,hs,hs'⟩ := ((slope_crossing (realPart_smooth h.ode.1) hx'
    (h.ode.real_simple ha h.real _ hx')).and self_mem_nhdsWithin).exists
  have hs₀ : 0 < s := hs'
  let R := x+s
  have hR : 0 < R := (abs_nonneg B).trans_lt (hx.trans (lt_add_of_pos_right _ hs₀))
  have hne : realPart U (-R) ≠ 0 := by
    rw [show -R = -x-s by unfold R; ring]
    exact left_ne_zero_of_mul (ne_of_lt hs)
  have hf : {t : ℝ | t ∈ Icc 0 R ∧ realPart U (-t) = 0}.Finite := by
    apply ((compact_real_zeros h.ode.1 h.ode.2.1 h.real R).preimage neg_injective.injOn).subset
    rintro t ⟨ht,hz'⟩
    exact ⟨⟨neg_le_neg ht.2,(neg_nonpos.mpr ht.1).trans hR.le⟩,hz'⟩
  let b := hf.toFinset
  let y := b.orderEmbOfFin rfl
  have hw : Window (fun x => realPart U (-x) = 0) R y := by
    have hmem (i) : y i ∈ Icc 0 R ∧ realPart U (-y i) = 0 :=
      hf.mem_toFinset.mp (b.orderEmbOfFin_mem rfl i)
    refine ⟨y.strictMono,fun i => ?_,fun i => (hmem i).2,fun t ht ht' => ?_⟩
    · obtain ⟨⟨h₁,h₂⟩,h₃⟩ := hmem i
      exact ⟨h₁.lt_of_ne (by intro he; simp [realPart,← he,h.ode.2.1] at h₃),
        h₂.lt_of_ne (by intro he; rw [he] at h₃; exact hne h₃)⟩
    · rw [show range ⇑y = ↑b from b.range_orderEmbOfFin rfl]
      exact hf.mem_toFinset.mpr ⟨ht,ht'⟩
  refine ⟨R,b.card,?_,y,hw⟩
  choose k hk using fun i => hw.complete _ ⟨(hv' i).1.le,(hB (mem_range_self i)).trans
    ((le_abs_self B).trans (hx.le.trans (le_add_of_nonneg_right hs₀.le)))⟩ (hv' i).2
  have hin : Function.Injective k := fun i q hiq =>
    hv.injective ((hk i).symm.trans ((congrArg y hiq).trans (hk q)))
  simpa using Fintype.card_le_of_injective k hin

theorem First.sqrt (h : First P y) (he : ∀ x > 0, P (x^2) ↔ Q x) :
    First Q (fun i => Real.sqrt (y i)) := by
  refine ⟨fun i k hik => Real.sqrt_lt_sqrt (h.pos i).le (h.mono hik),
    fun i => Real.sqrt_pos.mpr (h.pos i),fun i => ?_,fun i x hx hp => ?_⟩
  · exact (he _ (Real.sqrt_pos.mpr (h.pos i))).mp (by rw [Real.sq_sqrt (h.pos i).le]; exact h.root i)
  · have hx' : x^2 ∈ Ioc 0 (y i) := ⟨pow_pos hx.1 2,by
      simpa [Real.sq_sqrt (h.pos i).le] using pow_le_pow_left₀ hx.1.le hx.2 2⟩
    obtain ⟨k,hk⟩ := h.complete i _ hx' ((he _ hx.1).mpr hp)
    exact ⟨k,by dsimp only; rw [hk,Real.sqrt_sq hx.1.le]⟩

theorem Level.positive_squares (h : Level a κ j L U) (e : ℕ) (x : ℝ) (hx : 0 < x) :
    realPart U (x^2) = 0 ↔ sector e U x = 0 := by
  rw [sector,radial,← Complex.ofReal_pow x 2,h.real,mul_eq_zero,
    or_iff_right (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hx.ne')),Complex.ofReal_eq_zero]

theorem Level.negative_squares (h : Level a κ j L U) (e : ℕ) (x : ℝ) (hx : 0 < x) :
    realPart U (-(x^2)) = 0 ↔ sector e U (Complex.I*x) = 0 := by
  rw [sector,radial,mul_pow _ _ 2,Complex.I_sq,neg_one_mul,← Complex.ofReal_pow x 2,← Complex.ofReal_neg,
    h.real,mul_eq_zero,or_iff_right (pow_ne_zero _
      (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'))),Complex.ofReal_eq_zero]

theorem sector_boundary_neg (h : Level a κ j L U) (ha : 0 < a) (e : ℕ) :
    Tendsto (fun q : ℝ => sector e U q) atBot (𝓝 0) := by
  have ht := ((sector_boundary h ha e).comp tendsto_neg_atBot_atTop).const_mul ((-1:ℂ)^e)
  rw [mul_zero] at ht
  apply ht.congr
  intro q
  simp only [Function.comp_apply,Complex.ofReal_neg,← sector_parity,neg_neg]

end PolynomialEigenfunctionZeros.Quartic

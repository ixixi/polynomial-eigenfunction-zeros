module

public import PolynomialEigenfunctionZeros.QuarticRadial

/-! Ordered zero sets in compact intervals with nonvanishing endpoints. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros.Quartic
open Filter Topology Set

variable {m : ℕ} {R : ℝ} {y z : Fin m → ℝ} {P : ℝ → Prop}

/-- All positive solutions up to a cutoff which is itself not a solution. -/
structure Window (P : ℝ → Prop) (R : ℝ) (y : Fin m → ℝ) : Prop where
  mono : StrictMono y
  inside : ∀ i, y i ∈ Ioo 0 R
  root : ∀ i, P (y i)
  complete : ∀ x ∈ Icc 0 R, P x → x ∈ range y

theorem Window.unique (h : Window P R y) (k : Window P R z) : y = z := by
  refine h.mono.range_inj_of_wellFoundedLT k.mono |>.mp (Subset.antisymm ?_ ?_)
  · rintro _ ⟨i,rfl⟩
    exact k.complete _ (Ioo_subset_Icc_self (h.inside i)) (h.root i)
  · rintro _ ⟨i,rfl⟩
    exact h.complete _ (Ioo_subset_Icc_self (k.inside i)) (k.root i)

variable {U : ℂ → ℂ} {F : ℕ → ℂ → ℂ}

theorem Window.cap (w : Window (fun x => realPart U x = 0) R y)
    (hd : ∀ n, Differentiable ℂ (F n)) (hu : Differentiable ℂ U)
    (hf : TendstoLocallyUniformlyOn F U atTop univ)
    (hs : ∀ x, realPart U x = 0 → deriv (realPart U) x ≠ 0) :
    ∀ᶠ n in atTop, ¬ ∃ x : Fin (m+1) → ℝ, Function.Injective x ∧
      ∀ i, x i ∈ Icc 0 R ∧ realPart (F n) (x i) = 0 := by
  by_contra hh
  obtain ⟨φ,hφ,hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp hh)
  simp only [not_not] at hbad
  choose x hx hx' using hbad
  have hc (n) : x n ∈ Icc (0 : Fin (m+1) → ℝ) (fun _ => R) :=
    ⟨fun i => (hx' n i).1.1,fun i => (hx' n i).1.2⟩
  obtain ⟨v,hv,ψ,hψ,ht⟩ := isCompact_Icc.tendsto_subseq hc
  have hlim := tendsto_pi_nhds.mp ht
  have hφψ := (hφ.comp hψ).tendsto_atTop
  have hz (i) : realPart U (v i) = 0 :=
    tendsto_nhds_unique_of_eventuallyEq (moving_eval hd hu hf hφψ (hlim i))
      tendsto_const_nhds (Eventually.of_forall fun n => (hx' (ψ n) i).2)
  have hi : Function.Injective v := by
    intro i k hik
    by_contra hne
    have hk := hlim k
    rw [← hik] at hk
    exact hs _ (hz i) (coalescence hd hu hf hφψ (hlim i) hk
      (fun n => (hx (ψ n)).ne hne)
      (fun n => (hx' (ψ n) i).2.trans (hx' (ψ n) k).2.symm))
  choose k hk using fun i => w.complete _ ⟨hv.1 i,hv.2 i⟩ (hz i)
  have hin : Function.Injective k := fun i j hij => hi
    ((hk i).symm.trans ((congrArg y hij).trans (hk j)))
  simpa using Fintype.card_le_of_injective k hin

theorem Window.close (w : Window (fun x => realPart U x = 0) R y)
    (hd : ∀ n, Differentiable ℂ (F n)) (hu : Differentiable ℂ U)
    (hf : TendstoLocallyUniformlyOn F U atTop univ)
    (hs : ∀ x, realPart U x = 0 → deriv (realPart U) x ≠ 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ z : Fin m → ℝ, Window (fun x => realPart (F n) x = 0) R z ∧
      ∀ i, |z i-y i| < ε := by
  have hc (i) := slope_crossing (realPart_smooth hu) (w.root i) (hs _ (w.root i))
  have hp (i) : ∀ᶠ r in 𝓝[>] (0:ℝ), r < min ε (min (y i) (R-y i)) :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (lt_min hε
      (lt_min (w.inside i).1 (sub_pos.mpr (w.inside i).2))))
  obtain ⟨r,hs',hc',hp',h₀⟩ := ((separated w.mono).and ((eventually_all.mpr hc).and
    ((eventually_all.mpr hp).and self_mem_nhdsWithin))).exists
  have h₁ : 0 < r := h₀
  have ht (x : ℝ) : Tendsto (fun n => realPart (F n) x) atTop (𝓝 (realPart U x)) :=
    Complex.continuous_re.continuousAt.tendsto.comp (hf.tendsto_at (mem_univ (x:ℂ)))
  have hrt (i) := persists (fun n => (realPart_smooth (hd n)).continuous) ht
    (by linarith : y i-r ≤ y i+r) (hc' i)
  filter_upwards [w.cap hd hu hf hs,eventually_all.mpr hrt] with n hcap hn
  choose z hmem hzero using hn
  have hm : StrictMono z :=
    fun i k hik => ((hmem i).2.trans_lt (hs' i k hik)).trans_le (hmem k).1
  have hi (i) : z i ∈ Ioo 0 R := by
    obtain ⟨_,h₁,h₂⟩ := (show r < ε ∧ r < y i ∧ r < R-y i by simpa only [lt_min_iff] using hp' i)
    exact ⟨by linarith [(hmem i).1],by linarith [(hmem i).2]⟩
  refine ⟨z,⟨hm,hi,hzero,fun x hx hx' => ?_⟩,fun i => ?_⟩
  · by_contra hne
    apply hcap
    refine ⟨Fin.cons x z,?_,?_⟩
    · intro i k he
      cases i using Fin.cases <;> cases k using Fin.cases <;> simp at he ⊢
      · exact (hne ⟨_,he.symm⟩).elim
      · exact (hne ⟨_,he⟩).elim
      · exact hm.injective he
    · intro i
      cases i using Fin.cases with
      | zero => simpa using And.intro hx hx'
      | succ i => simpa using And.intro (Ioo_subset_Icc_self (hi i)) (hzero i)
  · have hr := (lt_min_iff.mp (hp' i)).1
    exact abs_lt.mpr ⟨by linarith [(hmem i).1],by linarith [(hmem i).2]⟩

theorem Window.track (w : Window (fun x => realPart U x = 0) R y)
    (hd : ∀ n, Differentiable ℂ (F n)) (hu : Differentiable ℂ U)
    (hf : TendstoLocallyUniformlyOn F U atTop univ)
    (hs : ∀ x, realPart U x = 0 → deriv (realPart U) x ≠ 0) :
    ∃ z : ℕ → Fin m → ℝ, (∀ᶠ n in atTop, Window (fun x => realPart (F n) x = 0) R (z n)) ∧
      ∀ i, Tendsto (fun n => z n i) atTop (𝓝 (y i)) := by
  classical
  let W (n : ℕ) := Window (m := m) (fun x => realPart (F n) x = 0) R
  let z (n : ℕ) := if h : ∃ v, W n v then h.choose else y
  have hw : ∀ᶠ n in atTop, W n (z n) := by
    filter_upwards [w.close hd hu hf hs 1 one_pos] with n hn
    obtain ⟨v,hv,_⟩ := hn
    have he : ∃ v, W n v := ⟨v,hv⟩
    simpa only [z,dite_eq_left he] using he.choose_spec
  refine ⟨z,hw,fun i => Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  filter_upwards [hw,w.close hd hu hf hs ε hε] with n hn hn'
  obtain ⟨v,hv,hc⟩ := hn'
  rw [Window.unique hn hv,Real.dist_eq]
  exact hc i

end PolynomialEigenfunctionZeros.Quartic

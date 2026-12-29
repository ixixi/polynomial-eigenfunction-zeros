module

public import PolynomialEigenfunctionZeros.QuarticRanks

/-! Ordered zero convergence, measured in the original polynomial variable. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros.Quartic
open Filter Topology Set Polynomial

variable {m r : ℕ} {R b : ℝ} {y : Fin m → ℝ}
variable {a κ L : ℝ} {j : ℕ} {U : ℂ → ℂ} {u : ℕ → Sample a j}

theorem Window.direction (h : Level a κ j L U) (ha : 0 < a) (hb : b ≠ 0)
    (w : Window (fun x => realPart U (b*x) = 0) R y)
    (hf : TendstoLocallyUniformlyOn (fun n => (u n).fn 1) U atTop univ) :
    ∃ z : ℕ → Fin m → ℝ, (∀ᶠ n in atTop, Window
      (fun x => realPart ((u n).fn 1) (b*x) = 0) R (z n)) ∧
      ∀ i, Tendsto (fun n => z n i) atTop (𝓝 (y i)) := by
  let B : ℂ → ℂ := fun z => b*z
  have hd : Differentiable ℂ B := by unfold B; fun_prop
  have hr (V : ℂ → ℂ) : realPart (V ∘ B) = fun x => realPart V (b*x) := by
    ext x; simp [realPart,B]
  have hs (x : ℝ) (hx : realPart (U ∘ B) x = 0) : deriv (realPart (U ∘ B)) x ≠ 0 := by
    rw [hr] at hx ⊢
    have he := ((realPart_smooth h.ode.1) (b*x)).hasDerivAt.comp x
      ((hasDerivAt_id' x).const_mul b)
    erw [he.deriv]
    exact mul_ne_zero (h.ode.real_simple ha h.real _ hx) (mul_ne_zero hb one_ne_zero)
  have hw : Window (fun x => realPart (U ∘ B) x = 0) R y := by rw [hr]; exact w
  have ht := hw.track (F := fun n => (u n).fn 1 ∘ B)
    (fun n => (profile_entire _ _ _).comp hd) (h.ode.1.comp hd)
    (hf.comp B (mapsTo_univ _ _) hd.continuous.continuousOn) hs
  simpa only [hr] using ht

theorem Sample.eval_zero (t : Sample a j) (b x : ℝ) :
    realPart (t.fn 1) (b*x) = 0 ↔ eval (4-b*(12*t.h^2*x)) t.p = 0 := by
  rw [t.real_eval,mul_eq_zero,or_iff_right (mul_ne_zero (Real.exp_pos _).ne'
    (inv_ne_zero t.value_ne)),position,show 4-12*t.h^2*1*(b*x) = 4-b*(12*t.h^2*x) by ring]

/-- On the side indicated by b, the first r distances to 4 have limits d_i on the
    D^(2/3)/12 scale. Positive b indicates the left side. -/
def Tracks (D : ℕ → ℕ) (p : ℕ → ℝ[X]) (b : ℝ) (d : Fin r → ℝ) : Prop :=
  ∃ t : ℕ → Fin r → ℝ,
    (∀ᶠ n in atTop, First (fun x => eval (4-b*x) (p n) = 0) (t n)) ∧
    ∀ i, Tendsto (fun n => (D n:ℝ)^(2/3:ℝ)/12*t n i) atTop (𝓝 (d i))

theorem Tracks.limit {D : ℕ → ℕ} {p : ℕ → ℝ[X]} {d : Fin r → ℝ} {t : ℕ → Fin r → ℝ}
    (ht : Tracks D p b d) (hp : ∀ᶠ n in atTop, First (fun x => eval (4-b*x) (p n) = 0) (t n))
    (i : Fin r) : Tendsto (fun n => (D n:ℝ)^(2/3:ℝ)/12*t n i) atTop (𝓝 (d i)) := by
  obtain ⟨v,hv,hlim⟩ := ht
  apply (hlim i).congr'
  filter_upwards [hv,hp] with n hn hn'
  rw [hn.unique hn']

theorem distance_factor {D : ℕ} (hd : 0 < D) (x : ℝ) :
    (D:ℝ)^(2/3:ℝ)/12*(12*(mesh D)^2*x) = x := by
  have he : ((D:ℝ)^(1/3:ℝ))^2 = (D:ℝ)^(2/3:ℝ) := by
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    norm_num
  unfold mesh
  rw [inv_pow,he]
  field_simp

theorem Window.tracks {D : ℕ → ℕ} {p : ℕ → ℝ[X]}
    (w : Window (fun x => realPart U (b*x) = 0) R y)
    (h : Level a κ j L U) (ha : 0 < a) (hb : b ≠ 0)
    (hd : ∀ n, 0 < D n) (hh : ∀ n, (u n).h = mesh (D n)) (hp : ∀ n, (u n).p = p n)
    (hf : TendstoLocallyUniformlyOn (fun n => (u n).fn 1) U atTop univ)
    (hr : r ≤ m) :
    Tracks D p b (fun i => y (Fin.castLE hr i)) := by
  obtain ⟨z,hz,hlim⟩ := w.direction h ha hb hf
  refine ⟨fun n i => 12*(u n).h^2*z n (Fin.castLE hr i),?_,fun i => ?_⟩
  · filter_upwards [hz] with n hn
    have := (u n).pos
    rw [← hp]
    exact (hn.take hr).scale (d := 12*(u n).h^2) (by positivity) ((u n).eval_zero b)
  · simpa only [hh,distance_factor (hd _)] using! (hlim (Fin.castLE hr i))

theorem critical_tracking {D : ℕ → ℕ} {k μ : ℕ → ℝ} {p : ℕ → ℝ[X]} (ha : 0 < a)
    (hd : ∀ n, 0 < D n) (hD : Tendsto D atTop atTop) (hk : Tendsto k atTop (𝓝 κ))
    (he : ∀ n, op (D n) (6*D n+k n*(D n:ℝ)^(1/3:ℝ)) (parameter a) (shift a) (p n) = C (μ n)*p n)
    (hl : ∀ n, located (D n) j (p n)) (h : Level a κ j L U) (e r : ℕ) :
    (∃ q : Fin j → ℝ, First (fun x => sector e U x = 0) q ∧
      Tracks D p 1 (fun i => (q i)^2)) ∧
    (∃ v : Fin r → ℝ, First (fun x => sector e U (Complex.I*x) = 0) v ∧
      Tracks D p (-1) (fun i => (v i)^2)) := by
  choose u _ hh hκ hE hp using fun n =>
    sample_of_location (mesh_pos (hd n)) (eigen_at_mesh (hd n) (he n)) (hl n)
  obtain ⟨L',V,h',_,hf⟩ := sample_limit (u := u) ha
    (by simp only [hh]; exact mesh_limit hD) (by simp only [hκ]; exact hk)
  obtain ⟨rfl,rfl⟩ := Level.unique ha h h'
  constructor
  · obtain ⟨R,y,hw⟩ := h.positive_window
    have hw' : Window (fun x => realPart U (1*x) = 0) R y := by simpa only [one_mul] using hw
    have hr := hw.take (le_refl j)
    refine ⟨_,hr.sqrt (h.positive_squares e),?_⟩
    simp only [Real.sq_sqrt (hr.pos _).le]
    exact hw'.tracks h ha one_ne_zero hd hh hp hf (le_refl j)
  · obtain ⟨R,m,hr,y,hw⟩ := h.negative_window ha r
    have hw' : Window (fun x => realPart U (-1*x) = 0) R y := by simpa only [neg_one_mul] using hw
    have hv := hw.take hr
    refine ⟨_,hv.sqrt (h.negative_squares e),?_⟩
    simp only [Real.sq_sqrt (hv.pos _).le]
    exact hw'.tracks h ha (by norm_num) hd hh hp hf hr

end PolynomialEigenfunctionZeros.Quartic

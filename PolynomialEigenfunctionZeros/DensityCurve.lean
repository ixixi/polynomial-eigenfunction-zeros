module

public import PolynomialEigenfunctionZeros.ZeroMeasures
public import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass

/-! Two projections of the algebraic equation for the limiting zero law. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros
open Filter Topology Set MeasureTheory

def zeroCubic (r L z h : ℂ) : ℂ :=
  h^3 - (3*z+4*r)*h^2 - (z-4)*(r^2-3*z)*h - z*(z-4)*(z-L)

def zeroBranch (μ : RealLaw) (z : ℂ) := z*(z-4)*cauchy μ (z-4)

def dualMiddle {K : Type} [CommRing K] (r L s : K) :=
  4*r*s^2 + (r^2+12)*s - 4 - L

def dualCurve {K : Type} [CommRing K] (r L s z : K) :=
  (1-s)^3*z^2 + dualMiddle r L s*z + 4*L - 4*r^2*s

theorem zeroCubic_scale (r L z G : ℂ) :
    zeroCubic r L z (z*(z-4)*G) = -z*(z-4)*cubicEquation z r L G := by
  unfold zeroCubic cubicEquation
  ring

theorem zeroCubic_dual (r L z s : ℂ) :
    zeroCubic r L z (z*s) = -z*dualCurve r L s z := by
  unfold zeroCubic dualCurve dualMiddle
  ring

theorem zeroBranch_solves {r L : ℝ} {μ : RealLaw} (h : realSolves r L μ)
    {z : ℂ} (hz : away z) : zeroCubic r L z (zeroBranch μ z) = 0 := by
  rw [zeroBranch, zeroCubic_scale, h.2 z hz, mul_zero]

theorem dualCurve_solves {r L : ℝ} {μ : RealLaw} (h : realSolves r L μ)
    {z : ℂ} (hz : away z) : dualCurve (r:ℂ) L ((z-4)*cauchy μ (z-4)) z = 0 := by
  have he := zeroBranch_solves h hz
  rw [zeroBranch, mul_assoc, zeroCubic_dual] at he
  exact (mul_eq_zero.mp he).resolve_left (neg_ne_zero.mpr (by simpa using hz 0 le_rfl))

def edgeQuadraticA (r L : ℝ) := 27*(upper r-L)^2
def edgeQuadraticB (r L : ℝ) :=
  -4*(27*L^2+18*L*r^3+90*L*r^2+216*L*r+r^6+6*r^5+39*r^4+152*r^3+288*r^2)
def edgeQuadraticC (r L : ℝ) := 16*r^3*(2*L+r^3+6*r^2+12*r)
def edgeQuadratic (r L x : ℝ) :=
  edgeQuadraticA r L*x^2 + edgeQuadraticB r L*x + edgeQuadraticC r L

def zeroDiscriminant (r L x : ℝ) := -x*(x-4)*edgeQuadratic r L x

theorem zero_discr (r L x : ℝ) :
    (⟨1,-(3*x+4*r),-(x-4)*(r^2-3*x),-x*(x-4)*(x-L)⟩ : Cubic ℝ).discr =
      zeroDiscriminant r L x := by
  unfold Cubic.discr zeroDiscriminant edgeQuadratic edgeQuadraticA edgeQuadraticB edgeQuadraticC upper
  dsimp
  ring

theorem edge_discr (r L : ℝ) :
    edgeQuadraticB r L ^ 2 - 4*edgeQuadraticA r L*edgeQuadraticC r L =
      16*(27*L+r^3-9*r^2)*(3*L+r^3+7*r^2+16*r)^3 := by
  unfold edgeQuadraticA edgeQuadraticB edgeQuadraticC upper
  ring

theorem edge_at_four (r L : ℝ) :
    edgeQuadratic r L 4 = -256*(L-4)*(r+3)^3 := by
  unfold edgeQuadratic edgeQuadraticA edgeQuadraticB edgeQuadraticC upper
  ring

theorem edge_flat (r x : ℝ) :
    edgeQuadratic r 4 x = (r+2)^3*(x-4)*(27*(r+2)*x-4*r^3) := by
  unfold edgeQuadratic edgeQuadraticA edgeQuadraticB edgeQuadraticC upper
  ring

theorem edge_cubic (r x : ℝ) :
    edgeQuadratic r (cubic r) x = ((r+6)^3*x-20*r^3-72*r^2)^2/27 := by
  unfold edgeQuadratic edgeQuadraticA edgeQuadraticB edgeQuadraticC upper cubic
  ring

def bandCubic (r L : ℝ) : Cubic ℝ :=
  ⟨8*(2*L+r^3+6*r^2+12*r),
    (r^2-12)^2-32*r-(48+8*r)*L, 2*(4-L)*(r^2-12), (4-L)^2⟩

def bandDiscriminant (r L s : ℝ) := (centre r s-L)^2 - 4*radicand r s

theorem dual_discr (r L s : ℝ) :
    (dualMiddle r L s)^2 - 4*(1-s)^3*(4*L-4*r^2*s) = bandDiscriminant r L s := by
  unfold dualMiddle bandDiscriminant centre radicand
  ring

theorem dual_link {r s : ℝ} (hr : 0 ≤ r) (hs : s ≤ 1) (L : ℝ) :
    bandDiscriminant r L s = (centre r s-L)^2 - 4*link r s ^2 := by
  rw [link_sq hr hs, bandDiscriminant]

theorem dual_square (r L s z : ℝ) :
    (2*(1-s)^3*z + dualMiddle r L s)^2 - bandDiscriminant r L s =
      4*(1-s)^3 * dualCurve r L s z := by
  rw [← dual_discr]
  unfold dualCurve
  ring

theorem dual_inverse {s : ℝ} (hs : s ≠ 1) (r L w : ℝ) :
    dualCurve r L s ((w-dualMiddle r L s)/(2*(1-s)^3)) = 0 ↔
      w^2 = bandDiscriminant r L s := by
  have h : 1-s ≠ 0 := sub_ne_zero.mpr hs.symm
  have he := dual_square r L s ((w-dualMiddle r L s)/(2*(1-s)^3))
  rw [mul_div_cancel₀ _ (by positivity : 2*(1-s)^3 ≠ 0), sub_add_cancel] at he
  rw [← sub_eq_zero (a := w^2), he, mul_eq_zero, or_iff_right (by positivity : 4*(1-s)^3 ≠ 0)]

theorem band_coeffs (r L s : ℝ) :
    bandDiscriminant r L s = (bandCubic r L).a*s^3 + (bandCubic r L).b*s^2 +
      (bandCubic r L).c*s + (bandCubic r L).d := by
  unfold bandDiscriminant centre radicand bandCubic
  dsimp
  ring

theorem band_discr (r L : ℝ) :
    (bandCubic r L).discr = 256*(L-4)^2*(27*L+r^3-9*r^2)*(upper r-L)^3 := by
  unfold bandCubic Cubic.discr upper
  dsimp
  ring

def bandModel (P : Cubic ℝ) : WeierstrassCurve ℝ :=
  ⟨0,P.b,0,P.a*P.c,P.a^2*P.d⟩

theorem band_rescale (r L s w : ℝ) :
    let P := bandCubic r L
    (P.a*w)^2 - ((P.a*s)^3+P.b*(P.a*s)^2+P.a*P.c*(P.a*s)+P.a^2*P.d) =
      P.a^2*(w^2-bandDiscriminant r L s) := by
  rw [band_coeffs]
  dsimp
  ring

theorem band_model_discr (P : Cubic ℝ) :
    (bandModel P).Δ = 16*P.a^2*P.discr := by
  unfold WeierstrassCurve.Δ WeierstrassCurve.b₂ WeierstrassCurve.b₄ WeierstrassCurve.b₆
    WeierstrassCurve.b₈ bandModel Cubic.discr
  dsimp
  ring

theorem band_elliptic {r L : ℝ} (hr : 0 ≤ r) (hL : lower r < L)
    (hH : L < upper r) (h : L ≠ 4) : (bandModel (bandCubic r L)).IsElliptic := by
  have hc : cubic r ≤ lower r := by
    unfold lower
    split
    · exact le_rfl
    unfold cubic
    linarith only [show 0 ≤ (r-6)^2*(r+3) by positivity]
  have hp : 0 < L := by
    unfold lower at hL
    split at hL
    · have : 0 < 9-r := by linarith
      exact lt_of_le_of_lt (by unfold cubic; positivity) hL
    linarith
  have ha : 0 < (bandCubic r L).a := by simp only [bandCubic]; positivity
  have hd : 0 < 27*L+r^3-9*r^2 := by unfold cubic at hc; linarith
  have he : 0 < upper r-L := sub_pos.mpr hH
  have hf := sub_ne_zero.mpr h
  constructor
  rw [isUnit_iff_ne_zero, band_model_discr, band_discr]
  positivity

end PolynomialEigenfunctionZeros

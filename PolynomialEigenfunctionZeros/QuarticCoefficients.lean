module

public import PolynomialEigenfunctionZeros.Operator
public import Mathlib.Tactic.FieldSimp

/-! Exact conjugation in the critical window. The extra dilation w allows the
same identity to cover a further zoom about the regular singular point. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros.Quartic

variable {K : Type*} [Field K] [CharZero K]

def potential (κ x : K) := (256*x^2 + 32*κ*x)/3

def mass (h κ : K) := 6/h^3 + κ/h

def center (h a : K) := 4/h^9 - 12*a/h^6

def parameter (a : K) := a-1/2

def shift (a : K) := 4*parameter a*(parameter a-1)

def position (h w z : K) := 4-12*h^2*w*z

def constantTerm (h a κ : K) := -2*a*h*(2*a*h+2*κ+h)/3

def linearTerm (h a κ : K) :=
  32*κ/3 + (36*a+92/3)*h + κ^2*h^2 + (4*a+3)*κ*h^3 + (4*a^2+2*a-2)*h^4

def quadraticTerm (h κ s : K) :=
  256/3 + 4*κ*h^2 - 50*h^3 + 12*h^6 + (-44+36*h^3)*s + 12*s^2

def offset (h a κ x : K) :=
  constantTerm h a κ + x*linearTerm h a κ + x^2*quadraticTerm h κ (h^2*x)

def driftZero (h a κ : K) := -12*a + h*constantTerm h a κ

def driftOne (h a κ : K) :=
  28*κ*h/3 + (36*a+94/3)*h^2 + κ^2*h^3 + (4*a+3)*κ*h^4 + (4*a^2+2*a-2)*h^5

def drift (h a κ x : K) :=
  driftZero h a κ + x*driftOne h a κ +
  x^2*(136*h+8*κ*h^3-64*h^4+12*h^7) + x^3*(-96*h^3+72*h^6) + 36*x^4*h^5

def diffusion (h κ w z : K) :=
  -z*(1-3*h^2*w*z)*(12 + 4*κ*h^2/3 - 2*h^3/3 -
      (16-12*h^3)*h^2*w*z + 12*(h^2*w*z)^2)

def dispersion (h w z : K) := 4/3*h^3*z^2*(1-3*h^2*w*z)^2

def residual (h a κ w L z y y₁ y₂ y₃ : K) :=
  dispersion h w z*y₃ + diffusion h κ w z*y₂ + drift h a κ (w*z)*y₁ +
    (w*offset h a κ (w*z)-L)*y

theorem limiting_residual (a κ w L z y y₁ y₂ y₃ : K) :
    residual 0 a κ w L z y y₁ y₂ y₃ =
      -12*(z*y₂+a*y₁) + (w*potential κ (w*z)-L)*y := by
  simp only [residual,dispersion,diffusion,drift,driftZero,driftOne,offset,
    constantTerm,linearTerm,quadraticTerm,potential]
  ring

set_option maxHeartbeats 3800000 in
theorem conjugation (h a κ w E z y y₁ y₂ y₃ : K) (hh : h ≠ 0) :
    let x := position h w z
    let r := -w/h
    let s := -12*h^2*w
    let D := 1/h^3
    let m := mass h κ
    residual h a κ w (w*E) z y (r*y+s*y₁)
      (r^2*y+2*r*s*y₁+s^2*y₂) (r^3*y+3*r^2*s*y₁+3*r*s^2*y₂+s^3*y₃) =
      w*h^5*(third x*y₃ + second D m x*y₂ + first D m (parameter a) (shift a) x*y₁ +
        (D^3*x-(center h a+E/h^5))*y) := by
  simp only [position,mass,residual,dispersion,diffusion,drift,driftZero,driftOne,offset,
    constantTerm,linearTerm,quadraticTerm,third,second,first,center,shift,parameter]
  field_simp
  ring

end PolynomialEigenfunctionZeros.Quartic

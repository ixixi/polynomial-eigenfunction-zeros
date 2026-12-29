module

public import PolynomialEigenfunctionZeros.FiveSharp

/-! Coefficients in the critical family with a continuous parameter. -/
@[expose] public section
noncomputable section
namespace PolynomialEigenfunctionZeros

theorem arbitrary_descent (D m e t k : ℝ) :
    fiveDownY D ((m+1)/2) (1+m/2) 1 1 (fiveShift D m e t) k =
      downY D m e t k - 16*k*e*(e-1) := by
  unfold fiveDownY fiveShift downY
  ring

theorem alpha_descent (D m α k : ℝ) :
    fiveDownY D ((m+1)/2) (1+m/2) 1 1 (fiveAlphaShift D m α) (k+1) =
      16*(k+1)*(k+α)*(3*D+m+α+1/2-k) := by
  unfold fiveDownY fiveAlphaShift
  ring

theorem arbitrary_diagonal (D m e t k : ℝ) :
    fiveDiagY D ((m+1)/2) (1+m/2) 1 1 (fiveShift D m e t) k =
      4*D^3 + (m^2-12*D^2+(1+4*e)*m+(12*e-6)*D-2+10*e+t)*k
        + (24*D+4*m+10)*k^2 - 8*k^3 := by
  unfold fiveDiagY fiveDiagX fiveShift fiveUp
  ring

end PolynomialEigenfunctionZeros

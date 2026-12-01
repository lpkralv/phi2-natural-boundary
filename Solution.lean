module

public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.NumberTheory.LSeries.RiemannZeta
-- Use the same public imports as Challenge so the statements synthesize the same instances.
import Phi2NB

public section

noncomputable section

open Complex Filter Topology Set Metric ComplexConjugate MeasureTheory

/-!
# Proofs of the Goldbach series statements

The definitions and statement signatures mirror `Challenge.lean`. Each proof
applies the corresponding theorem in `Phi2NB`.
The `tsum` formulas use Lean's totalized sum. The integral formulas use Bochner integrals,
which agree with the ordinary Mellin and contour integrals on their integrability domains.
-/

namespace Phi2Palomar

/-- The open half-plane `Re s > a`. -/
@[expose] def halfPlane (a : ℝ) : Set ℂ := {s | a < s.re}

/-- The open half-plane `Re s > 1`. -/
abbrev HH : Set ℂ := halfPlane 1

/-- The vertical line `Re s = 1`. -/
@[expose] def lineOne : Set ℂ := {s | s.re = 1}

/-- The zeros of the Riemann zeta function in the open strip `0 < Re ρ < 1`. -/
@[expose] def NontrivialZeros : Set ℂ := {ρ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1}

/-- The multiplicity of a zeta zero, given by its meromorphic order as a natural number. -/
@[expose] def zetaMult (ρ : ℂ) : ℕ := ((meromorphicOrderAt riemannZeta ρ).untopD 0).toNat

/-- Punctured product limit. As `s` tends to `a` through `s ≠ a`, `(s - a) f(s)` tends to `c`.
For a meromorphic germ of order `-1`, this is its Laurent residue. The predicate asserts only the limit. -/
@[expose] def HasResidue (f : ℂ → ℂ) (a c : ℂ) : Prop :=
  Tendsto (fun s => (s - a) * f s) (𝓝[≠] a) (𝓝 c)

/-- No meromorphic function on any disc centred at `z₀` agrees with `F` on the overlap
with `U` outside a set with no accumulation point in the overlap. -/
@[expose] def NoMeromorphicExtensionAt (F : ℂ → ℂ) (U : Set ℂ) (z₀ : ℂ) : Prop :=
  ∀ r : ℝ, 0 < r → ¬ ∃ f : ℂ → ℂ, MeromorphicOn f (ball z₀ r) ∧
    f =ᶠ[codiscreteWithin (ball z₀ r ∩ U)] F

/-- At each point of `L` there is no local meromorphic extension of `F` agreeing
codiscretely on the overlap with `U`. Use this with a meromorphic `F` on `U` and a specified boundary `L`. -/
@[expose] def IsNaturalBoundary (F : ℂ → ℂ) (U L : Set ℂ) : Prop :=
  ∀ z₀ ∈ L, NoMeromorphicExtensionAt F U z₀

/-- The ordered double Dirichlet series weighted by the von Mangoldt function `Λ`,
used on `Re s > 2`. Terms with a zero index vanish since `Λ(0) = 0`. -/
@[expose] def Phi2 (s : ℂ) : ℂ :=
  ∑' mn : ℕ × ℕ, ((ArithmeticFunction.vonMangoldt mn.1 : ℝ) : ℂ) *
    ((ArithmeticFunction.vonMangoldt mn.2 : ℝ) : ℂ) * (((mn.1 + mn.2 : ℕ) : ℂ)) ^ (-s)

/-- The set consisting of `2` and `1 + ρ` for every nontrivial zeta zero `ρ`.
Under RH this is the exact pole set in the continuation half-plane `Re s > 1`. -/
@[expose] def phi2Poles : Set ℂ := {2} ∪ {s | ∃ ρ ∈ NontrivialZeros, s = 1 + ρ}

/-- The assignment on the RH pole catalogue `phi2Poles`, given by `v(2) = 1`
and `v(1 + ρ) = -2m(ρ)/ρ`. -/
@[expose] def HasPhi2Residues (v : ℂ → ℂ) : Prop :=
  v 2 = 1 ∧ ∀ ρ ∈ NontrivialZeros, v (1 + ρ) = -(2 * (zetaMult ρ : ℂ)) / ρ

/-- The Dirichlet series over ordered `r`-tuples weighted by the product of their von Mangoldt
values and divided by the sum of their entries to the power `s`. Used on `Re s > r`. -/
@[expose] def PhiR (r : ℕ) (s : ℂ) : ℂ :=
  ∑' k : Fin r → ℕ, (∏ i, ((ArithmeticFunction.vonMangoldt (k i) : ℝ) : ℂ)) *
    (((∑ i, k i : ℕ) : ℂ)) ^ (-s)

/-- The vertical line `Re s = a`. -/
@[expose] def lineAt (a : ℝ) : Set ℂ := {s | s.re = a}

/-- The polynomial `P_j(s) = (s-1)⋯(s-j)`, with the empty product equal to one. -/
@[expose] def polyP (j : ℕ) (s : ℂ) : ℂ := ∏ l ∈ Finset.Icc 1 j, (s - (l : ℂ))

/-- The set consisting of `r` and `r - 1 + ρ` for every nontrivial zeta zero `ρ`.
Under RH and for `r ≥ 2` this is the exact pole set in the continuation half-plane `Re s > r - 1`. -/
@[expose] def phiRPoles (r : ℕ) : Set ℂ := {(r : ℂ)} ∪ {s | ∃ ρ ∈ NontrivialZeros, s = ((r : ℂ) - 1) + ρ}

/-- The assignment on the RH pole catalogue `phiRPoles r`, given by `v(r) = 1/(r-1)!`
and `v(r - 1 + ρ) = -r m(ρ) Γ(ρ)/Γ(ρ + r - 1)`. -/
@[expose] def HasPhiRResidues (r : ℕ) (v : ℂ → ℂ) : Prop :=
  v (r : ℂ) = 1 / ((r - 1).factorial : ℂ) ∧
  ∀ ρ ∈ NontrivialZeros,
    v (((r : ℂ) - 1) + ρ) = -((r : ℂ) * (zetaMult ρ : ℂ)) * Gamma ρ / Gamma (ρ + ((r : ℂ) - 1))

/-- The totalized quotient `-ζ′/ζ`, interpreted as the negative logarithmic derivative
where ζ is regular and nonzero. -/
@[expose] def negLogDerivZeta (z : ℂ) : ℂ := -(deriv riemannZeta z / riemannZeta z)

section
open Real
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- `I` times the Bochner integral of `t ↦ f(σ + it)` on ℝ. -/
@[expose] noncomputable def VerticalIntegral (f : ℂ → E) (σ : ℝ) : E :=
    I • ∫ t : ℝ, f (σ + t * I)

/-- The same vertical integral divided by `2πi`. -/
noncomputable abbrev VerticalIntegral' (f : ℂ → E) (σ : ℝ) : E :=
    (1 / (2 * π * I)) • VerticalIntegral f σ

end

namespace Paper2

/-- For each `δ > 0`, only finitely many nontrivial zeros satisfy `Re ρ > 1/2 + δ`. -/
@[expose] def Hinf : Prop := ∀ δ : ℝ, 0 < δ → {ρ | ρ ∈ NontrivialZeros ∧ 1 / 2 + δ < ρ.re}.Finite

/-- The number of nontrivial zeros with ordinates in `(0, t]`, counted with multiplicity. -/
@[expose] def Nzero (t : ℝ) : ℝ :=
  ∑ᶠ ρ ∈ {ρ : ℂ | ρ ∈ NontrivialZeros ∧ 0 < ρ.im ∧ ρ.im ≤ t}, (zetaMult ρ : ℝ)

/-- The unit-interval zero count bound `N(t+1) - N(t) ≤ C₁ log(t+3)` for every `t ≥ 0`.
This is paper (Z1), the local zero-count bound. The asymptotic for `N(t)` is the first conjunct of `Z2`. -/
@[expose] def RiemannVonMangoldt : Prop :=
  ∃ C₁ : ℝ, ∀ t : ℝ, 0 ≤ t → Nzero (t + 1) - Nzero t ≤ C₁ * Real.log (t + 3)

/-- The uniform local expansion of `ζ′/ζ` in `-1 ≤ Re z ≤ 2`, `|Im z| ≥ 2`, at
points where `ζ(z) ≠ 0`. The sum uses zeros within one unit of `Im z` and the error is `O(log |Im z|)`. -/
@[expose] def LogDerivZetaLocal : Prop :=
  ∃ C : ℝ, ∀ z : ℂ, -1 ≤ z.re → z.re ≤ 2 → 2 ≤ |z.im| → riemannZeta z ≠ 0 →
    ‖deriv riemannZeta z / riemannZeta z -
        ∑ᶠ ρ ∈ {ρ : ℂ | ρ ∈ NontrivialZeros ∧ |ρ.im - z.im| ≤ 1}, (zetaMult ρ : ℂ) / (z - ρ)‖ ≤
      C * Real.log |z.im|

/-- The gap bound of paper (Z2). At sufficiently large heights `t`, a zero ordinate
is within `a / log log log t` of `t`. -/
@[expose] def LittlewoodGap : Prop :=
  ∃ a : ℝ, ∀ᶠ t in atTop, ∃ ρ ∈ NontrivialZeros,
    |ρ.im - t| < a / Real.log (Real.log (Real.log t))

/-- The supremum of the real parts of nontrivial zeta zeros. -/
@[expose] def Bsup : ℝ := sSup (re '' NontrivialZeros)

/-- The zero symmetries from §2 of the paper. Conjugation and reflection across the critical
line preserve zeros and their multiplicities. -/
@[expose] def Z1 : Prop :=
  ∀ ρ ∈ NontrivialZeros,
    (conj ρ ∈ NontrivialZeros ∧ zetaMult (conj ρ) = zetaMult ρ) ∧
      (1 - conj ρ ∈ NontrivialZeros ∧ zetaMult (1 - conj ρ) = zetaMult ρ)

/-- The first conjunct is the Riemann–von Mangoldt asymptotic with logarithmic error.
The second is the unit-interval count bound `RiemannVonMangoldt`, which is paper (Z1). -/
@[expose] def Z2 : Prop :=
  (∃ C : ℝ, ∀ᶠ t in atTop,
      |Nzero t - (t / (2 * Real.pi) * Real.log (t / (2 * Real.pi)) - t / (2 * Real.pi))| ≤
        C * Real.log t) ∧
    ∃ C₁ : ℝ, ∀ t : ℝ, 0 ≤ t → Nzero (t + 1) - Nzero t ≤ C₁ * Real.log (t + 3)

/-- The local logarithmic derivative estimate `LogDerivZetaLocal`, in the H∞ premises. -/
@[expose] def Z3 : Prop :=
  ∃ C : ℝ, ∀ z : ℂ, -1 ≤ z.re → z.re ≤ 2 → 2 ≤ |z.im| → riemannZeta z ≠ 0 →
    ‖deriv riemannZeta z / riemannZeta z -
        ∑ᶠ ρ ∈ {ρ : ℂ | ρ ∈ NontrivialZeros ∧ |ρ.im - z.im| ≤ 1}, (zetaMult ρ : ℂ) / (z - ρ)‖ ≤
      C * Real.log |z.im|

/-- The same zero ordinate gap estimate as `LittlewoodGap`, paper (Z2), in the H∞ premises. -/
@[expose] def ZLittlewood : Prop :=
  ∃ a : ℝ, ∀ᶠ t in atTop, ∃ ρ ∈ NontrivialZeros,
    |ρ.im - t| < a / Real.log (Real.log (Real.log t))

end Paper2

namespace Phi2Proof

/-- The exponential sum `∑' n, Λ(n) exp(-n*t)`, used for `t > 0`. -/
@[expose] def FL (t : ℝ) : ℝ := ∑' n : ℕ, ArithmeticFunction.vonMangoldt n * Real.exp (-((n : ℝ) * t))

/-- The difference `FL(t) - 1/t`. -/
@[expose] def hL (t : ℝ) : ℝ := FL t - 1 / t

/-- The Mellin integral of `FL` over `(1, ∞)`. -/
@[expose] def e1L (z : ℂ) : ℂ := ∫ t in Ioi (1 : ℝ), (FL t : ℂ) * (t : ℂ) ^ (z - 1)

/-- The Mellin integral of `FL²` over `(1, ∞)`. -/
@[expose] def E2L (s : ℂ) : ℂ := ∫ t in Ioi (1 : ℝ), ((FL t ^ 2 : ℝ) : ℂ) * (t : ℂ) ^ (s - 1)

/-- The Mellin integral of `hL²` over `(0, 1]`. -/
@[expose] def RrL (s : ℂ) : ℂ := ∫ t in Ioc (0 : ℝ) 1, ((hL t ^ 2 : ℝ) : ℂ) * (t : ℂ) ^ (s - 1)

/-- The Mellin formula for the Φ₂ remainder, holomorphic on `Re s > 1` under RH. -/
@[expose] def Hphi2 (s : ℂ) : ℂ := (E2L s - 2 * e1L (s - 1) + RrL s) * (Gamma s)⁻¹

/-- The meromorphic term `2(-ζ′/ζ)(s-1)/(s-1) - 1/(Γ(s)(s-2))`. -/
@[expose] def phi2Main (s : ℂ) : ℂ := 2 * negLogDerivZeta (s - 1) / (s - 1) - 1 / (Gamma s * (s - 2))

/-- The formula `phi2Main + Hphi2`, which under RH continues Φ₂ meromorphically to `Re s > 1`. -/
@[expose] def Phi2c (s : ℂ) : ℂ := phi2Main s + Hphi2 s

/-- The inverse Mellin integrand `t^{-w} Γ(w) (-ζ′/ζ)(w)`. -/
@[expose] def kernelL (t : ℝ) (w : ℂ) : ℂ := (t : ℂ) ^ (-w) * (Gamma w * negLogDerivZeta w)

/-- The zero weight `m(ρ) Γ(ρ)`. -/
@[expose] def zeroCoef (ρ : ℂ) : ℂ := (zetaMult ρ : ℂ) * Gamma ρ

/-- The sum of the zero weights times `t^{-ρ}` over all distinct nontrivial zeros. -/
@[expose] def zeroSum (t : ℝ) : ℂ := ∑' ρ : NontrivialZeros, zeroCoef ρ * (t : ℂ) ^ (-(ρ : ℂ))

/-- The Cauchy transform summing the product of zero weights over ordered pairs,
with denominator `s - ρ - ρ′`. -/
@[expose] def cauchyT (s : ℂ) : ℂ :=
  ∑' p : NontrivialZeros × NontrivialZeros, zeroCoef p.1 * zeroCoef p.2 / (s - p.1 - p.2)

/-- The ordered pairs of nontrivial zeros with sum `1 + iτ`. -/
@[expose] def pairIdx (τ : ℝ) : Type := {p : NontrivialZeros × NontrivialZeros // (p.1 : ℂ) + p.2 = 1 + τ * I}

/-- The sum of products of zero weights over pairs with sum `1 + iτ`. -/
@[expose] def pairAtom (τ : ℝ) : ℂ := ∑' p : pairIdx τ, zeroCoef p.1.1 * zeroCoef p.1.2

open Paper2

/-- Under RH, `Phi2c` is meromorphic on `Re s > 1` and equals Φ₂ pointwise on
`Re s > 2`. At each point of `phi2Poles` it has order `-1` and the nonzero residue specified by
`HasPhi2Residues`. It is analytic elsewhere in the continuation half-plane. -/
theorem phi2_continuation (hRH : RiemannHypothesis) :
    MeromorphicOn Phi2c HH ∧ EqOn Phi2c Phi2 (halfPlane 2) ∧
      AnalyticOnNhd ℂ Phi2c (HH \ phi2Poles) ∧
      (∀ α ∈ phi2Poles, meromorphicOrderAt Phi2c α = -1) ∧
      ∃ res : ℂ → ℂ, (∀ α ∈ phi2Poles, HasResidue Phi2c α (res α)) ∧ HasPhi2Residues res ∧
        ∀ α ∈ phi2Poles, res α ≠ 0 := by
  exact GoldbachBoundaries.Phi2Proof.phi2_continuation hRH

/-- Under RH, the remainder `Hphi2` is holomorphic on `Re s > 1`. -/
theorem differentiableOn_Hphi2 (hRH : RiemannHypothesis) : DifferentiableOn ℂ Hphi2 HH := by
  exact GoldbachBoundaries.Phi2Proof.differentiableOn_Hphi2 hRH

/-- Assume RH, `RiemannVonMangoldt`, and `LogDerivZetaLocal`.
For every real `τ`, including zero, the limit as `η ↓ 0` of `η * Hphi2 (1 + iτ + η)`
is the pair atom divided by `Γ(1 + iτ)`. -/
theorem tendsto_eta_Hphi2 (hRH : RiemannHypothesis) (hRvM : RiemannVonMangoldt) (hLD : LogDerivZetaLocal) (τ : ℝ) :
    Tendsto (fun η : ℝ => (η : ℂ) * Hphi2 (1 + τ * I + η)) (𝓝[>] 0)
      (𝓝 (pairAtom τ / Gamma (1 + τ * I))) := by
  exact GoldbachBoundaries.Phi2Proof.tendsto_eta_Hphi2 hRH hRvM hLD τ

end Phi2Proof

namespace PhiRProof

open Phi2Proof Paper2

/-- The binomial coefficient `r(r-1)/2` multiplying the shifted Φ₂ term. -/
@[expose] def cC (r : ℕ) : ℝ := (r : ℝ) * ((r : ℝ) - 1) / 2

/-- The coefficient `-r(r-2)` of the term with the shifted logarithmic derivative. -/
@[expose] def cB (r : ℕ) : ℝ := -((r : ℝ) * ((r : ℝ) - 2))

/-- The coefficient `(r - 1)(r - 2)/2` of the standalone `t^(-r)` term in the
decomposition using `FL²` and `FL`. -/
@[expose] def cA (r : ℕ) : ℝ := ((r : ℝ) - 1) * ((r : ℝ) - 2) / 2

/-- Subtract `cC r * FL t ^ 2 / t ^ (r - 2)`, `cB r * FL t / t ^ (r - 1)`, and
`cA r / t ^ r` from `FL t ^ r`, with natural exponents. -/
@[expose] def QR (r : ℕ) (t : ℝ) : ℝ :=
  FL t ^ r - cC r * FL t ^ 2 / t ^ (r - 2) - cB r * FL t / t ^ (r - 1) - cA r / t ^ r

/-- The Mellin integral of `QR` over `(0, 1]`. -/
@[expose] def JR (r : ℕ) (s : ℂ) : ℂ := ∫ t in Ioc (0 : ℝ) 1, (QR r t : ℂ) * (t : ℂ) ^ (s - 1)

/-- The Mellin integral of `FL^r` over `(1, ∞)`. -/
@[expose] def ER (r : ℕ) (s : ℂ) : ℂ := ∫ t in Ioi (1 : ℝ), ((FL t ^ r : ℝ) : ℂ) * (t : ℂ) ^ (s - 1)

/-- The sum of those two Mellin integrals with the shifted `E2L` and `e1L` terms subtracted. -/
@[expose] def KR (r : ℕ) (s : ℂ) : ℂ :=
  JR r s + ER r s - (cC r : ℂ) * E2L (s - r + 2) - (cB r : ℂ) * e1L (s - r + 1)

/-- The coefficient `C(r,2) Γ(s-r+2)/Γ(s)` of the shifted Φ₂ continuation. -/
@[expose] def phiRCoef (r : ℕ) (s : ℂ) : ℂ := (cC r : ℂ) * Gamma (s - r + 2) * (Gamma s)⁻¹

/-- The remaining terms in the Φ_r continuation, involving the logarithmic derivative,
the pole term at `r`, and the Mellin remainder. -/
@[expose] def phiRRest (r : ℕ) (s : ℂ) : ℂ :=
  ((cB r : ℂ) * Gamma (s - r + 1) * negLogDerivZeta (s - r + 1) + (cA r : ℂ) / (s - r) + KR r s) *
    (Gamma s)⁻¹

/-- The formula `phiRCoef r s * Phi2c (s - r + 2) + phiRRest r s`, which under RH
and `r ≥ 2` continues Φ_r meromorphically to `Re s > r - 1`. -/
@[expose] def PhiRc (r : ℕ) (s : ℂ) : ℂ := phiRCoef r s * Phi2c (s - r + 2) + phiRRest r s

/-- Under RH and for `r ≥ 2`, `PhiRc r` is meromorphic on `Re s > r - 1`
and equals Φ_r pointwise on `Re s > r`. At each point of `phiRPoles r` it has order `-1` and the
nonzero residue specified by `HasPhiRResidues`. It is analytic elsewhere in the continuation half-plane. -/
theorem phiR_continuation (hRH : RiemannHypothesis) {r : ℕ} (hr : 2 ≤ r) :
    MeromorphicOn (PhiRc r) (halfPlane ((r : ℝ) - 1)) ∧ EqOn (PhiRc r) (PhiR r) (halfPlane r) ∧
      AnalyticOnNhd ℂ (PhiRc r) (halfPlane ((r : ℝ) - 1) \ phiRPoles r) ∧
      (∀ α ∈ phiRPoles r, meromorphicOrderAt (PhiRc r) α = -1) ∧
      ∃ res : ℂ → ℂ, (∀ α ∈ phiRPoles r, HasResidue (PhiRc r) α (res α)) ∧ HasPhiRResidues r res ∧
        ∀ α ∈ phiRPoles r, res α ≠ 0 := by
  exact GoldbachBoundaries.PhiRProof.phiR_continuation hRH hr

/-- Assume RH, `RiemannVonMangoldt`, and `LogDerivZetaLocal`.
For real `τ ≠ 0`, the limit as `η ↓ 0` of `η * Phi2c (1 + iτ + η)` is the pair atom
divided by `Γ(1 + iτ)`. -/
theorem tendsto_eta_Phi2c (hRH : RiemannHypothesis) (hRvM : RiemannVonMangoldt) (hLD : LogDerivZetaLocal) {τ : ℝ} (hτ : τ ≠ 0) :
    Tendsto (fun η : ℝ => (η : ℂ) * Phi2c (1 + τ * I + η)) (𝓝[>] 0)
      (𝓝 (pairAtom τ / Gamma (1 + τ * I))) := by
  exact GoldbachBoundaries.PhiRProof.tendsto_eta_Phi2c hRH hRvM hLD hτ

end PhiRProof

namespace Phi2HInf

open Paper2 Phi2Proof

/-- On each fixed vertical strip at large absolute height, the relative error in the
leading Stirling approximation for Gamma is bounded by `C/|Im z|`, using the principal logarithm. -/
@[expose] def StirlingStrip : Prop :=
  ∀ x₁ x₂ : ℝ, x₁ ≤ x₂ → ∃ C T₀ : ℝ, 0 ≤ C ∧
    ∀ z : ℂ, x₁ ≤ z.re → z.re ≤ x₂ → T₀ ≤ |z.im| →
      ‖Complex.Gamma z -
          Complex.exp ((z - 1 / 2) * Complex.log z - z + (1 / 2) * Complex.log (2 * (Real.pi : ℂ)))‖ ≤
        C / |z.im| *
          ‖Complex.exp ((z - 1 / 2) * Complex.log z - z + (1 / 2) * Complex.log (2 * (Real.pi : ℂ)))‖

/-- Zeta has no real zero in `(0, 1)`. The full development proves this separately. -/
@[expose] def ZetaNoZeroIoo : Prop := ∀ σ : ℝ, 0 < σ → σ < 1 → riemannZeta σ ≠ 0

/-- The value of the negative logarithmic derivative of zeta at zero. -/
@[expose] def c0 : ℂ := negLogDerivZeta 0

/-- The normalized inverse Mellin integral along `Re w = -1/2`. -/
@[expose] def V (x : ℝ) : ℂ := VerticalIntegral' (kernelL x) (-(1 / 2 : ℝ))

/-- The sum of single-zero contributions `m(ρ) Γ(ρ)/(s - ρ)`. -/
@[expose] def L (s : ℂ) : ℂ := ∑' ρ : NontrivialZeros, zeroCoef ρ / (s - ρ)

/-- The ordered-pair Cauchy transform `cauchyT`. -/
abbrev C := cauchyT

/-- The Mellin remainder of the regularized identity, with the two large-`t` integrals. -/
@[expose] def A (s : ℂ) : ℂ := E2L s - 2 * e1L (s - 1) +
  ∫ x in Ioc (0 : ℝ) 1, ((c0 + V x) ^ 2 - 2 * zeroSum x * V x) * (x : ℂ) ^ (s - 1)

/-- The single-zero and leading pole part of the regularized continuation. -/
@[expose] def M0 (s : ℂ) : ℂ := phi2Main s - 2 * c0 * L s / Gamma s

/-- The right-hand side of the paper's regularized identity. Under `Hinf`, `Z1`, `Z2`,
`Z3`, and `StirlingStrip`, this formula continues Φ₂ meromorphically to `Re s > 1`. -/
@[expose] def Phi2cHInf (s : ℂ) : ℂ := M0 s + (C s + A s) / Gamma s

/-- The ordered pairs of nontrivial zeros with sum `s`. -/
@[expose] def collisionIdx (s : ℂ) := {p : NontrivialZeros × NontrivialZeros //
  (p.1 : ℂ) + p.2 = s}

/-- The sum of products of zero weights over pairs with sum `s`, counted in order. -/
@[expose] def collisionAtom (s : ℂ) : ℂ :=
  ∑' p : collisionIdx s, zeroCoef p.1.1 * zeroCoef p.1.2

/-- Assume `Hinf`, `Z1`, `Z2`, `Z3`, and `StirlingStrip`.
The explicit expression `Phi2cHInf` is meromorphic on `Re s > 1` and equals Φ₂ pointwise on `Re s > 2`. -/
theorem phi2_hinf_continuation (hH : Hinf) (hZ1 : Z1) (hZ2 : Z2) (hZ3 : Z3)
    (hStir : StirlingStrip) : MeromorphicOn Phi2cHInf HH ∧ EqOn Phi2cHInf Phi2 (halfPlane 2) := by
  exact GoldbachBoundaries.Phi2HInf.phi2_hinf_continuation hH hZ1 hZ2 hZ3 hStir

/-- Assume `Hinf`, `Z1`, `Z2`, `Z3`, `ZLittlewood`, and `StirlingStrip`.
There is a meromorphic continuation on `Re s > 1` equal to Φ₂ pointwise on `Re s > 2`.
Every meromorphic function on `Re s > 1` agreeing with Φ₂ codiscretely on `Re s > 2`
has natural boundary `Re s = 1`. -/
theorem phi2_hinf_natural_boundary (hH : Hinf) (hZ1 : Z1) (hZ2 : Z2) (hZ3 : Z3) (hL : ZLittlewood)
    (hStir : StirlingStrip) :
    (∃ F : ℂ → ℂ, MeromorphicOn F HH ∧ EqOn F Phi2 (halfPlane 2)) ∧
    (∀ F : ℂ → ℂ, MeromorphicOn F HH → F =ᶠ[codiscreteWithin (halfPlane 2)] Phi2 →
      IsNaturalBoundary F HH lineOne) := by
  exact GoldbachBoundaries.Phi2HInf.phi2_hinf_natural_boundary hH hZ1 hZ2 hZ3 hL hStir

/-- Assume `Hinf`, `Z1`, `Z2`, `Z3`, `ZLittlewood`, and `StirlingStrip`.
For `r ≥ 2`, there is a meromorphic continuation on `Re s > r - 1` equal to Φ_r pointwise on
`Re s > r`. Every meromorphic function on `Re s > r - 1` agreeing with Φ_r codiscretely on
`Re s > r` has natural boundary `Re s = r - 1`. -/
theorem phiR_hinf_natural_boundary (hH : Hinf) (hZ1 : Z1) (hZ2 : Z2) (hZ3 : Z3) (hL : ZLittlewood)
    (hStir : StirlingStrip) {r : ℕ} (hr : 2 ≤ r) :
    (∃ F : ℂ → ℂ, MeromorphicOn F (halfPlane ((r : ℝ) - 1)) ∧ EqOn F (PhiR r) (halfPlane r)) ∧
    (∀ F : ℂ → ℂ, MeromorphicOn F (halfPlane ((r : ℝ) - 1)) →
      F =ᶠ[codiscreteWithin (halfPlane r)] PhiR r →
      IsNaturalBoundary F (halfPlane ((r : ℝ) - 1)) (lineAt ((r : ℝ) - 1))) := by
  exact GoldbachBoundaries.Phi2HInf.phiR_hinf_natural_boundary hH hZ1 hZ2 hZ3 hL hStir hr

/-- Assume `Hinf`, `Z1`, `Z2`, `Z3`, `ZLittlewood`, and `StirlingStrip`.
Let `F` be meromorphic on `Re s > 1` and equal to Φ₂ pointwise on `Re s > 2`.
No meromorphic function on a positive-radius disc centred at `1 + iτ` for real `τ` agrees with
`F` at every analytic point of `F` in the right half-disc. -/
theorem phi2_hinf_natural_boundary_classical (hH : Hinf) (hZ1 : Z1) (hZ2 : Z2) (hZ3 : Z3) (hL : ZLittlewood)
    (hStir : StirlingStrip) (F : ℂ → ℂ) (hF : MeromorphicOn F HH) (hFΦ : EqOn F Phi2 (halfPlane 2))
    (τ ε : ℝ) (hε : 0 < ε) :
    ¬ ∃ g : ℂ → ℂ, MeromorphicOn g (ball (1 + τ * I) ε) ∧
      ∀ s ∈ ball (1 + τ * I) ε ∩ HH, AnalyticAt ℂ F s → g s = F s := by
  exact GoldbachBoundaries.Phi2HInf.phi2_hinf_natural_boundary_classical hH hZ1 hZ2 hZ3 hL hStir F hF hFΦ τ ε hε

/-- Assume `Hinf`, `Z1`, `Z2`, `Z3`, `ZLittlewood`, and `StirlingStrip`.
For `r ≥ 2`, let `F` be meromorphic on `Re s > r - 1` and equal to Φ_r pointwise on `Re s > r`.
No meromorphic function on a positive-radius disc centred at `r - 1 + iτ` for real `τ` agrees
with `F` at every analytic point of `F` in the right half-disc. -/
theorem phiR_hinf_natural_boundary_classical (hH : Hinf) (hZ1 : Z1) (hZ2 : Z2) (hZ3 : Z3) (hL : ZLittlewood)
    (hStir : StirlingStrip) {r : ℕ} (hr : 2 ≤ r) (F : ℂ → ℂ)
    (hF : MeromorphicOn F (halfPlane ((r : ℝ) - 1))) (hFΦ : EqOn F (PhiR r) (halfPlane r))
    (τ ε : ℝ) (hε : 0 < ε) :
    ¬ ∃ g : ℂ → ℂ, MeromorphicOn g (ball ((r : ℂ) - 1 + τ * I) ε) ∧
      ∀ s ∈ ball ((r : ℂ) - 1 + τ * I) ε ∩ halfPlane ((r : ℝ) - 1), AnalyticAt ℂ F s → g s = F s := by
  exact GoldbachBoundaries.Phi2HInf.phiR_hinf_natural_boundary_classical hH hZ1 hZ2 hZ3 hL hStir hr F hF hFΦ τ ε hε

/-- Assume `Hinf`, `Z1`, `Z2`, `Z3`, `StirlingStrip`, and `ZetaNoZeroIoo`.
If a nontrivial zero lies off the critical line, `1/2 < B < 1` and a nonempty finite set of zeros
attains `B`. The displayed atom at `2B` is positive and gives the positive residue of the explicit
expression `Phi2cHInf`, which has order `-1` and fails to be analytic at `2B`. -/
theorem phi2_hinf_pole_twoBsup (hH : Hinf) (hZ1 : Z1) (hZ2 : Z2) (hZ3 : Z3) (hStir : StirlingStrip)
    (hζ : ZetaNoZeroIoo) (hoff : ∃ ρ ∈ NontrivialZeros, ρ.re ≠ 1 / 2) :
    (1 / 2 < Bsup ∧ Bsup < 1) ∧
    ({ρ | ρ ∈ NontrivialZeros ∧ ρ.re = Bsup}.Finite ∧
      {ρ | ρ ∈ NontrivialZeros ∧ ρ.re = Bsup}.Nonempty) ∧
    (collisionAtom (2 * (Bsup : ℂ)) =
        ((∑' ρ : {ρ : NontrivialZeros // (ρ : ℂ).re = Bsup},
          ((zetaMult (ρ : ℂ) : ℝ) ^ 2 * ‖Gamma (ρ : ℂ)‖ ^ 2) : ℝ) : ℂ) ∧
      0 < (collisionAtom (2 * (Bsup : ℂ))).re ∧ (collisionAtom (2 * (Bsup : ℂ))).im = 0) ∧
    HasResidue Phi2cHInf (2 * (Bsup : ℂ))
      (collisionAtom (2 * (Bsup : ℂ)) / Gamma (2 * (Bsup : ℂ))) ∧
    (0 < (collisionAtom (2 * (Bsup : ℂ)) / Gamma (2 * (Bsup : ℂ))).re ∧
      (collisionAtom (2 * (Bsup : ℂ)) / Gamma (2 * (Bsup : ℂ))).im = 0) ∧
    meromorphicOrderAt Phi2cHInf (2 * (Bsup : ℂ)) = ((-1 : ℤ) : WithTop ℤ) ∧
    ¬ AnalyticAt ℂ Phi2cHInf (2 * (Bsup : ℂ)) := by
  exact GoldbachBoundaries.Phi2HInf.phi2_hinf_pole_twoBsup hH hZ1 hZ2 hZ3 hStir hζ hoff

/-- Assume `Hinf`, `Z1`, `Z2`, `Z3`, and `StirlingStrip`, and that a nontrivial zero lies off
the critical line. This is the pole, atom and residue statement for `Phi2cHInf` at `2B`, with real
zeta nonvanishing discharged. -/
theorem phi2_hinf_pole_twoBsup' (hH : Hinf) (hZ1 : Z1) (hZ2 : Z2) (hZ3 : Z3) (hStir : StirlingStrip)
    (hoff : ∃ ρ ∈ NontrivialZeros, ρ.re ≠ 1 / 2) :
    (1 / 2 < Bsup ∧ Bsup < 1) ∧
    ({ρ | ρ ∈ NontrivialZeros ∧ ρ.re = Bsup}.Finite ∧
      {ρ | ρ ∈ NontrivialZeros ∧ ρ.re = Bsup}.Nonempty) ∧
    (collisionAtom (2 * (Bsup : ℂ)) =
        ((∑' ρ : {ρ : NontrivialZeros // (ρ : ℂ).re = Bsup},
          ((zetaMult (ρ : ℂ) : ℝ) ^ 2 * ‖Gamma (ρ : ℂ)‖ ^ 2) : ℝ) : ℂ) ∧
      0 < (collisionAtom (2 * (Bsup : ℂ))).re ∧ (collisionAtom (2 * (Bsup : ℂ))).im = 0) ∧
    HasResidue Phi2cHInf (2 * (Bsup : ℂ))
      (collisionAtom (2 * (Bsup : ℂ)) / Gamma (2 * (Bsup : ℂ))) ∧
    (0 < (collisionAtom (2 * (Bsup : ℂ)) / Gamma (2 * (Bsup : ℂ))).re ∧
      (collisionAtom (2 * (Bsup : ℂ)) / Gamma (2 * (Bsup : ℂ))).im = 0) ∧
    meromorphicOrderAt Phi2cHInf (2 * (Bsup : ℂ)) = ((-1 : ℤ) : WithTop ℤ) ∧
    ¬ AnalyticAt ℂ Phi2cHInf (2 * (Bsup : ℂ)) := by
  exact GoldbachBoundaries.Phi2HInf.phi2_hinf_pole_twoBsup' hH hZ1 hZ2 hZ3 hStir hoff

/-- Assume `Hinf`, `Z1`, `Z2`, `Z3`, `StirlingStrip`, and `ZetaNoZeroIoo`, and that a
nontrivial zero lies off the critical line. If `MeromorphicOn F HH` and `F` agrees with Φ₂ codiscretely
on `Re s > 2`, then `F` has the same residue as `Phi2cHInf` and order `-1` at `2B`. -/
theorem phi2_hinf_pole_twoBsup_of_continuation (hH : Hinf) (hZ1 : Z1) (hZ2 : Z2) (hZ3 : Z3)
    (hStir : StirlingStrip) (hζ : ZetaNoZeroIoo) (hoff : ∃ ρ ∈ NontrivialZeros, ρ.re ≠ 1 / 2)
    (F : ℂ → ℂ) (hF : MeromorphicOn F HH) (hFΦ : F =ᶠ[codiscreteWithin (halfPlane 2)] Phi2) :
    HasResidue F (2 * (Bsup : ℂ)) (collisionAtom (2 * (Bsup : ℂ)) / Gamma (2 * (Bsup : ℂ))) ∧
    meromorphicOrderAt F (2 * (Bsup : ℂ)) = ((-1 : ℤ) : WithTop ℤ) := by
  exact GoldbachBoundaries.Phi2HInf.phi2_hinf_pole_twoBsup_of_continuation hH hZ1 hZ2 hZ3 hStir hζ hoff F hF hFΦ

/-- Assume `Hinf`, `Z1`, `Z2`, `Z3`, `StirlingStrip`, and `ZetaNoZeroIoo`.
RH is equivalent to `AnalyticAt ℂ Phi2cHInf x` at every real `x` in `(1, 2)`. -/
theorem phi2_hinf_rh_iff_no_real_pole (hH : Hinf) (hZ1 : Z1) (hZ2 : Z2) (hZ3 : Z3)
    (hStir : StirlingStrip) (hζ : ZetaNoZeroIoo) :
    RiemannHypothesis ↔ ∀ x : ℝ, 1 < x → x < 2 → AnalyticAt ℂ Phi2cHInf x := by
  exact GoldbachBoundaries.Phi2HInf.phi2_hinf_rh_iff_no_real_pole hH hZ1 hZ2 hZ3 hStir hζ

/-- Assume `Hinf`, `Z1`, `Z2`, `Z3`, and `StirlingStrip`.
RH is equivalent to `AnalyticAt ℂ Phi2cHInf x` at every real `x` in `(1, 2)`, with real zeta
nonvanishing discharged. -/
theorem phi2_hinf_rh_iff_no_real_pole' (hH : Hinf) (hZ1 : Z1) (hZ2 : Z2) (hZ3 : Z3)
    (hStir : StirlingStrip) :
    RiemannHypothesis ↔ ∀ x : ℝ, 1 < x → x < 2 → AnalyticAt ℂ Phi2cHInf x := by
  exact GoldbachBoundaries.Phi2HInf.phi2_hinf_rh_iff_no_real_pole' hH hZ1 hZ2 hZ3 hStir

/-- Assume `Hinf`, `Z1`, `Z2`, `Z3`, `StirlingStrip`, and `ZetaNoZeroIoo`.
If `MeromorphicOn F HH` and `F` agrees with Φ₂ codiscretely on `Re s > 2`, then RH is equivalent to
`F` having nonnegative meromorphic order at every real point of `(1, 2)`. -/
theorem phi2_hinf_rh_iff_no_real_pole_of_continuation (hH : Hinf) (hZ1 : Z1) (hZ2 : Z2) (hZ3 : Z3)
    (hStir : StirlingStrip) (hζ : ZetaNoZeroIoo)
    (F : ℂ → ℂ) (hF : MeromorphicOn F HH) (hFΦ : F =ᶠ[codiscreteWithin (halfPlane 2)] Phi2) :
    RiemannHypothesis ↔ ∀ x : ℝ, 1 < x → x < 2 → 0 ≤ meromorphicOrderAt F x := by
  exact GoldbachBoundaries.Phi2HInf.phi2_hinf_rh_iff_no_real_pole_of_continuation hH hZ1 hZ2 hZ3 hStir hζ F hF hFΦ

end Phi2HInf

open Paper2

/-- Assume RH, `RiemannVonMangoldt`, `LogDerivZetaLocal`, and `LittlewoodGap`.
There is a meromorphic continuation on `Re s > 1` that equals Φ₂ pointwise on `Re s > 2` and
has the indicated simple poles and nonzero residues. Every meromorphic function on `Re s > 1`
agreeing with Φ₂ codiscretely on `Re s > 2` has natural boundary `Re s = 1`. -/
theorem phi2_natural_boundary (hRH : RiemannHypothesis) (hRvM : RiemannVonMangoldt) (hLD : LogDerivZetaLocal) (hL : LittlewoodGap) :
    (∃ F : ℂ → ℂ, MeromorphicOn F HH ∧ EqOn F Phi2 (halfPlane 2) ∧
      AnalyticOnNhd ℂ F (HH \ phi2Poles) ∧
      (∀ α ∈ phi2Poles, meromorphicOrderAt F α = -1) ∧
      ∃ res : ℂ → ℂ, (∀ α ∈ phi2Poles, HasResidue F α (res α)) ∧ HasPhi2Residues res ∧
        ∀ α ∈ phi2Poles, res α ≠ 0) ∧
    (∀ F : ℂ → ℂ, MeromorphicOn F HH → F =ᶠ[codiscreteWithin (halfPlane 2)] Phi2 →
      IsNaturalBoundary F HH lineOne) := by
  exact GoldbachBoundaries.phi2_natural_boundary hRH hRvM hLD hL

/-- Assume RH, `RiemannVonMangoldt`, `LogDerivZetaLocal`, and `LittlewoodGap`.
Let `F` be meromorphic on `Re s > 1` and equal to Φ₂ pointwise on `Re s > 2`.
No meromorphic function on a positive-radius disc centred at `1 + iτ` for real `τ` agrees with
`F` pointwise on the entire right half-disc. -/
theorem phi2_natural_boundary_classical (hRH : RiemannHypothesis) (hRvM : RiemannVonMangoldt)
    (hLD : LogDerivZetaLocal) (hL : LittlewoodGap) (F : ℂ → ℂ) (hF : MeromorphicOn F HH)
    (hFΦ : EqOn F Phi2 (halfPlane 2)) (τ r : ℝ) (hr : 0 < r) :
    ¬ ∃ g : ℂ → ℂ, MeromorphicOn g (ball (1 + τ * I) r) ∧ EqOn g F (ball (1 + τ * I) r ∩ HH) := by
  exact GoldbachBoundaries.phi2_natural_boundary_classical hRH hRvM hLD hL F hF hFΦ τ r hr

/-- Assume RH, `RiemannVonMangoldt`, `LogDerivZetaLocal`, and `LittlewoodGap`.
For `r ≥ 2`, there is a meromorphic continuation on `Re s > r - 1` that equals Φ_r pointwise on
`Re s > r` and has the indicated simple poles and nonzero residues. Every meromorphic function
on `Re s > r - 1` agreeing with Φ_r codiscretely on `Re s > r` has natural boundary `Re s = r - 1`. -/
theorem phiR_natural_boundary (hRH : RiemannHypothesis) (hRvM : RiemannVonMangoldt) (hLD : LogDerivZetaLocal) (hL : LittlewoodGap) {r : ℕ}
    (hr : 2 ≤ r) :
    (∃ F : ℂ → ℂ, MeromorphicOn F (halfPlane ((r : ℝ) - 1)) ∧ EqOn F (PhiR r) (halfPlane r) ∧
      AnalyticOnNhd ℂ F (halfPlane ((r : ℝ) - 1) \ phiRPoles r) ∧
      (∀ α ∈ phiRPoles r, meromorphicOrderAt F α = -1) ∧
      ∃ res : ℂ → ℂ, (∀ α ∈ phiRPoles r, HasResidue F α (res α)) ∧ HasPhiRResidues r res ∧
        ∀ α ∈ phiRPoles r, res α ≠ 0) ∧
    (∀ F : ℂ → ℂ, MeromorphicOn F (halfPlane ((r : ℝ) - 1)) → F =ᶠ[codiscreteWithin (halfPlane r)] PhiR r →
      IsNaturalBoundary F (halfPlane ((r : ℝ) - 1)) (lineAt ((r : ℝ) - 1))) := by
  exact GoldbachBoundaries.phiR_natural_boundary hRH hRvM hLD hL hr

/-- Assume RH, `RiemannVonMangoldt`, `LogDerivZetaLocal`, and `LittlewoodGap`.
For `r ≥ 2`, let `F` be meromorphic on `Re s > r - 1` and equal to Φ_r pointwise on `Re s > r`.
No meromorphic function on a positive-radius disc centred at `r - 1 + iτ` for real `τ` agrees
with `F` pointwise on the entire right half-disc. -/
theorem phiR_natural_boundary_classical (hRH : RiemannHypothesis) (hRvM : RiemannVonMangoldt) (hLD : LogDerivZetaLocal) (hL : LittlewoodGap)
    {r : ℕ} (hr : 2 ≤ r) (F : ℂ → ℂ) (hF : MeromorphicOn F (halfPlane ((r : ℝ) - 1)))
    (hFΦ : EqOn F (PhiR r) (halfPlane r)) (τ ε : ℝ) (hε : 0 < ε) :
    ¬ ∃ g : ℂ → ℂ, MeromorphicOn g (ball ((r : ℂ) - 1 + τ * I) ε) ∧
      EqOn g F (ball ((r : ℂ) - 1 + τ * I) ε ∩ halfPlane ((r : ℝ) - 1)) := by
  exact GoldbachBoundaries.phiR_natural_boundary_classical hRH hRvM hLD hL hr F hF hFΦ τ ε hε

/-- Assume RH, `RiemannVonMangoldt`, `LogDerivZetaLocal`, and `LittlewoodGap`.
There is a meromorphic continuation on `Re s > 1` that equals `PhiR 2` pointwise on `Re s > 2`
and has the simple poles and nonzero residues given by `phiRPoles 2` and `HasPhiRResidues 2`.
Every meromorphic function on `Re s > 1` agreeing with `PhiR 2` codiscretely on `Re s > 2`
has natural boundary `Re s = 1`. -/
theorem phiR_natural_boundary_two (hRH : RiemannHypothesis) (hRvM : RiemannVonMangoldt) (hLD : LogDerivZetaLocal) (hL : LittlewoodGap) :
    (∃ F : ℂ → ℂ, MeromorphicOn F (halfPlane (((2 : ℕ) : ℝ) - 1)) ∧ EqOn F (PhiR 2) (halfPlane ((2 : ℕ) : ℝ)) ∧
      AnalyticOnNhd ℂ F (halfPlane (((2 : ℕ) : ℝ) - 1) \ phiRPoles 2) ∧
      (∀ α ∈ phiRPoles 2, meromorphicOrderAt F α = -1) ∧
      ∃ res : ℂ → ℂ, (∀ α ∈ phiRPoles 2, HasResidue F α (res α)) ∧ HasPhiRResidues 2 res ∧
        ∀ α ∈ phiRPoles 2, res α ≠ 0) ∧
    (∀ F : ℂ → ℂ, MeromorphicOn F (halfPlane (((2 : ℕ) : ℝ) - 1)) →
      F =ᶠ[codiscreteWithin (halfPlane ((2 : ℕ) : ℝ))] PhiR 2 →
      IsNaturalBoundary F (halfPlane (((2 : ℕ) : ℝ) - 1)) (lineAt (((2 : ℕ) : ℝ) - 1))) := by
  exact GoldbachBoundaries.phiR_natural_boundary_two hRH hRvM hLD hL

/-- Under RH and for `r ≥ 2`, let `F` be meromorphic on `Re s > r - 1` and agree with Φ_r
codiscretely on `Re s > r`. For every real `τ`, the local codiscrete meromorphic-extension obstruction
for `F` at `r - 1 + iτ` is equivalent to that for `Phi2c` at `1 + iτ`. -/
theorem phiR_singular_iff (hRH : RiemannHypothesis) {r : ℕ} (hr : 2 ≤ r) (F : ℂ → ℂ)
    (hF : MeromorphicOn F (halfPlane ((r : ℝ) - 1))) (hFΦ : F =ᶠ[codiscreteWithin (halfPlane r)] PhiR r)
    (τ : ℝ) :
    NoMeromorphicExtensionAt F (halfPlane ((r : ℝ) - 1)) ((r : ℂ) - 1 + τ * I) ↔
      NoMeromorphicExtensionAt Phi2Proof.Phi2c HH (1 + τ * I) := by
  exact GoldbachBoundaries.phiR_singular_iff hRH hr F hF hFΦ τ

/-- Under RH and for `r ≥ 3`, on `Re s > r` the displayed shifted zeta, logarithmic derivative,
and Φ₂ terms sum to Φ_r up to a remainder holomorphic on `Re s > r - 3/2`. For every `a > r - 3/2`
and real `T`, the remainder is bounded on `Re s ≥ a`, `T ≤ Im s ≤ T + 1`. -/
theorem phiR_reduction (hRH : RiemannHypothesis) {r : ℕ} (hr : 3 ≤ r) :
    ∃ R : ℂ → ℂ, DifferentiableOn ℂ R (halfPlane ((r : ℝ) - 3 / 2)) ∧
      (∀ a : ℝ, (r : ℝ) - 3 / 2 < a → ∀ T : ℝ, ∃ M : ℝ,
        ∀ s : ℂ, a ≤ s.re → T ≤ s.im → s.im ≤ T + 1 → ‖R s‖ ≤ M) ∧
      ∀ s : ℂ, (r : ℝ) < s.re →
        PhiR r s = ((r : ℂ) - 1) * ((r : ℂ) - 2) / 2 / ((r - 1).factorial : ℂ) * riemannZeta (s - r + 1) +
          (r : ℂ) * ((r : ℂ) - 2) / polyP (r - 1) s *
            (deriv riemannZeta (s - r + 1) / riemannZeta (s - r + 1)) +
          ((r.choose 2 : ℕ) : ℂ) / polyP (r - 2) s * Phi2 (s - r + 2) + R s := by
  exact GoldbachBoundaries.phiR_reduction hRH hr

/-- Assume RH, `RiemannVonMangoldt`, and `LogDerivZetaLocal`.
For `r ≥ 2` and real `τ ≠ 0`, the limit as `η ↓ 0` of `η * PhiRc r (r - 1 + iτ + η)`
is `C(r,2)` times the pair atom divided by `Γ(r - 1 + iτ)`. -/
theorem phiR_radial_limit (hRH : RiemannHypothesis) (hRvM : RiemannVonMangoldt) (hLD : LogDerivZetaLocal) {r : ℕ} (hr : 2 ≤ r) {τ : ℝ}
    (hτ : τ ≠ 0) :
    Tendsto (fun η : ℝ => (η : ℂ) * PhiRProof.PhiRc r ((r : ℂ) - 1 + τ * I + η)) (𝓝[>] 0)
      (𝓝 (((r.choose 2 : ℕ) : ℂ) * Phi2Proof.pairAtom τ / Gamma ((r : ℂ) - 1 + τ * I))) := by
  exact GoldbachBoundaries.phiR_radial_limit hRH hRvM hLD hr hτ

end Phi2Palomar

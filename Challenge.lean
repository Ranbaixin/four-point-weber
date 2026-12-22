module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Tauto
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Ring

/-!
# Radial projection of four vectors with equal opposite inner products

See README.md for the comparison theorem and its application to the endpoint
of the four-point Fermat–Weber inequality.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace FourPointWeber

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A scale-invariant radial projection bound from a single nonpositive row sum.
The three pairs of opposite inner products must agree before projection. -/
theorem radial_projection {x y z w : E}
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (hw : w ≠ 0)
    (h₁ : ⟪x,y⟫ = ⟪z,w⟫) (h₂ : ⟪x,z⟫ = ⟪y,w⟫) (h₃ : ⟪x,w⟫ = ⟪y,z⟫)
    (h : ⟪x, NormedSpace.normalize x + NormedSpace.normalize y +
      NormedSpace.normalize z + NormedSpace.normalize w⟫ ≤ 0) :
    let L := (‖x‖^2 + ‖y‖^2 + ‖z‖^2 + ‖w‖^2) *
      ‖NormedSpace.normalize x + NormedSpace.normalize y +
        NormedSpace.normalize z + NormedSpace.normalize w‖^2
    let R := 4 * ‖x+y+z+w‖^2
    L ≤ R ∧ (L = R ↔ ∃ l, ‖x‖ = l ∧ ‖y‖ = l ∧ ‖z‖ = l ∧ ‖w‖ = l) := by
  sorry

/-- The endpoint of the directional cocoercivity inequality for four unit vectors.
It is enough to exclude collisions at this endpoint. -/
theorem weber_endpoint {x : Fin 4 → E} {a : Fin 4 → ℝ}
    (hx : ∀ i, ‖x i‖ = 1) (ha : ∀ i, 0 ≤ a i)
    (hs : ∑ i, a i = 1) (h0 : ∑ i, a i • x i = 0)
    (hne : ∀ i, (2 : ℝ) • x i ≠ ∑ j, x j) :
    let v := ∑ i, x i
    let S := ∑ i, NormedSpace.normalize ((2 : ℝ) • x i - v)
    ‖S‖ ≤ ‖v‖ ∧ (‖S‖ = ‖v‖ ↔ v = 0) := by
  sorry

/-- A computable interval of directional cocoercivity. Its length depends only
on ‖v‖, the four distances ‖2xᵢ−v‖ and the norm of the endpoint gradient. -/
theorem weber_interval {x : Fin 4 → E} {a : Fin 4 → ℝ}
    (hx : ∀ i, ‖x i‖ = 1) (ha : ∀ i, 0 ≤ a i)
    (hs : ∑ i, a i = 1) (h0 : ∑ i, a i • x i = 0)
    (hne : ∀ i, (2 : ℝ) • x i ≠ ∑ j, x j) :
    let v := ∑ i, x i
    let S := ∑ i, NormedSpace.normalize ((2 : ℝ) • x i - v)
    let M := 2*‖v‖ * (1 + ∑ i, ‖(2 : ℝ) • x i - v‖⁻¹)
    let ε := if ‖v‖ = 0 then (1 : ℝ) else (‖v‖ - ‖S‖) / M
    0 < ε ∧ ε ≤ 1 ∧ ∀ t : ℝ, 1-ε ≤ t → t ≤ 1 →
      ‖(∑ i, NormedSpace.normalize ((2 : ℝ) • x i - t • v)) - (1-t) • v‖ ≤ t*‖v‖ := by
  sorry

end FourPointWeber

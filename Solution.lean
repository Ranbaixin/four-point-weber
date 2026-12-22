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

/-- One pair of opposite edges. The two raw inner products coincide. -/
private lemma edge {A B K P p q : ℝ} (ha : 0 < A) (hb : 0 < B)
    (hs : A + B ≤ 2*K) (hp : A*B = P) (he : A*p = B*q) (hq : q ≤ 1) :
    let gain := K * ((K-A)*p + (K-B)*q) - (K^2-P)*p
    gain ≤ K^2-P ∧ (p ≤ 0 → gain ≤ 0) ∧
      (A+B < 2*K → gain < K^2-P) ∧ (p < 0 → K ≠ B → gain < 0) := by
  have id : K * ((K-A)*p + (K-B)*q) - (K^2-P)*p = (K-B)^2*q := by
    rw [← hp]
    linarith only [congrArg (fun r : ℝ => (B-K)*r) he]
  dsimp only
  rw [id]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h : (K-B)^2 ≤ K^2-P := by
      nlinarith only [hp, mul_le_mul_of_nonneg_left hs hb.le]
    exact (mul_le_of_le_one_right (sq_nonneg _) hq).trans h
  · intro h
    have hn : q ≤ 0 := nonpos_of_mul_nonpos_right (he ▸ mul_nonpos_of_nonneg_of_nonpos ha.le h) hb
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hn

  · intro h
    apply lt_of_le_of_lt (mul_le_of_le_one_right (sq_nonneg _) hq)
    nlinarith only [hp, mul_lt_mul_of_pos_left h hb]
  · intro h hn
    have hq' : q < 0 := neg_of_mul_neg_right (he ▸ mul_neg_of_pos_of_neg ha h) hb.le
    exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (sub_ne_zero.mpr hn)) hq'

private lemma spread {a b c d K : ℝ}
    (hk : a^2 + b^2 + c^2 + d^2 = 4*K)
    (hn : ¬ ∃ l, a = l ∧ b = l ∧ c = l ∧ d = l) :
    a*b + c*d < 2*K ∨ K ≠ b*d := by
  by_contra! h
  have ab : a = b := by nlinarith only [h.1, hk, sq_nonneg (c-d)]
  have cd : c = d := by nlinarith only [h.1, hk, sq_nonneg (a-b)]
  rw [ab, cd, h.2] at hk
  have bd : b = d := by nlinarith only [hk]
  exact hn ⟨d, ab.trans bd, bd, cd, rfl⟩

private lemma signs {p r t : ℝ} (h : 1+p+r+t ≤ 0)
    (hp : -1 ≤ p) (hr : -1 ≤ r) (ht : -1 ≤ t) :
    (r < 0 ∧ t ≤ 0) ∨ (t < 0 ∧ p ≤ 0) ∨ (p < 0 ∧ r ≤ 0) := by
  by_cases h₁ : p > 0
  · left
    constructor <;> linarith
  by_cases h₂ : r > 0
  · right
    left
    constructor <;> linarith
  by_cases h₃ : p < 0
  · exact Or.inr (Or.inr ⟨h₃, not_lt.mp h₂⟩)
  by_cases h₄ : t < 0
  · exact Or.inr (Or.inl ⟨h₄, not_lt.mp h₁⟩)
  left
  constructor <;> linarith

private lemma compare_dots {a b c d p q r s t u K : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hk : a^2 + b^2 + c^2 + d^2 = 4*K)
    (e₁ : a*b*p = c*d*q) (e₂ : a*c*r = b*d*s) (e₃ : a*d*t = b*c*u)
    (hp : -1 ≤ p) (hr : -1 ≤ r) (ht : -1 ≤ t)
    (hq : q ≤ 1) (hs : s ≤ 1) (hu : u ≤ 1)
    (h : 1+p+r+t ≤ 0) :
    let L := K * (p+q+r+s+t+u)
    let R := a*b*p+c*d*q+a*c*r+b*d*s+a*d*t+b*c*u
    L ≤ R ∧ (L = R ↔ ∃ l, a = l ∧ b = l ∧ c = l ∧ d = l) := by
  dsimp only
  by_cases heq : ∃ l, a = l ∧ b = l ∧ c = l ∧ d = l
  · obtain ⟨l, rfl, hb', hc', hd'⟩ := heq
    subst b c d
    have k : K = a^2 := by linarith only [hk]
    rw [k]
    refine ⟨le_of_eq (by ring), ⟨fun _ => ⟨a, rfl, rfl, rfl, rfl⟩, fun _ => by ring⟩⟩
  have kpos : 0 < K := by
    nlinarith only [hk, sq_pos_of_pos ha, sq_nonneg b, sq_nonneg c, sq_nonneg d]
  have h₁ : a*b + c*d ≤ 2*K := by nlinarith only [hk, sq_nonneg (a-b), sq_nonneg (c-d)]
  have h₂ : a*c + b*d ≤ 2*K := by nlinarith only [hk, sq_nonneg (a-c), sq_nonneg (b-d)]
  have h₃ : a*d + b*c ≤ 2*K := by nlinarith only [hk, sq_nonneg (a-d), sq_nonneg (b-c)]
  have dp : 0 ≤ K^2 - (a*b)*(c*d) := by
    nlinarith only [sq_nonneg (K-c*d), mul_le_mul_of_nonneg_left h₁ (mul_pos hc hd).le]
  have g₁ := edge (mul_pos ha hb) (mul_pos hc hd) h₁ rfl e₁ hq
  have g₂ := edge (mul_pos ha hc) (mul_pos hb hd) h₂
    (show (a*c)*(b*d) = (a*b)*(c*d) by ring) e₂ hs
  have g₃ := edge (mul_pos ha hd) (mul_pos hb hc) h₃
    (show (a*d)*(b*c) = (a*b)*(c*d) by ring) e₃ hu
  suffices hlt : K * (p+q+r+s+t+u) < a*b*p+c*d*q+a*c*r+b*d*s+a*d*t+b*c*u from
    ⟨hlt.le, iff_of_false hlt.ne heq⟩
  apply lt_of_mul_lt_mul_left _ kpos.le
  have hdp := mul_nonpos_of_nonneg_of_nonpos dp h
  rcases signs h hp hr ht with ⟨nr, nt⟩ | ⟨nt, np⟩ | ⟨np, nr⟩
  · rcases spread hk heq with hlt | hne
    · linarith only [hdp, g₁.2.2.1 hlt, g₂.2.1 nr.le, g₃.2.1 nt]
    · linarith only [hdp, g₁.1, g₂.2.2.2 nr hne, g₃.2.1 nt]
  · have sp := spread (a := a) (b := c) (c := d) (d := b) (K := K)
      (by linarith only [hk]) (by simpa only [and_assoc, and_left_comm, and_comm] using heq)
    rcases sp with hlt | hne
    · rw [mul_comm d b] at hlt
      linarith only [hdp, g₁.2.1 np, g₂.2.2.1 hlt, g₃.2.1 nt.le]
    · rw [mul_comm c b] at hne
      linarith only [hdp, g₁.2.1 np, g₂.1, g₃.2.2.2 nt hne]
  · have sp := spread (a := a) (b := d) (c := b) (d := c) (K := K)
      (by linarith only [hk]) (by simpa only [and_assoc, and_left_comm, and_comm] using heq)
    rcases sp with hlt | hne
    · linarith only [hdp, g₁.2.1 np.le, g₂.2.1 nr, g₃.2.2.1 hlt]
    · rw [mul_comm d c] at hne
      linarith only [hdp, g₁.2.2.2 np hne, g₂.2.1 nr, g₃.1]

private lemma weighted_inner (x y : E) :
    ‖x‖ * ‖y‖ * ⟪NormedSpace.normalize x, NormedSpace.normalize y⟫ = ⟪x,y⟫ := by
  rw [mul_assoc, ← real_inner_smul_right, ← real_inner_smul_left,
      NormedSpace.norm_smul_normalize, NormedSpace.norm_smul_normalize]

private lemma expand_four (x y z w : E) :
    ‖x+y+z+w‖^2 = ‖x‖^2 + ‖y‖^2 + ‖z‖^2 + ‖w‖^2 +
      2*(⟪x,y⟫ + ⟪z,w⟫ + ⟪x,z⟫ + ⟪y,w⟫ + ⟪x,w⟫ + ⟪y,z⟫) := by
  simp only [norm_add_sq_real, inner_add_left]
  ring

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
  dsimp only
  have hx' := NormedSpace.norm_normalize hx
  have hy' := NormedSpace.norm_normalize hy
  have hz' := NormedSpace.norm_normalize hz
  have hw' := NormedSpace.norm_normalize hw
  have hs := mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg x)) h
  rw [← real_inner_smul_left] at hs
  change ⟪NormedSpace.normalize x, _⟫ ≤ 0 at hs
  simp only [inner_add_right, real_inner_self_eq_norm_sq, hx', one_pow] at hs
  have bound := compare_dots (norm_pos_iff.mpr hx) (norm_pos_iff.mpr hy)
    (norm_pos_iff.mpr hz) (norm_pos_iff.mpr hw)
    (show ‖x‖^2 + ‖y‖^2 + ‖z‖^2 + ‖w‖^2 =
      4*((‖x‖^2 + ‖y‖^2 + ‖z‖^2 + ‖w‖^2)/4) by ring)
    ((weighted_inner x y).trans (h₁.trans (weighted_inner z w).symm))
    ((weighted_inner x z).trans (h₂.trans (weighted_inner y w).symm))
    ((weighted_inner x w).trans (h₃.trans (weighted_inner y z).symm))
    (neg_one_le_real_inner_of_norm_eq_one hx' hy')
    (neg_one_le_real_inner_of_norm_eq_one hx' hz')
    (neg_one_le_real_inner_of_norm_eq_one hx' hw')
    (real_inner_le_one_of_norm_eq_one hz' hw')
    (real_inner_le_one_of_norm_eq_one hy' hw')
    (real_inner_le_one_of_norm_eq_one hy' hz') hs
  simp only [weighted_inner] at bound
  rw [expand_four, expand_four x y z w, hx', hy', hz', hw']
  rw [← bound.2]
  exact ⟨by linarith only [bound.1], ⟨fun h => by linarith only [h], fun h => by linarith only [h]⟩⟩

private lemma choose_row {x y z w : E}
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (hw : w ≠ 0)
    (h₁ : ⟪x,y⟫ = ⟪z,w⟫) (h₂ : ⟪x,z⟫ = ⟪y,w⟫) (h₃ : ⟪x,w⟫ = ⟪y,z⟫)
    (h : let S := NormedSpace.normalize x + NormedSpace.normalize y +
      NormedSpace.normalize z + NormedSpace.normalize w
      ⟪x,S⟫ ≤ 0 ∨ ⟪y,S⟫ ≤ 0 ∨ ⟪z,S⟫ ≤ 0 ∨ ⟪w,S⟫ ≤ 0) :
    let L := (‖x‖^2 + ‖y‖^2 + ‖z‖^2 + ‖w‖^2) *
      ‖NormedSpace.normalize x + NormedSpace.normalize y +
        NormedSpace.normalize z + NormedSpace.normalize w‖^2
    let R := 4 * ‖x+y+z+w‖^2
    L ≤ R ∧ (L = R ↔ ∃ l, ‖x‖ = l ∧ ‖y‖ = l ∧ ‖z‖ = l ∧ ‖w‖ = l) := by
  dsimp only
  dsimp only at h
  rcases h with h | h | h | h
  · exact radial_projection hx hy hz hw h₁ h₂ h₃ h
  · have e₁ : ⟪y,x⟫ = ⟪w,z⟫ := by rw [real_inner_comm x, real_inner_comm z, h₁]
    have f := radial_projection hy hx hw hz e₁ h₂.symm h₃.symm
    simp only [add_assoc, add_left_comm, add_comm, and_comm, and_left_comm] at f h ⊢
    exact f h
  · have e₂ : ⟪z,x⟫ = ⟪w,y⟫ := by rw [real_inner_comm x, real_inner_comm y, h₂]
    have e₃ : ⟪z,y⟫ = ⟪w,x⟫ := by rw [real_inner_comm y, real_inner_comm x, h₃]
    have f := radial_projection hz hw hx hy h₁.symm e₂ e₃
    simp only [add_assoc, add_left_comm, add_comm, and_comm, and_left_comm, and_assoc] at f h ⊢
    exact f h
  · have e₁ : ⟪w,z⟫ = ⟪y,x⟫ := by rw [real_inner_comm z, real_inner_comm x, h₁]
    have e₂ : ⟪w,y⟫ = ⟪z,x⟫ := by rw [real_inner_comm y, real_inner_comm x, h₂]
    have e₃ : ⟪w,x⟫ = ⟪z,y⟫ := by rw [real_inner_comm x, real_inner_comm y, h₃]
    have f := radial_projection hw hz hy hx e₁ e₂ e₃
    simp only [add_assoc, add_left_comm, add_comm, and_comm, and_assoc] at f h ⊢
    exact f h

/-- The convex weights of unit vectors with barycenter zero are all at most one half. -/
private lemma complementary_weights {x : Fin 4 → E} {a : Fin 4 → ℝ}
    (hx : ∀ i, ‖x i‖ = 1) (ha : ∀ i, 0 ≤ a i)
    (hs : ∑ i, a i = 1) (h0 : ∑ i, a i • x i = 0) (i : Fin 4) :
    0 ≤ 1 - 2*a i := by
  have hn (j : Fin 4) (_ : j ∈ Finset.univ) : 0 ≤ a j * (1 + ⟪x j, x i⟫) :=
    mul_nonneg (ha j) (by linarith only [neg_one_le_real_inner_of_norm_eq_one (hx j) (hx i)])
  have bound := Finset.single_le_sum hn (Finset.mem_univ i)
  have tot : ∑ j, a j * (1 + ⟪x j, x i⟫) = 1 := by
    simp only [mul_add, mul_one, Finset.sum_add_distrib, hs, ← real_inner_smul_left,
      ← sum_inner, h0, inner_zero_left, add_zero]
  rw [tot, real_inner_self_eq_norm_sq, hx i] at bound
  linarith only [bound]

private lemma nonpositive_row {x : Fin 4 → E} {a : Fin 4 → ℝ}
    (hx : ∀ i, ‖x i‖ = 1) (ha : ∀ i, 0 ≤ a i)
    (hs : ∑ i, a i = 1) (h0 : ∑ i, a i • x i = 0) (S : E) :
    ∃ i, ⟪(2 : ℝ) • x i - ∑ j, x j, S⟫ ≤ 0 := by
  let b : Fin 4 → ℝ := fun i => 1 - 2*a i
  have hb : ∀ i, 0 ≤ b i := complementary_weights hx ha hs h0
  have sum : ∑ i, b i = 2 := by
    simp only [b, Finset.sum_sub_distrib, ← Finset.mul_sum, hs]
    norm_num
  have bar : ∑ i, b i • x i = ∑ i, x i := by
    simp only [b, sub_smul, one_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum,
      h0, smul_zero, sub_zero]
  have ker : ∑ i, b i • ((2 : ℝ) • x i - ∑ j, x j) = 0 := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, sum,
      smul_comm _ (2 : ℝ), ← Finset.smul_sum, bar, sub_self]
  have hn : ∃ i, 0 < b i := by
    by_contra! hf
    have := Finset.sum_nonpos (s := Finset.univ) (fun i _ => hf i)
    linarith only [sum, this]
  obtain ⟨i, hi⟩ := hn
  by_contra! h
  have hp : 0 < ∑ j, b j * ⟪(2 : ℝ) • x j - ∑ k, x k, S⟫ :=
    Finset.sum_pos' (fun j _ => mul_nonneg (hb j) (h j).le)
      ⟨i, Finset.mem_univ _, mul_pos hi (h i)⟩
  simp only [← real_inner_smul_left, ← sum_inner, ker, inner_zero_left, lt_self_iff_false] at hp

private lemma opposite {x y z w v : E}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (hv : v = x+y+z+w) :
    ⟪(2 : ℝ) • x - v, (2 : ℝ) • y - v⟫ = ⟪(2 : ℝ) • z - v, (2 : ℝ) • w - v⟫ := by
  subst v
  simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq,
    hx, hy, hz, hw, real_inner_comm]
  ring

/-- The endpoint of the directional cocoercivity inequality for four unit vectors.
It is enough to exclude collisions at this endpoint. -/
theorem weber_endpoint {x : Fin 4 → E} {a : Fin 4 → ℝ}
    (hx : ∀ i, ‖x i‖ = 1) (ha : ∀ i, 0 ≤ a i)
    (hs : ∑ i, a i = 1) (h0 : ∑ i, a i • x i = 0)
    (hne : ∀ i, (2 : ℝ) • x i ≠ ∑ j, x j) :
    let v := ∑ i, x i
    let S := ∑ i, NormedSpace.normalize ((2 : ℝ) • x i - v)
    ‖S‖ ≤ ‖v‖ ∧ (‖S‖ = ‖v‖ ↔ v = 0) := by
  let v := ∑ i, x i
  let y : Fin 4 → E := fun i => (2 : ℝ) • x i - v
  have hv : v = x 0 + x 1 + x 2 + x 3 := Fin.sum_univ_four x
  have hy (i : Fin 4) : y i ≠ 0 := sub_ne_zero.mpr (hne i)
  have e₁ : ⟪y 0,y 1⟫ = ⟪y 2,y 3⟫ := opposite (hx 0) (hx 1) (hx 2) (hx 3) hv
  have e₂ : ⟪y 0,y 2⟫ = ⟪y 1,y 3⟫ :=
    opposite (hx 0) (hx 2) (hx 1) (hx 3) (by rw [hv]; ac_rfl)
  have e₃ : ⟪y 0,y 3⟫ = ⟪y 1,y 2⟫ :=
    opposite (hx 0) (hx 3) (hx 1) (hx 2) (by rw [hv]; ac_rfl)
  let S := ∑ i, NormedSpace.normalize (y i)
  have hr : ∃ i, ⟪y i,S⟫ ≤ 0 := nonpositive_row hx ha hs h0 S
  have row : ⟪y 0,S⟫ ≤ 0 ∨ ⟪y 1,S⟫ ≤ 0 ∨ ⟪y 2,S⟫ ≤ 0 ∨ ⟪y 3,S⟫ ≤ 0 := by
    obtain ⟨i, hi⟩ := hr
    fin_cases i <;> simp only [Fin.zero_eta, Fin.isValue] at hi <;> tauto
  have comp : (∑ i, ‖y i‖^2) * ‖S‖^2 ≤ 4 * ‖∑ i, y i‖^2 ∧
      ((∑ i, ‖y i‖^2) * ‖S‖^2 = 4 * ‖∑ i, y i‖^2 ↔
        ∃ l, ‖y 0‖ = l ∧ ‖y 1‖ = l ∧ ‖y 2‖ = l ∧ ‖y 3‖ = l) := by
    simp only [S, Fin.sum_univ_four] at row ⊢
    exact choose_row (hy 0) (hy 1) (hy 2) (hy 3) e₁ e₂ e₃ row
  have sy : ∑ i, y i = (-2 : ℝ) • v := by
    rw [Fin.sum_univ_four]
    simp only [y, hv]
    module
  have sq : ∑ i, ‖y i‖^2 = 16 := by
    simp only [y, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      hx, real_inner_smul_left, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← sum_inner]
    change (∑ _ : Fin 4, ((2 : ℝ) * 1)^2) - 2*(2*⟪v,v⟫) + (∑ _ : Fin 4, ‖v‖^2) = 16
    rw [real_inner_self_eq_norm_sq, Fin.sum_univ_four, Fin.sum_univ_four]
    ring
  rw [sq, sy, norm_smul, Real.norm_eq_abs, abs_of_neg (by norm_num : (-2 : ℝ) < 0)] at comp
  have main : ‖S‖ ≤ ‖v‖ := by nlinarith only [comp.1, norm_nonneg S, norm_nonneg v]
  change ‖S‖ ≤ ‖v‖ ∧ (‖S‖ = ‖v‖ ↔ v = 0)
  refine ⟨main, ⟨?_, ?_⟩⟩
  · intro he
    obtain ⟨l, h₁, h₂, h₃, h₄⟩ := comp.2.mp (by rw [he]; ring)
    have hc : ∀ i, ‖y i‖ = l := by
      intro i
      fin_cases i
      · exact h₁
      · exact h₂
      · exact h₃
      · exact h₄
    rw [Fin.sum_univ_four, h₁, h₂, h₃, h₄] at sq
    have hi (i : Fin 4) : ⟪x i,v⟫ = ‖v‖^2 / 4 := by
      have id : ‖(2 : ℝ) • x i - v‖^2 = l^2 := congrArg (fun r : ℝ => r^2) (hc i)
      rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        hx i, real_inner_smul_left] at id
      linarith only [sq,id]
    have eq := congrArg (fun r : E => ⟪r,v⟫) h0
    simp only [sum_inner, real_inner_smul_left, hi, ← Finset.sum_mul, hs, one_mul,
      inner_zero_left] at eq
    apply norm_eq_zero.mp
    nlinarith only [eq]
  · intro hv0
    rw [hv0, norm_zero] at main ⊢
    exact main.antisymm (norm_nonneg S)

private lemma radial_change (x y : E) (hy : y ≠ 0) :
    ‖NormedSpace.normalize x - NormedSpace.normalize y‖ ≤ 2 * ‖x-y‖ * ‖y‖⁻¹ := by
  have hx : ‖NormedSpace.normalize x‖ ≤ 1 := by
    by_cases h : x = 0
    · simp [h]
    · exact (NormedSpace.norm_normalize h).le
  have hstep : ‖(‖y‖-‖x‖) • NormedSpace.normalize x‖ ≤ ‖x-y‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_sub_comm]
    exact (mul_le_of_le_one_right (abs_nonneg _) hx).trans (abs_norm_sub_norm_le _ _)
  have hid : ‖y‖ • (NormedSpace.normalize x - NormedSpace.normalize y) =
      (x-y) + (‖y‖-‖x‖) • NormedSpace.normalize x := by
    rw [smul_sub, sub_smul, NormedSpace.norm_smul_normalize, NormedSpace.norm_smul_normalize]
    abel
  rw [← div_eq_mul_inv, le_div_iff₀ (norm_pos_iff.mpr hy), mul_comm _ ‖y‖]
  have hnorm := norm_add_le (x-y) ((‖y‖-‖x‖) • NormedSpace.normalize x)
  rw [← hid, norm_smul, Real.norm_of_nonneg (norm_nonneg y)] at hnorm
  linarith only [hnorm, hstep]

private lemma motion (x : Fin 4 → E) (v : E)
    (hne : ∀ i, (2 : ℝ) • x i ≠ v) {t : ℝ} (ht : t ≤ 1) :
    ‖(∑ i, NormedSpace.normalize ((2 : ℝ) • x i - t • v)) - (1-t) • v‖ ≤
      ‖∑ i, NormedSpace.normalize ((2 : ℝ) • x i - v)‖ +
        (1-t)*‖v‖ * (1 + 2 * ∑ i, ‖(2 : ℝ) • x i - v‖⁻¹) := by
  let f : Fin 4 → E := fun i => NormedSpace.normalize ((2 : ℝ) • x i - t • v)
  let g : Fin 4 → E := fun i => NormedSpace.normalize ((2 : ℝ) • x i - v)
  have hm : ‖(1-t) • v‖ = (1-t)*‖v‖ := by
    rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht)]
  have point (i : Fin 4) :
      ‖f i - g i‖ ≤ 2*((1-t)*‖v‖) * ‖(2 : ℝ) • x i - v‖⁻¹ := by
    have h := radial_change ((2 : ℝ) • x i - t • v) ((2 : ℝ) • x i - v)
      (sub_ne_zero.mpr (hne i))
    rw [show (2 : ℝ) • x i - t • v - ((2 : ℝ) • x i - v) = (1-t) • v by module, hm] at h
    exact h
  have sum : ‖(∑ i, f i) - ∑ i, g i‖ ≤
      2*((1-t)*‖v‖) * ∑ i, ‖(2 : ℝ) • x i - v‖⁻¹ := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => point i))
  change ‖(∑ i, f i) - (1-t) • v‖ ≤ ‖∑ i, g i‖ + _
  linarith only [norm_sub_le (∑ i, f i) ((1-t) • v), hm, sum,
    norm_sub_norm_le (∑ i, f i) (∑ i, g i)]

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
  intro v S M ε
  have ep : ‖S‖ ≤ ‖v‖ ∧ (‖S‖ = ‖v‖ ↔ v = 0) := weber_endpoint hx ha hs h0 hne
  by_cases hv : ‖v‖ = 0
  · have he : ε = 1 := ite_eq_left hv
    rw [he]
    refine ⟨by norm_num, le_rfl, ?_⟩
    intro t _ ht
    have h := motion x v hne ht
    change ‖_‖ ≤ ‖S‖ + _ at h
    rw [hv] at h ep ⊢
    exact h.trans (by simpa only [mul_zero, zero_mul, add_zero] using ep.1)
  have vp : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv)
  have gap : ‖S‖ < ‖v‖ := lt_of_le_of_ne ep.1 fun h => hv (norm_eq_zero.mpr (ep.2.mp h))
  have hm : ‖v‖ ≤ M := by
    have h : 0 ≤ ∑ i, ‖(2 : ℝ) • x i - v‖⁻¹ :=
      Finset.sum_nonneg fun i _ => inv_nonneg.mpr (norm_nonneg _)
    dsimp only [M]
    linarith only [vp, mul_nonneg vp.le h]
  have mp : 0 < M := vp.trans_le hm
  have he : ε = (‖v‖ - ‖S‖) / M := ite_eq_right hv
  rw [he]
  refine ⟨div_pos (sub_pos.mpr gap) mp, (div_le_iff₀ mp).mpr ?_, ?_⟩
  · linarith only [hm, norm_nonneg S]
  intro t ht ht'
  have scale : (1-t)*M ≤ ‖v‖ - ‖S‖ :=
    (le_div_iff₀ mp).mp (by linarith only [ht])
  dsimp only [M] at scale
  have bound := motion x v hne ht'
  change ‖_‖ ≤ ‖S‖ + _ at bound
  linarith only [scale, bound]

end FourPointWeber

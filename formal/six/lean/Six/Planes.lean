import Six.Basic
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Tactic.Module
import Mathlib.Tactic.FinCases

/-! Principal planes for two orthogonal projections. A common eigenline
accounts for one coordinate on an intersection. On each remaining plane
we choose the signs of the low directions to give inner product -s. -/

noncomputable section

namespace Six.Planes

open Real Module
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {P Q : E →ₗ[ℝ] E} {a b : E} {s c : ℝ}

/-- The first sender's high and low directions are a and b. For the
second sender they are s a + c b and c a - s b. -/
structure Angle (P Q : E →ₗ[ℝ] E) (a b : E) (s c : ℝ) : Prop where
  norm_a : ‖a‖ = 1
  norm_b : ‖b‖ = 1
  orthogonal : ⟪a, b⟫ = 0
  s_pos : 0 < s
  c_pos : 0 < c
  circle : s ^ 2 + c ^ 2 = 1
  high : P a = 0
  low : P b = b
  high' : Q (s • a + c • b) = 0
  low' : Q (c • a - s • b) = c • a - s • b

private theorem norm_one_of_inner {v : E} (h : ⟪v, v⟫ = 1) : ‖v‖ = 1 := by
  rw [real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg v]

namespace Angle

variable (h : Angle P Q a b s c)
include h

theorem s_lt : s < 1 := by nlinarith [h.circle, h.c_pos]
theorem c_lt : c < 1 := by nlinarith [h.circle, h.s_pos]

theorem high_inverse : s • (s • a + c • b) + c • (c • a - s • b) = a := by
  calc
    _ = (s ^ 2 + c ^ 2) • a := by module
    _ = a := by rw [h.circle, one_smul]

theorem low_inverse : c • (s • a + c • b) - s • (c • a - s • b) = b := by
  calc
    _ = (s ^ 2 + c ^ 2) • b := by module
    _ = b := by rw [h.circle, one_smul]

theorem Q_high : Q a = c • (c • a - s • b) := by
  have he := congrArg Q h.high_inverse
  rw [map_add, map_smul, map_smul, h.high', h.low', smul_zero, zero_add] at he
  exact he.symm

theorem Q_low : Q b = -(s • (c • a - s • b)) := by
  have he := congrArg Q h.low_inverse
  rw [map_sub, map_smul, map_smul, h.high', h.low', smul_zero, zero_sub] at he
  exact he.symm

theorem low_inner : ⟪b, c • a - s • b⟫ = -s := by
  rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_comm a b, h.orthogonal, inner_self_eq_one_of_norm_eq_one h.norm_b]
  ring

theorem swap : Angle Q P (s • a + c • b) (c • a - s • b) s c := by
  have haa : ⟪a, a⟫ = 1 := inner_self_eq_one_of_norm_eq_one h.norm_a
  have hbb : ⟪b, b⟫ = 1 := inner_self_eq_one_of_norm_eq_one h.norm_b
  have hba := (real_inner_comm a b).trans h.orthogonal
  refine ⟨norm_one_of_inner ?_, norm_one_of_inner ?_, ?_, h.s_pos, h.c_pos, h.circle,
    h.high', h.low', ?_, ?_⟩
  · simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      haa, hbb, h.orthogonal, hba]
    linarith only [h.circle]
  · simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      haa, hbb, h.orthogonal, hba]
    linarith only [h.circle]
  · simp only [inner_add_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      haa, hbb, h.orthogonal, hba]
    ring
  · rw [h.high_inverse, h.high]
  · rw [h.low_inverse, h.low]

/-- The direct frame orders the other sender's low coordinate first.
The inverse rotation uses the transpose of the forward rotation. -/
theorem coordinates (x : E) :
    let A := ⟪a, x⟫
    let B := ⟪b, x⟫
    let A' := ⟪c • a - s • b, x⟫
    let B' := ⟪s • a + c • b, x⟫
    A' = c * A - s * B ∧ B' = s * A + c * B ∧
    A = c * A' + s * B' ∧ B = -s * A' + c * B' ∧ A' ^ 2 + B' ^ 2 = A ^ 2 + B ^ 2 := by
  simp only [inner_sub_left, inner_add_left, real_inner_smul_left, true_and]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination -⟪a, x⟫ * h.circle
  · linear_combination -⟪b, x⟫ * h.circle
  · linear_combination (⟪a, x⟫ ^ 2 + ⟪b, x⟫ ^ 2) * h.circle

theorem c_eq_sqrt : c = √(1 - s ^ 2) := by
  rw [show 1 - s ^ 2 = c ^ 2 by linarith only [h.circle], sqrt_sq h.c_pos.le]

/-- Difference of the two projections squared on either axis. -/
theorem diff_sq_a : (P - Q) ((P - Q) a) = c ^ 2 • a := by
  have hQ : Q (Q a) = Q a := by rw [h.Q_high, map_smul, h.low']
  rw [LinearMap.sub_apply, LinearMap.sub_apply, map_sub, map_sub, hQ, h.high, map_zero,
    map_zero, h.Q_high, map_smul, map_sub, map_smul, map_smul, h.high, h.low]
  module

theorem diff_sq_b : (P - Q) ((P - Q) b) = c ^ 2 • b := by
  have hc : c ^ 2 = 1 - s ^ 2 := by linarith only [h.circle]
  have hQ : Q (Q b) = Q b := by rw [h.Q_low, map_neg, map_smul, h.low']
  rw [LinearMap.sub_apply, LinearMap.sub_apply, map_sub, map_sub, hQ, h.low, h.low,
    h.Q_low, map_neg, map_smul, map_sub, map_smul, map_smul, h.high, h.low, hc]
  module

end Angle

/-- A common eigenline or a nondegenerate principal plane. -/
inductive Block (P Q : E →ₗ[ℝ] E) where
  | line (v : E) (hv : ‖v‖ = 1) (hp : P v = 0 ∨ P v = v) (hq : Q v = 0 ∨ Q v = v)
  | plane (a b : E) (s c : ℝ) (angle : Angle P Q a b s c)

namespace Block

def dim : Block P Q → ℕ
  | .line .. => 1
  | .plane .. => 2

def axis : (B : Block P Q) → Fin B.dim → E
  | .line v .. => ![v]
  | .plane a b .. => ![a, b]

theorem dim_pos (B : Block P Q) : 0 < B.dim := by
  cases B <;> simp [dim]

theorem orthonormal (B : Block P Q) : Orthonormal ℝ B.axis := by
  cases B with
  | line v hv hp hq =>
    change Orthonormal ℝ (![v] : Fin 1 → E)
    exact ⟨fun i => by fin_cases i; exact hv, fun _ _ h => (h (Subsingleton.elim _ _)).elim⟩
  | plane a b s c h =>
    change Orthonormal ℝ (![a, b] : Fin 2 → E)
    have hba := (real_inner_comm a b).trans h.orthogonal
    constructor
    · intro i
      fin_cases i
      · exact h.norm_a
      · exact h.norm_b
    · intro i j hij
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · exact h.orthogonal
      · exact hba
      · exact (hij rfl).elim

end Block

private theorem twice (hP : P.IsSymmetricProjection) (x : E) : P (P x) = P x :=
  DFunLike.congr_fun (show P * P = P from hP.isIdempotentElem) x

/-- If b is a unit vector fixed by P and an eigenvector of PQP, and is
neither fixed nor killed by Q, its plane is nondegenerate. -/
theorem angle_of_compression (hP : P.IsSymmetricProjection) (hQ : Q.IsSymmetricProjection)
    {r : ℝ} (hb : ‖b‖ = 1) (hp : P b = b) (he : P (Q b) = r • b)
    (hq0 : Q b ≠ 0) (hq1 : Q b ≠ b) :
    ∃ a : E, Angle P Q a b (√r) (√(1 - r)) ∧
      a = (√r * √(1 - r))⁻¹ • (r • b - Q b) := by
  have hqq : Q (Q b) = Q b := twice hQ b
  have hbb : ⟪b, b⟫ = 1 := inner_self_eq_one_of_norm_eq_one hb
  have hqb : ⟪Q b, b⟫ = r := by
    calc
      _ = ⟪P (Q b), b⟫ := by rw [hP.isSymmetric, hp]
      _ = r := by rw [he, real_inner_smul_left, hbb, mul_one]
  have hbq : ⟪b, Q b⟫ = r := (real_inner_comm (Q b) b).trans hqb
  have hq : ⟪Q b, Q b⟫ = r := by rw [hQ.isSymmetric, hqq, hbq]
  have hr : 0 < r := hq ▸ real_inner_self_pos.mpr hq0
  have hr' : 0 < 1 - r := by
    have hu := real_inner_self_pos.mpr (sub_ne_zero.mpr hq1)
    rw [inner_sub_left, inner_sub_right, inner_sub_right, hbb, hqb, hbq, hq] at hu
    linarith only [hu]
  let s := √r
  let c := √(1 - r)
  have hs : 0 < s := sqrt_pos.mpr hr
  have hc : 0 < c := sqrt_pos.mpr hr'
  have hs2 : s ^ 2 = r := sq_sqrt hr.le
  have hc2 : c ^ 2 = 1 - r := sq_sqrt hr'.le
  have hsc := mul_pos hs hc
  let a := (s * c)⁻¹ • (r • b - Q b)
  have ha : (s * c) • a = r • b - Q b := smul_inv_smul₀ hsc.ne' _
  refine ⟨a, ⟨?_, hb, ?_, hs, hc, by linarith only [hs2, hc2], ?_, hp, ?_, ?_⟩, rfl⟩
  · have hu : ⟪r • b - Q b, r • b - Q b⟫ = (s * c) ^ 2 := by
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
        hq, hbb, hqb, hbq, mul_pow, hs2, hc2]
      ring
    rw [← ha, real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← sq] at hu
    apply norm_one_of_inner
    exact mul_left_cancel₀ (pow_pos hsc 2).ne' (hu.trans (mul_one _).symm)
  · apply mul_left_cancel₀ hsc.ne'
    rw [← real_inner_smul_left, ha, inner_sub_left, real_inner_smul_left, hbb, hqb]
    ring
  · apply smul_right_injective E hsc.ne'
    change (s * c) • P a = (s * c) • (0 : E)
    rw [← map_smul, ha, map_sub, map_smul, hp, he, sub_self, smul_zero]
  · apply smul_right_injective E hc.ne'
    change c • Q (s • a + c • b) = c • (0 : E)
    rw [← map_smul, smul_add, smul_smul, mul_comm c s, ha, smul_smul, ← sq, hc2,
      map_add, map_sub, map_smul, map_smul, hqq]
    module
  · have hb' : s • (c • a - s • b) = -Q b := by
      rw [smul_sub, smul_smul, ha, smul_smul, ← sq, hs2]
      module
    apply smul_right_injective E hs.ne'
    change s • Q (c • a - s • b) = s • (c • a - s • b)
    rw [← map_smul, hb', map_neg, hqq]

variable {V : Submodule ℝ E}

private theorem line_of_normalize {x : E} (hx : x ∈ V) (hne : x ≠ 0)
    (hp : P x = 0) (hq : Q x = 0 ∨ Q x = x) :
    ∃ B : Block P Q, ∀ i, B.axis i ∈ V := by
  let v := NormedSpace.normalize x
  have hn : ‖v‖ = 1 := NormedSpace.norm_normalize hne
  have hpv : P v = 0 := by simp [v, NormedSpace.normalize, hp]
  have hqv : Q v = 0 ∨ Q v = v := by
    rcases hq with hq | hq
    · left; simp [v, NormedSpace.normalize, hq]
    · right; simp [v, NormedSpace.normalize, hq]
  refine ⟨.line v hn (.inl hpv) hqv, ?_⟩
  change ∀ i : Fin 1, (![v] : Fin 1 → E) i ∈ V
  intro i
  fin_cases i
  exact V.smul_mem _ hx

section Finite

variable [FiniteDimensional ℝ E]

private theorem compression (hP : P.IsSymmetricProjection) (hQ : Q.IsSymmetricProjection)
    (hvp : ∀ x ∈ V, P x ∈ V) (hvq : ∀ x ∈ V, Q x ∈ V)
    (h : V ⊓ LinearMap.range P ≠ ⊥) :
    ∃ (b : E) (r : ℝ), b ∈ V ∧ ‖b‖ = 1 ∧ P b = b ∧ P (Q b) = r • b := by
  let U := V ⊓ LinearMap.range P
  have : Nontrivial U := Submodule.nontrivial_iff_ne_bot.mpr h
  let T := P ∘ₗ Q ∘ₗ P
  have hsym : T.IsSymmetric := by
    intro x y
    change ⟪P (Q (P x)), y⟫ = ⟪x, P (Q (P y))⟫
    rw [hP.isSymmetric, hQ.isSymmetric, hP.isSymmetric]
  have hinv : ∀ x ∈ U, T x ∈ U :=
    fun x hx => ⟨hvp _ (hvq _ (hvp x hx.1)), Q (P x), rfl⟩
  have hr := hsym.restrict_invariant hinv
  let i : Fin (finrank ℝ U) := ⟨0, finrank_pos⟩
  let b := hr.eigenvectorBasis rfl i
  have hp : P b = b := by
    obtain ⟨x, hx⟩ := b.property.2
    exact hx ▸ twice hP x
  have he := hr.apply_eigenvectorBasis rfl i
  refine ⟨b, hr.eigenvalues rfl i, b.property.1,
    (hr.eigenvectorBasis rfl).orthonormal.1 i, hp, ?_⟩
  have he' : P (Q (P b)) = hr.eigenvalues rfl i • (b : E) :=
    congrArg (fun u : U => (u : E)) he
  rwa [hp] at he'

/-- Every nonzero common invariant subspace contains a full block. -/
theorem exists_block (hP : P.IsSymmetricProjection) (hQ : Q.IsSymmetricProjection)
    (hvp : ∀ x ∈ V, P x ∈ V) (hvq : ∀ x ∈ V, Q x ∈ V) (hv : V ≠ ⊥) :
    ∃ B : Block P Q, ∀ i, B.axis i ∈ V := by
  by_cases hu : V ⊓ LinearMap.range P = ⊥
  · have hp : ∀ x ∈ V, P x = 0 := by
      intro x hx
      have hy : P x ∈ V ⊓ LinearMap.range P := ⟨hvp _ hx, x, rfl⟩
      rwa [hu, Submodule.mem_bot] at hy
    obtain ⟨x, hx, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hv
    by_cases hq : Q x = 0
    · exact line_of_normalize hx hne (hp _ hx) (.inl hq)
    · exact line_of_normalize (hvq x hx) hq (hp _ (hvq x hx)) (.inr (twice hQ x))
  obtain ⟨b, r, hV, hb, hp, he⟩ := compression hP hQ hvp hvq hu
  by_cases hq : Q b = 0 ∨ Q b = b
  · refine ⟨.line b hb (.inr hp) hq, ?_⟩
    change ∀ i : Fin 1, (![b] : Fin 1 → E) i ∈ V
    intro i
    fin_cases i
    exact hV
  obtain ⟨a, hangle, ha⟩ :=
    angle_of_compression hP hQ hb hp he (not_or.mp hq).1 (not_or.mp hq).2
  refine ⟨.plane a b _ _ hangle, ?_⟩
  change ∀ i : Fin 2, (![a, b] : Fin 2 → E) i ∈ V
  intro i
  fin_cases i
  · change a ∈ V
    rw [ha]
    exact V.smul_mem _ (V.sub_mem (V.smul_mem _ hV) (hvq b hV))
  · exact hV

section Orthogonality

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {R S : F →ₗ[ℝ] F}

/-- The linear space generated by a line or by both axes of a plane. -/
def Block.space (B : Block R S) : Submodule ℝ F := Submodule.span ℝ (Set.range B.axis)

theorem Block.axis_mem (B : Block R S) (i : Fin B.dim) : B.axis i ∈ B.space :=
  Submodule.subset_span (Set.mem_range_self i)

theorem Block.invariant (B : Block R S) (x : F) (hx : x ∈ B.space) :
    R x ∈ B.space ∧ S x ∈ B.space := by
  induction hx using Submodule.span_induction with
  | zero => simp
  | add v w _ _ hv hw =>
    rw [map_add, map_add]
    exact ⟨B.space.add_mem hv.1 hw.1, B.space.add_mem hv.2 hw.2⟩
  | smul r v _ hv =>
    rw [map_smul, map_smul]
    exact ⟨B.space.smul_mem r hv.1, B.space.smul_mem r hv.2⟩
  | mem v hv =>
    obtain ⟨i, rfl⟩ := hv
    have hm := B.axis_mem i
    cases B with
    | line v hv hp hq =>
      change Fin 1 at i
      fin_cases i
      change R v ∈ _ ∧ S v ∈ _
      have hv' {W : Submodule ℝ F} (h : v ∈ W) {y : F} (hy : y = 0 ∨ y = v) :
          y ∈ W := by
        rcases hy with rfl | rfl
        · exact W.zero_mem
        · exact h
      exact ⟨hv' hm hp, hv' hm hq⟩
    | plane a b s c h =>
      let W := (Block.plane a b s c h).space
      have ha : a ∈ W := (Block.plane a b s c h).axis_mem (0 : Fin 2)
      have hb : b ∈ W := (Block.plane a b s c h).axis_mem (1 : Fin 2)
      have hB := W.sub_mem (W.smul_mem c ha) (W.smul_mem s hb)
      change Fin 2 at i
      fin_cases i
      · change R a ∈ W ∧ S a ∈ W
        rw [h.high, h.Q_high]
        exact ⟨W.zero_mem, W.smul_mem c hB⟩
      · change R b ∈ W ∧ S b ∈ W
        rw [h.low, h.Q_low]
        exact ⟨hb, W.neg_mem (W.smul_mem s hB)⟩

/-- Distinct blocks use orthogonal directions. -/
def Separated (t : Finset (Block R S)) : Prop :=
  ∀ B ∈ t, ∀ C ∈ t, B ≠ C → ∀ i j, ⟪B.axis i, C.axis j⟫ = 0

/-- The subspace left after removing all selected blocks. -/
def remainder (t : Finset (Block R S)) : Submodule ℝ F where
  carrier := {x | ∀ B ∈ t, ∀ v ∈ B.space, ⟪v, x⟫ = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy B hB v hv
    rw [inner_add_right, hx B hB v hv, hy B hB v hv, add_zero]
  smul_mem' := by
    intro r x hx B hB v hv
    rw [real_inner_smul_right, hx B hB v hv, mul_zero]

theorem remainder_invariant (hR : R.IsSymmetricProjection) (hS : S.IsSymmetricProjection)
    (t : Finset (Block R S)) (x : F) (hx : x ∈ remainder t) :
    R x ∈ remainder t ∧ S x ∈ remainder t := by
  constructor
  · intro B hB v hv
    rw [← hR.isSymmetric]
    exact hx B hB _ (B.invariant v hv).1
  · intro B hB v hv
    rw [← hS.isSymmetric]
    exact hx B hB _ (B.invariant v hv).2

private theorem insert_block [DecidableEq (Block R S)] {t : Finset (Block R S)}
    (ht : Separated t) {B : Block R S} (hB : ∀ i, B.axis i ∈ remainder t) :
    B ∉ t ∧ Separated (insert B t) := by
  constructor
  · intro hm
    let i : Fin B.dim := ⟨0, B.dim_pos⟩
    have hh := hB i B hm _ (B.axis_mem i)
    rw [inner_self_eq_one_of_norm_eq_one (B.orthonormal.1 i)] at hh
    exact one_ne_zero hh
  · intro C hC D hD hne i j
    rcases Finset.mem_insert.mp hC with he | hm
    · subst C
      rcases Finset.mem_insert.mp hD with he | hd
      · exact (hne he.symm).elim
      · rw [real_inner_comm]
        exact hB i D hd _ (D.axis_mem j)
    · rcases Finset.mem_insert.mp hD with he | hd
      · subst D
        exact hB j C hm _ (C.axis_mem i)
      · exact ht C hm D hd hne i j

end Orthogonality

/-- A decomposition has no residual direction orthogonal to its blocks. -/
structure Decomposition (P Q : E →ₗ[ℝ] E) where
  blocks : Finset (Block P Q)
  orthogonal : Separated blocks
  complete : remainder blocks = ⊥

private theorem card_le {t : Finset (Block P Q)} (h : Separated t) :
    t.card ≤ finrank ℝ E := by
  let f := fun B : t => B.val.axis ⟨0, B.val.dim_pos⟩
  have hon : Orthonormal ℝ f := by
    refine ⟨fun B => B.val.orthonormal.1 _, fun B C hne => ?_⟩
    exact h B.val B.property C.val C.property (fun e => hne (Subtype.ext e)) _ _
  simpa only [Fintype.card_coe] using hon.linearIndependent.fintype_card_le_finrank

/-- Select as many mutually orthogonal blocks as possible. Their
orthogonal complement is invariant, so if it were nonzero the
compression argument would produce another block. -/
theorem exists_decomposition (hP : P.IsSymmetricProjection) (hQ : Q.IsSymmetricProjection) :
    Nonempty (Decomposition P Q) := by
  classical
  let cards := {n : ℕ | ∃ t : Finset (Block P Q), Separated t ∧ t.card = n}
  have hne : cards.Nonempty := ⟨0, ∅, by simp [Separated], rfl⟩
  have hbd : BddAbove cards := by
    refine ⟨finrank ℝ E, ?_⟩
    rintro n ⟨t, ht, rfl⟩
    exact card_le ht
  obtain ⟨t, ht, hmax⟩ := Nat.sSup_mem hne hbd
  refine ⟨⟨t, ht, ?_⟩⟩
  by_contra hn
  obtain ⟨B, hB⟩ := exists_block hP hQ
    (fun x hx => (remainder_invariant hP hQ t x hx).1)
    (fun x hx => (remainder_invariant hP hQ t x hx).2) hn
  obtain ⟨hm, ht'⟩ := insert_block ht hB
  have hmax' : (insert B t).card ≤ sSup cards := le_csSup hbd ⟨insert B t, ht', rfl⟩
  rw [Finset.card_insert_of_notMem hm, hmax] at hmax'
  exact Nat.not_succ_le_self _ hmax'

theorem subspaces (U W : Submodule ℝ E) :
    Nonempty (Decomposition U.starProjection.toLinearMap W.starProjection.toLinearMap) :=
  exists_decomposition U.isSymmetricProjection_starProjection W.isSymmetricProjection_starProjection

end Finite

theorem Block.finrank_space (B : Block P Q) : finrank ℝ B.space = B.dim := by
  rw [space, finrank_span_eq_card B.orthonormal.linearIndependent, Fintype.card_fin]

/-- On a principal plane the squared difference of the two projections
is scalar multiplication by c². -/
theorem Angle.diff_sq (h : Angle P Q a b s c) {x : E}
    (hx : x ∈ (Block.plane a b s c h).space) : (P - Q) ((P - Q) x) = c ^ 2 • x := by
  induction hx using Submodule.span_induction with
  | zero => simp
  | add v w _ _ hv hw => rw [map_add, map_add, hv, hw, smul_add]
  | smul r v _ hv => rw [map_smul, map_smul, hv, smul_comm]
  | mem v hv =>
    obtain ⟨i, rfl⟩ := hv
    change Fin 2 at i
    fin_cases i
    · exact h.diff_sq_a
    · exact h.diff_sq_b

theorem Angle.diff_norm_sq (h : Angle P Q a b s c) (hP : P.IsSymmetric)
    (hQ : Q.IsSymmetric) {x : E} (hx : x ∈ (Block.plane a b s c h).space) :
    ‖(P - Q) x‖ ^ 2 = c ^ 2 * ‖x‖ ^ 2 := by
  have hd : (P - Q).IsSymmetric := hP.sub hQ
  rw [← real_inner_self_eq_norm_sq, hd, h.diff_sq hx, real_inner_smul_right,
    real_inner_self_eq_norm_sq]

/-- The two eigenvalues on the plane are c and -c. For either sign
the component of the displayed eigenvector on b equals c s. -/
theorem Angle.diff_eigenvector (h : Angle P Q a b s c) {t : ℝ} (ht : t = c ∨ t = -c) :
    ∃ x ∈ (Block.plane a b s c h).space, End.HasEigenvector (P - Q) t x := by
  let W := (Block.plane a b s c h).space
  have ha : a ∈ W := (Block.plane a b s c h).axis_mem (0 : Fin 2)
  have he := (Block.plane a b s c h).invariant a ha
  have hx : (P - Q) a + t • a ∈ W := W.add_mem (W.sub_mem he.1 he.2) (W.smul_mem t ha)
  have ht2 : t ^ 2 = c ^ 2 := by rcases ht with rfl | rfl <;> ring
  refine ⟨_, hx, End.mem_eigenspace_iff.mpr ?_, ?_⟩
  · rw [map_add, map_smul, h.diff_sq_a, ← ht2]
    module
  · have hb : ⟪(P - Q) a + t • a, b⟫ = c * s := by
      rw [inner_add_left, LinearMap.sub_apply, h.high, h.Q_high, inner_sub_left,
        inner_zero_left, real_inner_smul_left, inner_sub_left, real_inner_smul_left,
        real_inner_smul_left, h.orthogonal, inner_self_eq_one_of_norm_eq_one h.norm_b,
        real_inner_smul_left, h.orthogonal]
      ring
    intro hz
    rw [hz, inner_zero_left] at hb
    exact (mul_pos h.c_pos h.s_pos).ne hb

/-- Orthogonality extends from the displayed axes to any two vectors
in distinct blocks. -/
theorem Separated.spaces {t : Finset (Block P Q)} (ht : Separated t)
    {B C : Block P Q} (hB : B ∈ t) (hC : C ∈ t) (hne : B ≠ C) :
    C.space ≤ B.spaceᗮ := by
  rw [Block.space, Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  have he : B.space ≤ (Submodule.span ℝ ({C.axis j} : Set E))ᗮ := by
    rw [Block.space, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (ht B hB C hC hne i j)
  intro x hx
  exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (he hx)

namespace Block

/-- Select the first or the second sender's high and low axes. On a
common eigenline the single direction remains unchanged. -/
def frame : (B : Block P Q) → Bool → Fin B.dim → E
  | .line v .., _ => ![v]
  | .plane a b .., false => ![a, b]
  | .plane a b s c _, true => ![s • a + c • b, c • a - s • b]

theorem frame_false (B : Block P Q) : B.frame false = B.axis := by cases B <;> rfl

theorem frame_eigen (B : Block P Q) (j : Bool) (i : Fin B.dim) :
    let T := if j then Q else P
    T (B.frame j i) = 0 ∨ T (B.frame j i) = B.frame j i := by
  cases B with
  | line v hv hp hq =>
    change Fin 1 at i
    fin_cases i
    cases j
    · exact hp
    · exact hq
  | plane a b s c h =>
    change Fin 2 at i
    cases j <;> fin_cases i
    · exact .inl h.high
    · exact .inr h.low
    · exact .inl h.high'
    · exact .inr h.low'

theorem frame_orthonormal (B : Block P Q) (j : Bool) : Orthonormal ℝ (B.frame j) := by
  cases j
  · rw [frame_false]
    exact B.orthonormal
  cases B with
  | line v hv hp hq => exact (line v hv hp hq).orthonormal
  | plane a b s c h => exact (plane _ _ _ _ h.swap).orthonormal

theorem frame_mem (B : Block P Q) (j : Bool) (i : Fin B.dim) : B.frame j i ∈ B.space := by
  cases j
  · rw [frame_false]
    exact B.axis_mem i
  cases B with
  | line v hv hp hq => exact (line v hv hp hq).axis_mem i
  | plane a b s c h =>
    let W := (plane a b s c h).space
    have ha : a ∈ W := (plane a b s c h).axis_mem (0 : Fin 2)
    have hb : b ∈ W := (plane a b s c h).axis_mem (1 : Fin 2)
    change Fin 2 at i
    fin_cases i
    · exact W.add_mem (W.smul_mem s ha) (W.smul_mem c hb)
    · exact W.sub_mem (W.smul_mem c ha) (W.smul_mem s hb)

theorem span_frame (B : Block P Q) (j : Bool) :
    Submodule.span ℝ (Set.range (B.frame j)) = B.space := by
  have : FiniteDimensional ℝ B.space :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range B.axis)
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact B.frame_mem j i
  · rw [finrank_span_eq_card (B.frame_orthonormal j).linearIndependent,
      Fintype.card_fin, B.finrank_space]

end Block

namespace Decomposition

variable (d : Decomposition P Q)

/-- A coordinate is specified by its block and its index inside the block. -/
abbrev Index := (B : d.blocks) × Fin B.val.dim

/-- A frame may select a different sender on each block. -/
def vectors (j : Block P Q → Bool) (i : d.Index) : E := i.1.val.frame (j i.1.val) i.2

theorem orthonormal (j : Block P Q → Bool) : Orthonormal ℝ (d.vectors j) := by
  refine ⟨fun i => (i.1.val.frame_orthonormal _).1 _, ?_⟩
  rintro ⟨B, i⟩ ⟨C, k⟩ hne
  by_cases h : B = C
  · subst C
    exact (B.val.frame_orthonormal (j B.val)).2 (show i ≠ k by
      intro he
      subst k
      exact hne rfl)
  · have hBC := d.orthogonal.spaces B.property C.property (fun e => h (Subtype.ext e))
    exact Submodule.inner_right_of_mem_orthogonal (B.val.frame_mem _ i)
      (hBC (C.val.frame_mem _ k))

theorem complete_frame (j : Block P Q → Bool) :
    (Submodule.span ℝ (Set.range (d.vectors j)))ᗮ = ⊥ := by
  apply eq_bot_iff.mpr
  intro x hx
  rw [← d.complete]
  intro B hB y hy
  have he : B.space ≤ Submodule.span ℝ (Set.range (d.vectors j)) := by
    rw [← B.span_frame (j B), Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨⟨⟨B, hB⟩, i⟩, rfl⟩
  exact Submodule.inner_right_of_mem_orthogonal (he hy) hx

def basis (j : Block P Q → Bool) : OrthonormalBasis d.Index ℝ E :=
  OrthonormalBasis.mkOfOrthogonalEqBot (d.orthonormal j) (d.complete_frame j)

theorem basis_apply (j : Block P Q → Bool) (B : d.blocks) (i : Fin B.val.dim) :
    d.basis j ⟨B, i⟩ = B.val.frame (j B.val) i := by
  rw [basis, OrthonormalBasis.coe_of_orthogonal_eq_bot_mk]
  rfl

theorem dimension : finrank ℝ E = ∑ B : d.blocks, B.val.dim := by
  rw [finrank_eq_card_basis (d.basis (fun _ => false)).toBasis]
  simp only [Index, Fintype.card_sigma, Fintype.card_fin]

end Decomposition

end Six.Planes

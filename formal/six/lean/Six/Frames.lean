import Six.Planes

/-! Blockwise choice of frames near coincident low lines. The threshold
δ is the bound on squared sine. Common eigenlines never change. The
first sender adopts the second sender's axes on each marked plane. -/

noncomputable section

namespace Six.Frames

open Planes Module Real Finset
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {P Q : E →ₗ[ℝ] E}

/-- A plane is marked precisely when its squared sine is below δ. -/
def marked (δ : ℝ) : Block P Q → Bool
  | .line .. => false
  | .plane _ _ _ c _ => decide (c ^ 2 < δ)

def paired (δ : ℝ) : Block P Q → Bool
  | .line .. => false
  | .plane _ _ _ c _ => decide (δ ≤ c ^ 2)

def change (δ : ℝ) : Block P Q → ℝ
  | .line .. => 0
  | .plane _ _ _ c _ => if c ^ 2 < δ then c ^ 2 else 0

def target (δ : ℝ) (B : Block P Q) : E →ₗ[ℝ] E := if marked δ B then Q else P

variable (d : Decomposition P Q)

def u (δ : ℝ) : ℕ := ∑ B : d.blocks, if marked δ B.val then 1 else 0

def first (δ : ℝ) := d.basis (marked δ)

def second := d.basis (fun _ => true)

def lowSpace (δ : ℝ) : Submodule ℝ E :=
  Submodule.span ℝ ((first d δ) '' {i | target δ i.1.val (first d δ i) = first d δ i})

variable [FiniteDimensional ℝ E]

/-- The first sender's low projection after the changes of frame. -/
def newLow (δ : ℝ) : E →ₗ[ℝ] E := (lowSpace d δ).starProjection.toLinearMap

theorem newLow_projection (δ : ℝ) : (newLow d δ).IsSymmetricProjection :=
  (lowSpace d δ).isSymmetricProjection_starProjection

theorem newLow_axis (δ : ℝ) (i : d.Index) :
    newLow d δ (first d δ i) = target δ i.1.val (first d δ i) := by
  have he : target δ i.1.val (first d δ i) = 0 ∨
      target δ i.1.val (first d δ i) = first d δ i := by
    obtain ⟨B, j⟩ := i
    rw [first, d.basis_apply]
    exact B.val.frame_eigen (marked δ B.val) j
  by_cases hv : target δ i.1.val (first d δ i) = first d δ i
  · rw [hv]
    exact Submodule.starProjection_eq_self_iff.mpr (Submodule.subset_span ⟨i, hv, rfl⟩)
  · rw [he.resolve_right hv]
    change first d δ i ∈ (lowSpace d δ).starProjection.ker
    rw [Submodule.ker_starProjection]
    have h : lowSpace d δ ≤ (Submodule.span ℝ ({first d δ i} : Set E))ᗮ := by
      rw [lowSpace, Submodule.span_le]
      rintro _ ⟨j, hj, rfl⟩
      exact Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
        ((first d δ).orthonormal.2 (show j ≠ i by
          intro hji
          subst j
          exact hv hj))
    intro x hx
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (h hx)

theorem newLow_block (δ : ℝ) {B : Block P Q} (hB : B ∈ d.blocks) {x : E}
    (hx : x ∈ B.space) : newLow d δ x = target δ B x := by
  rw [← B.span_frame (marked δ B)] at hx
  induction hx using Submodule.span_induction with
  | zero => simp
  | add v w _ _ hv hw => rw [map_add, map_add, hv, hw]
  | smul r v _ hv => rw [map_smul, map_smul, hv]
  | mem v hv =>
    obtain ⟨i, rfl⟩ := hv
    have h := newLow_axis d δ ⟨⟨B, hB⟩, i⟩
    rw [first, d.basis_apply] at h
    exact h

theorem diff_sq_block (δ : ℝ) {B : Block P Q} (hB : B ∈ d.blocks) {x : E}
    (hx : x ∈ B.space) :
    (newLow d δ - P) ((newLow d δ - P) x) = change δ B • x := by
  have he {y : E} (hy : y ∈ B.space) :
      (newLow d δ - P) y = (target δ B - P) y := by
    rw [LinearMap.sub_apply, LinearMap.sub_apply, newLow_block d δ hB hy]
  have hi := B.invariant x hx
  have hmem : (target δ B - P) x ∈ B.space := by
    rw [LinearMap.sub_apply]
    apply B.space.sub_mem _ hi.1
    unfold target
    split
    · exact hi.2
    · exact hi.1
  rw [he hx, he hmem]
  cases B with
  | line v hv hp hq => simp [target, marked, change]
  | plane a b s c h =>
    by_cases hm : c ^ 2 < δ
    · simp only [target, marked, change, hm, decide_true, ↓reduceIte]
      rw [show Q - P = -(P - Q) by abel]
      simpa only [LinearMap.neg_apply, map_neg, neg_neg] using h.diff_sq hx
    · simp [target, marked, change, hm]

/-- Diagonal formula for the squared displacement, in the chosen frame. -/
theorem diff_norm (hP : P.IsSymmetricProjection) (δ : ℝ) (x : E) :
    ‖(newLow d δ - P) x‖ ^ 2 =
      ∑ i : d.Index, change δ i.1.val * ⟪first d δ i, x⟫ ^ 2 := by
  have hs := (newLow_projection d δ).isSymmetric.sub hP.isSymmetric
  rw [← real_inner_self_eq_norm_sq, hs, ← (first d δ).sum_inner_mul_inner]
  refine sum_congr rfl fun i _ => ?_
  have hi : first d δ i ∈ i.1.val.space := by
    obtain ⟨B, j⟩ := i
    rw [first, d.basis_apply]
    exact B.val.frame_mem _ j
  rw [← hs, ← hs, diff_sq_block d δ i.1.property hi, real_inner_smul_left,
    real_inner_comm (first d δ i) x]
  ring

omit [FiniteDimensional ℝ E] in
theorem change_le {δ : ℝ} (hδ : 0 ≤ δ) (B : Block P Q) : change δ B ≤ δ := by
  cases B with
  | line => exact hδ
  | plane a b s c h =>
    rw [change]
    split
    next ht => exact ht.le
    next => exact hδ

theorem operator_bound (hP : P.IsSymmetricProjection) {δ : ℝ} (hδ : 0 ≤ δ) (x : E) :
    ‖(newLow d δ - P) x‖ ^ 2 ≤ δ * ‖x‖ ^ 2 := by
  rw [diff_norm d hP, ← (first d δ).sum_sq_inner_right x, mul_sum]
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact change_le hδ _

theorem frobenius_eq (hP : P.IsSymmetricProjection) (δ : ℝ)
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ E) :
    (∑ i, ‖(newLow d δ - P) (e i)‖ ^ 2) = ∑ B : d.blocks, 2 * change δ B.val := by
  simp_rw [diff_norm d hP δ]
  rw [sum_comm]
  simp only [← mul_sum, e.sum_sq_inner_left, (first d δ).orthonormal.1, one_pow, mul_one]
  rw [Fintype.sum_sigma, mul_sum]
  refine sum_congr rfl fun B _ => ?_
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  cases B.val <;> simp [Block.dim, change]

theorem frobenius_bound (hP : P.IsSymmetricProjection) {δ : ℝ} (hδ : 0 ≤ δ)
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ E) :
    (∑ i, ‖(newLow d δ - P) (e i)‖ ^ 2) ≤ 2 * δ * (u d δ : ℝ) := by
  rw [frobenius_eq d hP, u, Nat.cast_sum, mul_sum]
  refine sum_le_sum fun B _ => ?_
  by_cases hm : marked δ B.val = true
  · rw [ite_eq_left hm, Nat.cast_one, mul_one]
    exact mul_le_mul_of_nonneg_left (change_le hδ _) (by norm_num)
  · have hz : change δ B.val = 0 := by
      generalize B.val = C at hm ⊢
      cases C with
      | line => rfl
      | plane a b s c h =>
        simp only [marked, decide_eq_true_eq] at hm
        simp [change, hm]
    simp [hm, hz]

open scoped Classical

/-- On a paired plane align the high axis of one sender with the low
axis of the other. On all common axes the matching is the identity. -/
def partner (δ : ℝ) (i : d.Index) : d.Index :=
  ⟨i.1, if paired δ i.1.val then i.2.rev else i.2⟩

omit [FiniteDimensional ℝ E] in
theorem partner_involutive (δ : ℝ) : Function.Involutive (partner d δ) := by
  rintro ⟨B, i⟩
  by_cases h : paired δ B.val = true <;> simp [partner, h]

def matching (δ : ℝ) : Equiv.Perm d.Index :=
  ⟨partner d δ, partner d δ, partner_involutive d δ, partner_involutive d δ⟩

/-- A bit is true for a high direction. Both bits are indexed in the
first sender's order, with the paired coordinates matched. -/
def tag (δ : ℝ) (i : d.Index) : Bool × Bool :=
  (decide (newLow d δ (first d δ i) = 0),
    decide (Q (second d (partner d δ i)) = 0))

def count (δ : ℝ) (a b : Bool) : ℕ :=
  ∑ i : d.Index, if tag d δ i = (a, b) then 1 else 0

def n₁ (δ : ℝ) := count d δ true false
def n₂ (δ : ℝ) := count d δ false true
def nE (δ : ℝ) := count d δ true true
def k₀ (δ : ℝ) := count d δ false false

def highCount (δ : ℝ) (j : Bool) := (if j then n₂ d δ else n₁ d δ) + nE d δ

theorem dimensions (δ : ℝ) :
    finrank ℝ E = n₁ d δ + n₂ d δ + nE d δ + k₀ d δ := by
  rw [finrank_eq_card_basis (first d δ).toBasis]
  unfold n₁ n₂ nE k₀ count
  rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  calc
    _ = ∑ _ : d.Index, 1 := by simp
    _ = _ := by
      refine sum_congr rfl fun i _ => ?_
      obtain ⟨a, b⟩ := tag d δ i
      cases a <;> cases b <;> decide

theorem highCount_first (δ : ℝ) :
    highCount d δ false = (univ.filter fun i => newLow d δ (first d δ i) = 0).card := by
  simp only [highCount, Bool.false_eq_true, ↓reduceIte, n₁, nE, count]
  rw [card_filter, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold tag
  by_cases h : newLow d δ (first d δ i) = 0 <;>
    by_cases h' : Q (second d (partner d δ i)) = 0 <;> simp [h, h']

theorem highCount_second (δ : ℝ) :
    highCount d δ true = (univ.filter fun i => Q (second d i) = 0).card := by
  simp only [highCount, ↓reduceIte, n₂, nE, count]
  rw [card_filter, ← sum_add_distrib,
    ← Equiv.sum_comp (matching d δ) (fun i => if Q (second d i) = 0 then 1 else (0 : ℕ))]
  refine sum_congr rfl fun i _ => ?_
  rw [show matching d δ i = partner d δ i from rfl]
  unfold tag
  by_cases h : newLow d δ (first d δ i) = 0 <;>
    by_cases h' : Q (second d (partner d δ i)) = 0 <;> simp [h, h']

theorem highCount_eq (δ : ℝ) : highCount d δ false + highCount d δ true =
    n₁ d δ + n₂ d δ + 2 * nE d δ := by
  simp only [highCount, Bool.false_eq_true, ↓reduceIte]
  omega

theorem highCount_bound (δ : ℝ) :
    finrank ℝ E - k₀ d δ ≤ highCount d δ false + highCount d δ true := by
  rw [dimensions d δ, highCount_eq]
  omega

theorem first_eigen (δ : ℝ) (i : d.Index) :
    newLow d δ (first d δ i) = 0 ∨ newLow d δ (first d δ i) = first d δ i := by
  rw [newLow_axis]
  obtain ⟨B, j⟩ := i
  rw [first, d.basis_apply]
  exact B.val.frame_eigen (marked δ B.val) j

omit [FiniteDimensional ℝ E] in
theorem second_eigen (i : d.Index) :
    Q (second d i) = 0 ∨ Q (second d i) = second d i := by
  obtain ⟨B, j⟩ := i
  rw [second, d.basis_apply]
  exact B.val.frame_eigen true j

theorem tag_line (δ : ℝ) {v : E} {hv : ‖v‖ = 1} {hp : P v = 0 ∨ P v = v}
    {hq : Q v = 0 ∨ Q v = v} (hB : Block.line v hv hp hq ∈ d.blocks) :
    tag d δ ⟨⟨Block.line v hv hp hq, hB⟩, (0 : Fin 1)⟩ =
      (decide (P v = 0), decide (Q v = 0)) := by
  simp only [tag, newLow_axis]
  erw [first, d.basis_apply]
  simp only [second, d.basis_apply, partner]
  rfl

theorem tag_plane (δ : ℝ) {a b : E} {s c : ℝ} {h : Angle P Q a b s c}
    (hB : Block.plane a b s c h ∈ d.blocks) (j : Fin 2) :
    tag d δ ⟨⟨Block.plane a b s c h, hB⟩, j⟩ =
      (decide (j = 0), if c ^ 2 < δ then decide (j = 0) else decide (j = 1)) := by
  have hb : b ≠ 0 := norm_ne_zero_iff.mp (by rw [h.norm_b]; exact one_ne_zero)
  have hb' : c • a - s • b ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [h.swap.norm_b]; exact one_ne_zero)
  simp only [tag, newLow_axis]
  erw [first, d.basis_apply]
  simp only [second, d.basis_apply, partner, target, paired, marked]
  by_cases hm : c ^ 2 < δ
  · simp only [hm, not_le.mpr hm, decide_false, decide_true, Bool.false_eq_true, ↓reduceIte]
    fin_cases j
    · change (decide (Q (s • a + c • b) = 0), decide (Q (s • a + c • b) = 0)) = _
      simp [h.high']
    · change (decide (Q (c • a - s • b) = 0), decide (Q (c • a - s • b) = 0)) = _
      simp [h.low', hb']
  · simp only [hm, le_of_not_gt hm, decide_false, decide_true, Bool.false_eq_true, ↓reduceIte]
    fin_cases j
    · change (decide (P a = 0), decide (Q (c • a - s • b) = 0)) = _
      simp [h.high, h.low', hb']
    · change (decide (P b = 0), decide (Q (s • a + c • b) = 0)) = _
      simp [h.low, hb, h.high']

private theorem marked_count (δ : ℝ) (B : Block P Q) (hB : B ∈ d.blocks) (l : Bool) :
    (if marked δ B then 1 else 0) ≤
      ∑ i : Fin B.dim, if tag d δ ⟨⟨B, hB⟩, i⟩ = (l, l) then (1 : ℕ) else 0 := by
  cases B with
  | line => simp [marked]
  | plane a b s c h =>
    by_cases hm : c ^ 2 < δ
    · change (if marked δ (Block.plane a b s c h) then 1 else 0) ≤
        ∑ i : Fin 2, if tag d δ ⟨⟨Block.plane a b s c h, hB⟩, i⟩ = (l, l) then (1 : ℕ) else 0
      cases l <;> simp [Fin.sum_univ_two, marked, hm, tag_plane d δ hB]
    · simp [marked, hm]

theorem u_le (δ : ℝ) : u d δ ≤ min (nE d δ) (k₀ d δ) := by
  have h (l : Bool) : u d δ ≤ count d δ l l := by
    rw [u, count, Fintype.sum_sigma]
    exact sum_le_sum fun B _ => marked_count d δ B.val B.property l
  exact le_min (h true) (h false)

section Counts

/-- Count common eigenlines of a given high/low type. -/
def lineType (a b : Bool) : Block P Q → Bool
  | .line v .. => decide ((decide (P v = 0), decide (Q v = 0)) = (a, b))
  | .plane .. => false

def lineCount (a b : Bool) : ℕ := ∑ B : d.blocks, if lineType a b B.val then 1 else 0

def pairCount (δ : ℝ) : ℕ := ∑ B : d.blocks, if paired δ B.val then 1 else 0

private theorem count_block (δ : ℝ) (B : Block P Q) (hB : B ∈ d.blocks) (l r : Bool) :
    (∑ i : Fin B.dim, if tag d δ ⟨⟨B, hB⟩, i⟩ = (l, r) then 1 else (0 : ℕ)) =
      (if lineType l r B then 1 else 0) +
      (if (if l = r then marked δ B else paired δ B) then 1 else 0) := by
  cases B with
  | line v hv hp hq =>
    change (∑ i : Fin 1, if tag d δ ⟨⟨Block.line v hv hp hq, hB⟩, i⟩ = (l, r) then
      1 else (0 : ℕ)) = _
    rw [Fin.sum_univ_one, tag_line d δ hB]
    simp [lineType, marked, paired]
  | plane a b s c h =>
    change (∑ i : Fin 2, if tag d δ ⟨⟨Block.plane a b s c h, hB⟩, i⟩ = (l, r) then
      1 else (0 : ℕ)) = _
    rw [Fin.sum_univ_two, tag_plane d δ hB, tag_plane d δ hB]
    by_cases hm : c ^ 2 < δ
    · cases l <;> cases r <;> simp [lineType, marked, paired, hm, not_le.mpr hm]
    · cases l <;> cases r <;> simp [lineType, marked, paired, hm, le_of_not_gt hm]

/-- Every marked plane contributes one coordinate to each joint block.
Every unmarked plane contributes one to each of the two single-user blocks. -/
theorem count_eq (δ : ℝ) (l r : Bool) :
    count d δ l r = lineCount d l r + if l = r then u d δ else pairCount d δ := by
  rw [count, Fintype.sum_sigma, lineCount, u, pairCount]
  by_cases h : l = r
  · rw [ite_eq_left h, ← sum_add_distrib]
    refine sum_congr rfl fun B _ => ?_
    simpa only [ite_eq_left h] using count_block d δ B.val B.property l r
  · rw [ite_eq_right h, ← sum_add_distrib]
    refine sum_congr rfl fun B _ => ?_
    simpa only [ite_eq_right h] using count_block d δ B.val B.property l r

/-- The subscript is false for sender one and true for sender two. -/
def active (δ : ℝ) (j : Bool) : Finset d.blocks :=
  univ.filter fun B => lineType (!j) j B.val || paired δ B.val

def pairs (δ : ℝ) (j : Bool) : Finset (active d δ j) :=
  univ.filter fun B => paired δ B.val.val

theorem active_card (δ : ℝ) (j : Bool) :
    (active d δ j).card = if j then n₂ d δ else n₁ d δ := by
  have he : (active d δ j).card = lineCount d (!j) j + pairCount d δ := by
    rw [active, card_filter, lineCount, pairCount, ← sum_add_distrib]
    refine sum_congr rfl fun B _ => ?_
    cases B.val <;> simp [lineType, paired]
  rw [he, n₁, n₂, count_eq, count_eq]
  cases j <;> rfl

end Counts

section Axes

/-- The diagonal coefficient and the off-diagonal coefficient on the
single-user coordinates. Lines carry the identity rotation. -/
def c : Block P Q → ℝ
  | .line .. => 1
  | .plane _ _ _ y _ => y

def s : Block P Q → ℝ
  | .line .. => 0
  | .plane _ _ x _ _ => x

def hi (b : Block P Q) (j : Bool) : E := b.frame j ⟨0, b.dim_pos⟩

def lo (b : Block P Q) (j : Bool) : E := b.frame j (Fin.rev ⟨0, b.dim_pos⟩)

def B (δ : ℝ) : ℝ :=
  ∑ b : d.blocks, if paired δ b.val then (s b.val) ^ 2 else 0

omit [FiniteDimensional ℝ E] in
theorem paired_angle (δ : ℝ) (j : Bool) (i : active d δ j) (hi' : i ∈ pairs d δ j) :
    Angle (if j then Q else P) (if j then P else Q)
      (hi i.val.val j) (lo i.val.val j) (s i.val.val) (c i.val.val) := by
  have hp := (mem_filter.mp hi').2
  generalize i.val.val = b at hp ⊢
  cases b with
  | line => simp [paired] at hp
  | plane a b r t h =>
    cases j
    · exact h
    · exact h.swap

omit [FiniteDimensional ℝ E] in
theorem sum_pairs (δ : ℝ) (j : Bool) {M : Type*} [AddCommMonoid M] (f : d.blocks → M) :
    (∑ b : d.blocks, if paired δ b.val then f b else 0) =
      ∑ i ∈ pairs d δ j, f i.val := by
  rw [pairs, sum_filter]
  let g (b : d.blocks) := if paired δ b.val then f b else 0
  have he : ∑ b ∈ active d δ j, g b = ∑ b : d.blocks, g b := by
    refine sum_subset (subset_univ _) ?_
    intro b _ hb
    have hu : ¬paired δ b.val = true := by
      intro hp
      exact hb (mem_filter.mpr ⟨mem_univ _, by simp [hp]⟩)
    simp [g, hu]
  rw [← show ∑ b ∈ active d δ j, g b =
      ∑ b : d.blocks, if paired δ b.val then f b else 0 from he]
  exact ((active d δ j).sum_attach g).symm

omit [FiniteDimensional ℝ E] in
theorem B_eq (δ : ℝ) (j : Bool) :
    B d δ = ∑ i ∈ pairs d δ j, (s i.val.val) ^ 2 :=
  sum_pairs d δ j (fun b => (s b.val) ^ 2)

omit [FiniteDimensional ℝ E] in
theorem B_nonneg (δ : ℝ) : 0 ≤ B d δ := by
  rw [B_eq d δ false]
  exact sum_nonneg fun _ _ => sq_nonneg _

omit [FiniteDimensional ℝ E] in
theorem pairs_card (δ : ℝ) (j : Bool) : (pairs d δ j).card = pairCount d δ := by
  simpa only [pairCount, sum_const, smul_eq_mul, Nat.cast_id, mul_one]
    using (sum_pairs d δ j (fun _ => (1 : ℕ))).symm

end Axes

omit [FiniteDimensional ℝ E] in
theorem active_high (δ : ℝ) (j : Bool) (i : active d δ j) :
    (if j then Q else P) (hi i.val.val j) = 0 := by
  by_cases hm : i ∈ pairs d δ j
  · exact (paired_angle d δ j i hm).high
  have ht := (mem_filter.mp i.property).2
  have hn : ¬paired δ i.val.val = true := fun h => hm (mem_filter.mpr ⟨mem_univ _, h⟩)
  generalize i.val.val = b at ht hn ⊢
  cases b with
  | line v hv hp hq =>
    cases j
    · simp [lineType, paired] at ht
      exact ht.1
    · simp [lineType, paired] at ht
      exact ht.2
  | plane => simp [lineType, hn] at ht

omit [FiniteDimensional ℝ E] in
theorem hi_orthonormal (δ : ℝ) (j : Bool) :
    Orthonormal ℝ (fun i : active d δ j => hi i.val.val j) := by
  refine ⟨fun i => (i.val.val.frame_orthonormal j).1 _, fun i k hne => ?_⟩
  have ht := d.orthogonal.spaces i.val.property k.val.property
    (fun he => hne (Subtype.ext (Subtype.ext he)))
  exact Submodule.inner_right_of_mem_orthogonal (i.val.val.frame_mem j _)
    (ht (k.val.val.frame_mem j _))

omit [FiniteDimensional ℝ E] in
theorem lo_orthonormal (δ : ℝ) (j : Bool) :
    Orthonormal ℝ (fun i : active d δ (!j) => lo i.val.val j) := by
  refine ⟨fun i => (i.val.val.frame_orthonormal j).1 _, fun i k hne => ?_⟩
  have ht := d.orthogonal.spaces i.val.property k.val.property
    (fun he => hne (Subtype.ext (Subtype.ext he)))
  exact Submodule.inner_right_of_mem_orthogonal (i.val.val.frame_mem j _)
    (ht (k.val.val.frame_mem j _))

omit [FiniteDimensional ℝ E] in
theorem direct_hi (b : Block P Q) (j : Bool) :
    lo b (!j) = c b • hi b j - s b • lo b j := by
  cases b with
  | line v hv hp hq =>
    change v = (1 : ℝ) • v - (0 : ℝ) • v
    rw [one_smul, zero_smul, sub_zero]
  | plane a b r t h =>
    cases j
    · rfl
    · exact h.low_inverse.symm

omit [FiniteDimensional ℝ E] in
theorem direct_lo_plane {δ : ℝ} (b : Block P Q) (hp : paired δ b = true) (j : Bool) :
    hi b (!j) = s b • hi b j + c b • lo b j := by
  cases b with
  | line => simp [paired] at hp
  | plane a b r t h =>
    cases j
    · rfl
    · exact h.high_inverse.symm

omit [FiniteDimensional ℝ E] in
theorem s_c (b : Block P Q) : 0 ≤ s b ∧ 0 < c b ∧ (s b) ^ 2 + (c b) ^ 2 = 1 := by
  cases b with
  | line => simp [s, c]
  | plane a b r t h => exact ⟨h.s_pos.le, h.c_pos, h.circle⟩

/-- Include one so that the minimum is well-defined even with no
paired planes. The result is the squared minimum diagonal coefficient. -/
def coefficients (δ : ℝ) : Finset ℝ :=
  insert 1 ((d.blocks.filter fun b => paired δ b).image fun b => c b ^ 2)

def bSq (δ : ℝ) := (coefficients d δ).min' ⟨1, mem_insert_self ..⟩

omit [FiniteDimensional ℝ E] in
theorem bSq_le_one (δ : ℝ) : bSq d δ ≤ 1 :=
  min'_le (coefficients d δ) 1 (mem_insert_self ..)

omit [FiniteDimensional ℝ E] in
theorem le_bSq {δ : ℝ} (hδ : δ ≤ 1) : δ ≤ bSq d δ := by
  erw [bSq, le_min'_iff]
  intro y hy
  rcases mem_insert.mp hy with rfl | hy
  · exact hδ
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
  have hp := (mem_filter.mp hb).2
  cases b with
  | line => simp [paired] at hp
  | plane a b r t h => exact of_decide_eq_true hp

omit [FiniteDimensional ℝ E] in
theorem bSq_pos (δ : ℝ) : 0 < bSq d δ := by
  erw [bSq, lt_min'_iff]
  intro y hy
  rcases mem_insert.mp hy with rfl | hy
  · exact one_pos
  obtain ⟨b, _, rfl⟩ := mem_image.mp hy
  exact pow_pos (s_c b).2.1 2

omit [FiniteDimensional ℝ E] in
theorem bSq_le_c (δ : ℝ) (j : Bool) (i : active d δ j) :
    bSq d δ ≤ c i.val.val ^ 2 := by
  have h := (mem_filter.mp i.property).2
  rcases Bool.or_eq_true_iff.mp h with hl | hp
  · generalize i.val.val = b at hl ⊢
    cases b with
    | line => simpa only [c, one_pow] using bSq_le_one d δ
    | plane => simp [lineType] at hl
  · apply min'_le (coefficients d δ)
    exact mem_insert_of_mem (mem_image.mpr ⟨_, mem_filter.mpr ⟨i.val.property, hp⟩, rfl⟩)

omit [FiniteDimensional ℝ E] in
theorem inverse_bound (δ : ℝ) (j : Bool) (x : active d δ j → ℝ) :
    bSq d δ * ∑ i, (x i / c i.val.val) ^ 2 ≤ ∑ i, x i ^ 2 := by
  rw [mul_sum]
  refine sum_le_sum fun i _ =>
    (mul_le_mul_of_nonneg_right (bSq_le_c d δ j i) (sq_nonneg _)).trans_eq ?_
  rw [← mul_pow, mul_div_cancel₀ _ (s_c i.val.val).2.1.ne']

omit [FiniteDimensional ℝ E] in
theorem cross_bound {g γ : ℝ} (hg : 0 < g) (hγ : 0 < γ) (hδ : γ * √g ≤ 1) :
    g / bSq d (γ * √g) ≤ √g / γ := by
  rw [div_le_div_iff₀ (bSq_pos d _) hγ]
  calc
    _ = √g * (γ * √g) := by rw [mul_left_comm, ← sq, sq_sqrt hg.le, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_bSq d hδ) (sqrt_nonneg _)

omit [FiniteDimensional ℝ E] in
theorem active_low (δ : ℝ) (j : Bool) (i : active d δ j) :
    (if j then P else Q) (lo i.val.val (!j)) = lo i.val.val (!j) := by
  by_cases hm : i ∈ pairs d δ j
  · rw [direct_hi]
    exact (paired_angle d δ j i hm).low'
  have ht := (mem_filter.mp i.property).2
  have hn : ¬paired δ i.val.val = true := fun h => hm (mem_filter.mpr ⟨mem_univ _, h⟩)
  generalize i.val.val = b at ht hn ⊢
  cases b with
  | line v hv hp hq =>
    cases j
    · simp [lineType, paired] at ht
      exact hq.resolve_left ht.2
    · simp [lineType, paired] at ht
      exact hp.resolve_left ht.1
  | plane => simp [lineType, hn] at ht

private theorem active_sum_block (δ : ℝ) (j : Bool) (f : E → E → ℝ)
    (b : Block P Q) (hb : b ∈ d.blocks) :
    (∑ k : Fin b.dim,
      let i : d.Index := ⟨⟨b, hb⟩, k⟩
      if tag d δ i = (!j, j) then f (first d δ i) (second d (partner d δ i)) else 0) =
    if lineType (!j) j b || paired δ b then
      (if j then f (lo b false) (hi b true) else f (hi b false) (lo b true)) else 0 := by
  dsimp only
  cases b with
  | line v hv hp hq =>
    erw [Fin.sum_univ_one, tag_line d δ hb]
    unfold first second partner
    erw [d.basis_apply, d.basis_apply]
    cases j <;> simp [lineType, paired, hi, lo, Block.frame] <;> rfl
  | plane a b r t h =>
    erw [Fin.sum_univ_two, tag_plane d δ hb, tag_plane d δ hb]
    unfold first second partner
    erw [d.basis_apply, d.basis_apply, d.basis_apply, d.basis_apply]
    by_cases hm : t ^ 2 < δ
    · cases j <;> simp [lineType, paired, hm, not_le.mpr hm]
    · cases j <;> simp [lineType, marked, paired, hm, le_of_not_gt hm] <;> rfl

/-- An arbitrary cost on matched axes agrees with its sum over the
corresponding single-user block, including all unpaired lines. -/
theorem active_sum (δ : ℝ) (j : Bool) (f : E → E → ℝ) :
    (∑ i, if tag d δ i = (!j, j) then f (first d δ i) (second d (partner d δ i)) else 0) =
      ∑ i : active d δ j, if j then f (lo i.val.val false) (hi i.val.val true)
        else f (hi i.val.val false) (lo i.val.val true) := by
  let g (b : d.blocks) := if j then f (lo b.val false) (hi b.val true)
    else f (hi b.val false) (lo b.val true)
  rw [Fintype.sum_sigma]
  refine Eq.trans ?_ ((active d δ j).sum_attach g).symm
  rw [active, sum_filter]
  exact sum_congr rfl fun b _ => active_sum_block d δ j f b.val b.property

/-- The two frames use identical vectors for the joint high and joint
low components, including all marked planes. -/
theorem common_axis (δ : ℝ) (i : d.Index) (h : (tag d δ i).1 = (tag d δ i).2) :
    first d δ i = second d (partner d δ i) := by
  obtain ⟨⟨b, hb⟩, k⟩ := i
  unfold first second partner
  rw [d.basis_apply, d.basis_apply]
  cases b with
  | line v hv hp hq => rfl
  | plane a b r t ha =>
    have hm : t ^ 2 < δ := by
      by_contra hn
      change Fin 2 at k
      erw [tag_plane d δ hb k] at h
      fin_cases k <;> simp [hn] at h
    simp [marked, paired, hm, not_le.mpr hm]

omit [FiniteDimensional ℝ E] in
/-- Passing to the direct frame can only alter a single-user sum on
the paired coordinates. -/
theorem active_diff (δ : ℝ) (j : Bool) (f : E → ℝ) :
    (∑ i : active d δ j, f (hi i.val.val j)) -
      (∑ i : active d δ j, f (lo i.val.val (!j))) =
      ∑ i ∈ pairs d δ j, (f (hi i.val.val j) - f (lo i.val.val (!j))) := by
  rw [← sum_sub_distrib]
  symm
  apply sum_subset (subset_univ _)
  intro i _ hn
  have hp := (mem_filter.mp i.property).2
  have hu : ¬paired δ i.val.val = true := fun h => hn (mem_filter.mpr ⟨mem_univ _, h⟩)
  generalize i.val.val = b at hp hu ⊢
  cases b with
  | line v hv hP hQ => exact sub_self (f v)
  | plane => simp [lineType, hu] at hp

end Six.Frames

import Letters.Channel
import Letters.FiniteLabels

/-! Finite approximation of Gaussian Han–Kobayashi letters. First quantize
both signals without changing the labels. For each fixed pair of alphabets,
replace each label by the cell of its own conditional probability vector.
Both receivers use the same two cells. -/

noncomputable section

namespace Letters.Channel

open MeasureTheory ProbabilityTheory Filter Smoothed
open scoped Topology MeasureTheory

variable {n : ℕ}

def Input.quantized (x : Input n) (k : ℕ) : Input n :=
  { x with
    X := fun ω => Quantize.quantizer k (x.X ω)
    measurable_X := (Quantize.quantizer k).measurable.comp x.measurable_X
    energy := Quantize.square_integrable x.measurable_X.aemeasurable x.energy k }

theorem Input.quantized_finite (x : Input n) (k : ℕ) :
    (Set.range (x.quantized k).X).Finite :=
  Quantize.finite_range k x.X

theorem Input.quantized_power_le (x : Input n) (k : ℕ) : (x.quantized k).power ≤ x.power :=
  div_le_div_of_nonneg_right (Quantize.power_le x.measurable_X.aemeasurable x.energy k)
    (Nat.cast_nonneg _)

theorem Input.tendsto_quantized_power (x : Input n) :
    Tendsto (fun k => (x.quantized k).power) atTop (𝓝 x.power) :=
  (Quantize.tendsto_power x.measurable_X.aemeasurable x.energy).div_const _

theorem tendsto_quantized_row (a : ℝ) (x y : Input n) (u v : Bool) :
    Tendsto (fun k => row a (x.quantized k) (y.quantized k) u v) atTop
      (𝓝 (row a x y u v)) := by
  have hL : Measurable (fun ω : x.Ω × y.Ω => x.label ω.1) := x.measurable_label.comp measurable_fst
  have hR : Measurable (fun ω : x.Ω × y.Ω => y.label ω.2) := y.measurable_label.comp measurable_snd
  have h {W : Type} [MeasurableSpace W] {L : x.Ω × y.Ω → W} (hl : Measurable L) (c : ℝ) :=
    quantized_combination hl (x.measurable_X.comp measurable_fst)
      (y.measurable_X.comp measurable_snd) (x.energy.comp_fst y.μ) (y.energy.comp_snd x.μ) c a
  have hr : Tendsto (fun k => residual a (x.quantized k) (y.quantized k)) atTop
      (𝓝 (residual a x y)) := by
    simpa only [zero_smul, zero_add] using! h hR 0
  refine Tendsto.const_mul _ (Tendsto.sub ?_ hr)
  cases u <;> cases v
  · simpa only [one_smul] using! h (measurable_const (a := ())) 1
  · simpa only [one_smul] using! h hR 1
  · simpa only [one_smul] using! h hL 1
  · simpa only [one_smul] using! h (hL.prodMk hR) 1

section Finite

variable {Ω W V : Type} {M N : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [mW : MeasurableSpace W]
    [mV : MeasurableSpace V] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {L : Ω → W} {R : Ω → V}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MeasurableSpace κ] [MeasurableSingletonClass κ]
    {A : Ω → ι} {B : Ω → κ}

open Quantize

private theorem conditional_atoms [Nonempty ι] (hL : Measurable L) (hA : Measurable A) :
    μ[atom ∘ A | mW.comap L] =ᵐ[μ] fun ω => (law (condDistrib A L μ (L ω)) id).prob := by
  suffices hh : ∀ᵐ ω ∂μ, ∀ i, μ[atom ∘ A | mW.comap L] ω i =
      (law (condDistrib A L μ (L ω)) id).prob i from hh.mono fun _ h => funext h
  refine ae_all_iff.mpr fun i => ?_
  filter_upwards [atom_condExp (μ := μ) (m := mW.comap L) hA i,
    condDistrib_ae_eq_condExp (μ := μ) hL hA (measurableSet_singleton i)] with ω ha hb
  simp only [law, Measure.map_id]
  exact ha.trans hb.symm

/-- The actual entropy conditional on a label is the mean of the entropies
of the finite Gaussian mixtures with their conditional atomic weights. -/
theorem entropyGiven_finite (hL : Measurable L) (hA : Measurable A) (z : ι → Space n) :
    entropyGiven μ L (z ∘ A) =
      ∫ ω, FiniteLabels.entropy z (μ[atom ∘ A | mW.comap L] ω) ∂μ := by
  have : Nonempty ι := Nonempty.map A (nonempty_of_isProbabilityMeasure μ)
  have hz := measurable_of_finite z
  rw [entropyGiven_comp hL hA hz, conditional,
    integral_map hL.aemeasurable (measurable_entropy (condDistrib A L μ) hz).aestronglyMeasurable]
  refine integral_congr_ae ?_
  filter_upwards [conditional_atoms (μ := μ) hL hA] with ω hw
  rw [hw, FiniteLabels.entropy_eq]
  exact finite_entropy (μ := condDistrib A L μ (L ω)) measurable_id z

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] [IsProbabilityMeasure μ] in
private theorem cell_apply (L : Ω → W) (A : Ω → ι) (k : ℕ) (ω : Ω) :
    cell μ (mW.comap L) (atom ∘ A) k ω =
      quantizer k (μ[atom ∘ A | mW.comap L] ω) := rfl

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] [IsProbabilityMeasure μ] in
private theorem cell_finite (L : Ω → W) (A : Ω → ι) (k : ℕ) :
    (Set.range (cell μ (mW.comap L) (atom ∘ A) k : Ω → (ι → ℝ))).Finite := by
  exact @SimpleFunc.finite_range' Ω (mW.comap L) (ι → ℝ) (cell μ (mW.comap L) (atom ∘ A) k)

/-- A cell chosen by one sender alone agrees almost surely with the cell
formed after adjoining the other sender's independent sample. -/
private theorem cell_comp {Γ : Type} [MeasurableSpace Γ] {ν : Measure Γ} [IsProbabilityMeasure ν]
    {f : Γ → Ω} (hf : MeasurePreserving f ν μ) (hL : Measurable L) (hA : Measurable A) (k : ℕ) :
    (cell μ (mW.comap L) (atom ∘ A) k : Ω → _) ∘ f =ᵐ[ν]
      cell ν (mW.comap (L ∘ f)) (atom ∘ (A ∘ f)) k := by
  have : Nonempty ι := Nonempty.map A (nonempty_of_isProbabilityMeasure μ)
  have he : condDistrib (A ∘ f) (L ∘ f) ν = condDistrib A L μ := by
    rw [condDistrib, condDistrib]
    congr 1
    exact (Measure.map_map (hL.prodMk hA) hf.measurable).symm.trans
      (by rw [hf.map_eq])
  have hc := conditional_atoms (μ := ν) (hL.comp hf.measurable) (hA.comp hf.measurable)
  have hl := hf.quasiMeasurePreserving.ae_eq_comp (conditional_atoms (μ := μ) hL hA)
  simp only [law, he, Function.comp_apply] at hc hl
  filter_upwards [hl.trans hc.symm] with ω hw
  rw [Function.comp_apply, cell_apply, cell_apply]
  exact congrArg (⇑(quantizer k)) hw

private def seen (μ : Measure Ω) [IsProbabilityMeasure μ] (L : Ω → W) (R : Ω → V)
    (Y : Ω → Space n) (u v : Bool) : ℝ :=
  match u, v with
  | true, true => entropyGiven μ (fun ω => (L ω, R ω)) Y
  | false, true => entropyGiven μ R Y
  | true, false => entropyGiven μ L Y
  | false, false => entropyGiven μ (fun _ => ()) Y

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
private theorem select_atom (A : Ω → ι) (m : MeasurableSpace Ω) (u : Bool) (ω : Ω) :
    μ[atom ∘ A | FiniteLabels.givenLabel u m] ω =
      if u then μ[atom ∘ A | m] ω else FiniteLabels.prior (mΩ := mΩ) μ A := by
  cases u
  · simp only [FiniteLabels.givenLabel, Bool.false_eq_true, ite_false, condExp_bot]
    rfl
  · rfl

open FiniteLabels in
private theorem seen_finite (hL : Measurable L) (hR : Measurable R)
    (hA : Measurable A) (x : ι → Space n) (u v : Bool) :
    seen μ L R (x ∘ A) u v = ∫ ω, FiniteLabels.entropy x
      (μ[atom ∘ A | givenLabel u (mW.comap L) ⊔ givenLabel v (mV.comap R)] ω) ∂μ := by
  cases u <;> cases v
  · simpa only [givenLabel, Bool.false_eq_true, ite_false, sup_idem,
      MeasurableSpace.comap_const] using! entropyGiven_finite (μ := μ)
        (measurable_const (a := ())) hA x
  · simpa only [givenLabel, Bool.false_eq_true, ite_false, ite_true, bot_sup_eq] using!
      entropyGiven_finite (μ := μ) hR hA x
  · simpa only [givenLabel, Bool.false_eq_true, ite_false, ite_true, sup_bot_eq] using!
      entropyGiven_finite (μ := μ) hL hA x
  · simp only [givenLabel, ite_true]
    rw [← MeasurableSpace.comap_prodMk L R]
    exact entropyGiven_finite (μ := μ) (hL.prodMk hR) hA x

open FiniteLabels in
private theorem seen_row_eq (hM : M ≤ mΩ) (hN : N ≤ mΩ) (hi : Indep M N μ)
    (hL : Measurable[M] L) (hR : Measurable[N] R) (hA : Measurable[M] A) (hB : Measurable[N] B)
    (x : ι → Space n) (z : κ → Space n) (u v : Bool) :
    (2 / (n : ℝ)) * (seen μ L R (fun ω => x (A ω) + z (B ω)) u v -
      entropyGiven μ R (z ∘ B)) = expectedRow μ (mW.comap L) (mV.comap R) A B x z u v := by
  let Y := fun ij : ι × κ => x ij.1 + z ij.2
  have ha := hA.mono hM le_rfl
  have hb := hB.mono hN le_rfl
  have hu : givenLabel u (mW.comap L) ≤ M := by
    cases u
    · exact bot_le
    · exact hL.comap_le
  have hv : givenLabel v (mV.comap R) ≤ N := by
    cases v
    · exact bot_le
    · exact hR.comap_le
  have h₁ := integrable_conditional (μ := μ) (sup_le (hu.trans hM) (hv.trans hN))
    (ha.prodMk hb) Y
  have h₂ := integrable_conditional (μ := μ) (hR.comap_le.trans hN) hb z
  change (2 / (n : ℝ)) * (seen μ L R (Y ∘ (fun ω => (A ω, B ω))) u v -
    entropyGiven μ R (z ∘ B)) = _
  rw [seen_finite (hL.mono hM le_rfl) (hR.mono hN le_rfl) (ha.prodMk hb),
    entropyGiven_finite (hR.mono hN le_rfl) hb, ← integral_sub h₁ h₂, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [conditional_joint hM hN hi hu hv hA hB] with ω hw
  rw [← hw, select_atom, select_atom]
  simp only [FiniteLabels.row, Space, finrank_euclideanSpace_fin]
  rfl

private theorem given_congr {L' : Ω → W} (h : L =ᵐ[μ] L') (Y : Ω → Space n) :
    entropyGiven μ L Y = entropyGiven μ L' Y := by
  rw [entropyGiven, entropyGiven, Measure.map_congr h, condDistrib_congr_right h]

private theorem seen_congr {L' : Ω → W} {R' : Ω → V}
    (h : L =ᵐ[μ] L') (k : R =ᵐ[μ] R') (Y : Ω → Space n) (u v : Bool) :
    seen μ L R Y u v = seen μ L' R' Y u v := by
  cases u <;> cases v
  · rfl
  · exact given_congr k Y
  · exact given_congr h Y
  · exact given_congr (h.prodMk k) Y

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] [IsProbabilityMeasure μ] in
private theorem measurable_cell (hL : Measurable[M] L) (A : Ω → ι) (k : ℕ) :
    Measurable[M] (cell μ (mW.comap L) (atom ∘ A) k : Ω → (ι → ℝ)) :=
  Measurable.of_comap_le ((coarse_le k).trans hL.comap_le)

private theorem tendsto_seen_row (hM : M ≤ mΩ) (hN : N ≤ mΩ) (hi : Indep M N μ)
    (hL : Measurable[M] L) (hR : Measurable[N] R) (hA : Measurable[M] A) (hB : Measurable[N] B)
    (x : ι → Space n) (z : κ → Space n) (u v : Bool) :
    Tendsto (fun k =>
      (2 / (n : ℝ)) * (seen μ (cell μ (mW.comap L) (atom ∘ A) k)
        (cell μ (mV.comap R) (atom ∘ B) k) (fun ω => x (A ω) + z (B ω)) u v -
        entropyGiven μ (cell μ (mV.comap R) (atom ∘ B) k) (z ∘ B))) atTop
      (𝓝 ((2 / (n : ℝ)) * (seen μ L R (fun ω => x (A ω) + z (B ω)) u v -
        entropyGiven μ R (z ∘ B)))) := by
  rw [seen_row_eq hM hN hi hL hR hA hB]
  refine (FiniteLabels.tendsto_expectedRow (μ := μ) (hL.comap_le.trans hM)
    (hR.comap_le.trans hN) (hA.mono hM le_rfl) (hB.mono hN le_rfl) x z u v).congr' ?_
  filter_upwards with k
  exact (seen_row_eq hM hN hi (measurable_cell (μ := μ) hL A k)
    (measurable_cell (μ := μ) hR B k) hA hB x z u v).symm

end Finite

section Coarsening

open Quantize
open scoped Classical

/-- Only the sender's own law enters its label replacement. -/
def Input.coarsened (x : Input n) (hx : (Set.range x.X).Finite) (k : ℕ) : Input n :=
  letI := hx.fintype
  let A := Set.rangeFactorization x.X
  { x with
    W := Set.range x.X → ℝ
    labelSpace := inferInstance
    borel := inferInstance
    label := cell x.μ (x.labelSpace.comap x.label) (atom ∘ A) k
    measurable_label := measurable_cell x.measurable_label A k }

theorem Input.coarsened_finite (x : Input n) (hx : (Set.range x.X).Finite) (k : ℕ) :
    (Set.range (x.coarsened hx k).label).Finite := by
  let _ := hx.fintype
  exact cell_finite (μ := x.μ) x.label (Set.rangeFactorization x.X) k

theorem Input.coarsened_power (x : Input n) (hx : (Set.range x.X).Finite) (k : ℕ) :
    (x.coarsened hx k).power = x.power := rfl

private theorem output_seen (a : ℝ) (x y : Input n) (u v : Bool) :
    output a x y u v = seen (x.μ.prod y.μ) (x.label ∘ Prod.fst) (y.label ∘ Prod.snd)
      (fun ω => x.X ω.1 + a • y.X ω.2) u v := by
  cases u <;> cases v <;> rfl

/-- Simultaneous convergence for every choice of side information. -/
theorem tendsto_coarsened_row (a : ℝ) (x y : Input n)
    (hx : (Set.range x.X).Finite) (hy : (Set.range y.X).Finite) (u v : Bool) :
    Tendsto (fun k => row a (x.coarsened hx k) (y.coarsened hy k) u v) atTop
      (𝓝 (row a x y u v)) := by
  let _ := hx.fintype
  let _ := hy.fintype
  let μ := x.μ.prod y.μ
  let M := x.space.comap (Prod.fst : x.Ω × y.Ω → x.Ω)
  let N := y.space.comap (Prod.snd : x.Ω × y.Ω → y.Ω)
  let : MeasurableSpace (x.Ω × y.Ω) := x.space.prod y.space
  have hi : Indep M N μ := indepFun_prod (μ := x.μ) (ν := y.μ) measurable_id measurable_id
  have hf : Measurable[M] (Prod.fst : x.Ω × y.Ω → x.Ω) := Measurable.of_comap_le le_rfl
  have hg : Measurable[N] (Prod.snd : x.Ω × y.Ω → y.Ω) := Measurable.of_comap_le le_rfl
  have ha := x.measurable_X.rangeFactorization
  have hb := y.measurable_X.rangeFactorization
  have ht := tendsto_seen_row measurable_fst.comap_le measurable_snd.comap_le hi
    (x.measurable_label.comp hf) (y.measurable_label.comp hg) (ha.comp hf) (hb.comp hg)
    (fun i => i.val) (fun j => a • j.val) u v
  unfold row
  simp_rw [output_seen]
  refine ht.congr' ?_
  filter_upwards with k
  have hL := cell_comp (measurePreserving_fst (μ := x.μ) (ν := y.μ)) x.measurable_label ha k
  have hR := cell_comp (measurePreserving_snd (μ := x.μ) (ν := y.μ)) y.measurable_label hb k
  exact congrArg ((2 / (n : ℝ)) * ·) (congrArg₂ (· - ·)
    (seen_congr hL.symm hR.symm (fun w => x.X w.1 + a • y.X w.2) u v)
    (given_congr hR.symm (fun w => a • y.X w.2)))

end Coarsening

/-- Finiteness of the two alphabets, with no restriction on the underlying
sample space. -/
def Input.FiniteAlphabet (x : Input n) : Prop :=
  (Set.range x.X).Finite ∧ (Set.range x.label).Finite

private def approx (x : Input n) (k l : ℕ) : Input n :=
  (x.quantized k).coarsened (x.quantized_finite k) l

private theorem close_rows (a : ℝ) (x y : Input n) (k : ℕ) :
    ∀ᶠ l in atTop, ∀ u v, dist (row a (x.quantized k) (y.quantized k) u v)
      (row a (approx x k l) (approx y k l) u v) ≤ 1 / ((k : ℝ) + 1) := by
  refine eventually_all.mpr fun u => eventually_all.mpr fun v => ?_
  have h := tendsto_coarsened_row a (x.quantized k) (y.quantized k)
    (x.quantized_finite k) (y.quantized_finite k) u v
  filter_upwards [Metric.tendsto_nhds.mp h _ (by positivity : 0 < 1 / ((k : ℝ) + 1))]
    with l hl
  rw [dist_comm]
  exact hl.le

/-- A common sequence of finite laws works for all eight rows. Neither
power exceeds the original power, and both powers converge. -/
theorem finite_approximation (a b : ℝ) (x y : Input n) :
    ∃ X Y : ℕ → Input n,
      (∀ k, (X k).FiniteAlphabet ∧ (Y k).FiniteAlphabet ∧
        (X k).power ≤ x.power ∧ (Y k).power ≤ y.power) ∧
      Tendsto (fun k => (X k).power) atTop (𝓝 x.power) ∧
      Tendsto (fun k => (Y k).power) atTop (𝓝 y.power) ∧
      (∀ u v, Tendsto (fun k => row a (X k) (Y k) u v) atTop (𝓝 (row a x y u v))) ∧
      (∀ u v, Tendsto (fun k => row b (Y k) (X k) u v) atTop (𝓝 (row b y x u v))) := by
  choose l hl using fun k => ((close_rows a x y k).and (close_rows b y x k)).exists
  refine ⟨fun k => approx x k (l k), fun k => approx y k (l k), ?_,
    x.tendsto_quantized_power, y.tendsto_quantized_power, ?_, ?_⟩
  · intro k
    exact ⟨⟨x.quantized_finite k,
      (x.quantized k).coarsened_finite (x.quantized_finite k) (l k)⟩,
      ⟨y.quantized_finite k, (y.quantized k).coarsened_finite (y.quantized_finite k) (l k)⟩,
      x.quantized_power_le k, y.quantized_power_le k⟩
  · intro u v
    exact (tendsto_quantized_row a x y u v).congr_dist
      (squeeze_zero (fun _ => dist_nonneg) (fun k => (hl k).1 u v)
        tendsto_one_div_add_atTop_nhds_zero_nat)
  · intro u v
    exact (tendsto_quantized_row b y x u v).congr_dist
      (squeeze_zero (fun _ => dist_nonneg) (fun k => (hl k).2 u v)
        tendsto_one_div_add_atTop_nhds_zero_nat)


open Price

/-- An affine bound for every pair of finite alphabets passes to arbitrary
laws in the same dimension, with the same coefficients and intercept. -/
theorem affine_of_finite {a b g η Q C p q : ℝ}
    (h : ∀ x y : Input n, (Set.range x.X).Finite → (Set.range y.X).Finite →
      (Set.range x.label).Finite → (Set.range y.label).Finite →
      F g η Q (rows a b x y).S (rows a b x y).T (rows a b x y).D ≤
        C + p * x.power + q * y.power)
    (x y : Input n) :
    F g η Q (rows a b x y).S (rows a b x y).T (rows a b x y).D ≤
      C + p * x.power + q * y.power := by
  obtain ⟨X, Y, hf, hx, hy, ha, hb⟩ := finite_approximation a b x y
  have hs := (ha false false).add (hb true true)
  have ht := (hb false false).add (ha true true)
  have hd := (ha true false).add (hb true false)
  have hF := (hs.add ht).add ((((ht.sub hs).const_mul (γ g η)).add
    ((hd.sub hs).const_mul (m g η))).div_const Q)
  refine le_of_tendsto_of_tendsto' hF (((hx.const_mul p).const_add C).add (hy.const_mul q)) ?_
  intro k
  obtain ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩, -, -⟩ := hf k
  exact h (X k) (Y k) h₁ h₃ h₂ h₄

end Letters.Channel

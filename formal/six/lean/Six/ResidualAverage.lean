import Six.ResidualMarginal
import Six.FrameClean
import Six.LabelClass
import Six.ResidualSplit
import Six.ResidualProject

/-! The shared coordinates have the same reference as in the full
reading. We keep the other coordinates as pure noise when computing
this marginal. This lets the two divergences use a common basis. -/

noncomputable section
namespace Six.PilotCharge

open Letters Letters.Entropy Letters.Channel Letters.ShiftLaw
open Label Comparison MeasureTheory Real Finset
open scoped RealInnerProductSpace

variable {n : ℕ} (x : Word n) (k : Constants) (d : Design x)
    (s : Labels x k d) (E : Finset (Fin d.dimV))

def eSignal (i : Fin d.count) :=
  FineRotation.diag d.basis (fun l => if l ∈ E then 1 else 0) (d.symbol i)

def eClass (r : ℝ) (p : Law (Fin d.count)) :=
  HeatBlocks.D d.basis p (center p (eSignal x d E)) d.Q (fun _ => r)

def eReading (r : ℝ) (y : Space d.dimK) :=
  ∑ a, (s y).weight.prob a * eClass x d E r ((s y).post a)

/-- Translating the mixture by its posterior mean changes only the
reference moments. The entropy can be evaluated on fixed symbols. -/
theorem integrable_eReading (r : ℝ)
    (hw : Measurable (fun y => (s y).weight.prob))
    (hp : Measurable (fun y a => ((s y).post a).prob)) :
    Integrable (eReading x k d s E r) (law x k d) := by
  let V := eSignal x d E
  let U (p : Fin d.count → ℝ) := ∑ a, p a • V a
  let f (p : Fin d.count → ℝ) :=
    (∑ l, (log (d.Q l+r) + ((∑ a, p a * ⟪d.basis l,V a - U p⟫^2)+r)/(d.Q l+r) - 1)) -
      (2 * gaussian (FineDiagonal.centers d.basis V (fun _ => r)) p +
        (∑ _l : Fin d.dimV, log r) -
        (Module.finrank ℝ (Space d.dimV) : ℝ)*(1+log (2*π)))
  have hu : Continuous U := continuous_finsetSum _ fun a _ =>
    (continuous_apply a).smul continuous_const
  have he (l : Fin d.dimV) :
      Continuous (fun p : Fin d.count → ℝ => ∑ a, p a * ⟪d.basis l,V a - U p⟫^2) :=
    continuous_finsetSum _ fun a _ => (continuous_apply a).mul
      ((continuous_const.inner (continuous_const.sub hu)).pow 2)
  have hf : ContinuousOn f (FiniteLabels.laws (Fin d.count)) := by
    refine ContinuousOn.sub ?_ (((continuousOn_const.mul
      (FiniteLabels.continuousOn_entropy _)).add continuousOn_const).sub continuousOn_const)
    have hsum : Continuous (fun p : Fin d.count → ℝ =>
        ∑ l, (log (d.Q l+r) + ((∑ a, p a * ⟪d.basis l,V a - U p⟫^2)+r)/(d.Q l+r) - 1)) :=
      continuous_finsetSum _ fun l _ =>
        (continuous_const.add (((he l).add continuous_const).div_const _)).sub continuous_const
    exact hsum.continuousOn
  have h (p : Law (Fin d.count)) : eClass x d E r p = f p.prob := by
    have hs : FineDiagonal.centers d.basis (center p V) (fun _ => r) =
        fun i => FineDiagonal.centers d.basis V (fun _ => r) i -
          FineRotation.diag d.basis (fun _ => (√r)⁻¹) (U p.prob) := by
      funext i
      exact map_sub (FineRotation.diag d.basis (fun _ => (√r)⁻¹)) (V i) (U p.prob)
    unfold eClass HeatBlocks.D HeatBlocks.H
    erw [hs, entropy_sub p (FineDiagonal.centers d.basis V (fun _ => r))
      (FineRotation.diag d.basis (fun _ => (√r)⁻¹) (U p.prob))]
    simp only [f,gaussian_eq]
    rfl
  unfold eReading
  simp_rw [h]
  exact integrable_avg s (law x k d) hw hp hf

theorem eClass_anti (p : Law (Fin d.count)) (hQ : ∀ i, 0 ≤ d.Q i) :
    AntitoneOn (fun r => eClass x d E r p) (Set.Ioi 0) := by
  have hd := fun t (ht : 0 < t) =>
    HeatBlocks.D_derivative_scalar d.basis p (center p (eSignal x d E)) d.Q ht
      (fun i => add_pos_of_nonneg_of_pos (hQ i) ht)
  apply antitoneOn_of_deriv_nonpos (convex_Ioi _)
  · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
  · exact fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
  intro t ht
  change deriv (fun u => HeatBlocks.D d.basis p (center p (eSignal x d E))
    d.Q (fun _ => u)) t ≤ 0
  rw [(hd t (interior_subset ht)).deriv]
  exact neg_nonpos.mpr (sum_nonneg fun i _ => HeatBlocks.J_nonneg _ _ _ _ _ _)

variable {r δ u c : ℝ}

/-- The pointwise estimate is used only in classes of positive weight.
Both heats can charge the same marginal at the earlier time r. -/
theorem average_split
    (hw : Measurable (fun y => (s y).weight.prob))
    (hp : Measurable (fun y a => ((s y).post a).prob))
    (ho : ∀ y, (s y).Optimal (units (√r) d.symbol) (1+δ))
    (hr : 0 < r) (hd : 0 < δ) (hu : r ≤ u) (hQ : ∀ i, 0 ≤ d.Q i)
    (h : ∀ p : Law (Fin d.count), ClassBounds d.symbol r (1+δ) p →
      HeatBlocks.D d.basis p (center p d.symbol) d.Q (fun _ => u) ≤
        eClass x d E u p + c * ∑ l ∈ Eᶜ, HeatBlocks.energy d.basis p (center p d.symbol) l) :
    (∫ y, deviation x k d s u y ∂law x k d) ≤
      (∫ y, eReading x k d s E r y ∂law x k d) +
        c * (∫ y, partEnergy x k d s Eᶜ y ∂law x k d) := by
  have hi := integrable_eReading x k d s E r hw hp
  have hb := (integrable_partEnergy x k d s Eᶜ hw hp).const_mul c
  rw [← integral_const_mul, ← integral_add hi hb]
  apply integral_mono (integrable_deviation_of x k d s u hw hp) (hi.add hb)
  intro y
  rw [Pi.add_apply, deviation, FineBlock.condD, eReading, partEnergy, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro a _
  rw [mul_left_comm c, ← mul_add]
  rcases ((s y).weight.nonneg a).eq_or_lt with ha | ha
  · rw [← ha,zero_mul,zero_mul]
  apply mul_le_mul_of_nonneg_left _ ha.le
  let p := (s y).post a
  have hc : ClassBounds d.symbol r (1+δ) p :=
    Split.Optimal.classBounds (ho y) hr (lt_add_of_pos_right _ hd) ha
  have he : ((conditional x k d y).fiber (s y) a).X = center p d.symbol := by
    funext l
    simp only [conditional, Word.fiber, Word.μ, center, smul_sub, sum_sub_distrib,
      ← sum_smul, ((s y).post a).total, one_smul,p]
    abel
  rw [he]
  exact (h p hc).trans (add_le_add_left
    (eClass_anti x d E p hQ (Set.mem_Ioi.mpr hr) (Set.mem_Ioi.mpr (hr.trans_le hu)) hu) _)

end Six.PilotCharge

namespace Six.FrameClean.Table

open Letters Letters.Entropy Letters.Channel Letters.ShiftLaw
open Label Comparison FrameBridge FrameLabel PilotCharge MeasureTheory Real

variable {n : ℕ} {k : Constants} {v : Reference} {t : Scales k v}
    {P Q : Space n →ₗ[ℝ] Space n} {x : Word n}
    {d : Planes.Decomposition P Q} {w : ℝ} {j : Bool}
    (T : Table t x d w j)

local notation "F" => design d w j x v
local notation "E" => FrameCleanRef.shared d w j

def sharedDev := ∫ y, eReading x k F T.s E t.r y ∂law x k F

private theorem average (r : Row)
    (hb : r.eB = T.disclosure.residualPower (highAxis d w (!j)))
    {u c : ℝ} (hu : t.r ≤ u)
    (h : ∀ p : Law (Fin (F).count), ClassBounds (F).symbol t.r (1+t.δ) p →
      HeatBlocks.D (F).basis p (center p (F).symbol) (F).Q (fun _ => u) ≤
        eClass x F E u p + c * ∑ l ∈ Eᶜ, HeatBlocks.energy (F).basis p (center p (F).symbol) l) :
    T.dev u ≤ T.sharedDev + c * r.eB := by
  rw [hb, T.measured.2]
  exact average_split x k F T.s E T.hw T.hp T.optimal t.r_pos t.δ_pos hu
    (fun i => (FrameLabel.reference d w j x v i).elim (fun h => h.ge)
      (fun h => t.private_nonnegative.trans_eq h.symm)) h

private theorem cost (r z : Row) (hg : 0 < v.g) (hδ : t.δ ≤ 1)
    (hW : 1/t.r ≤ t.W) (hk : t.W*t.δ ≤ k.res)
    (he : T.sharedDev ≤ t.W*t.δ*v.g*(r.Dstar+z.Dstar))
    (hw : T.dev t.r ≤ T.sharedDev + (1/t.r)*r.eB)
    (hu : T.dev 1 ≤ T.sharedDev + t.δ*r.eB) :
    T.dev t.r ≤ t.W*residual v r z ∧ T.dev 1 ≤ k.res*residual v r z := by
  have hw₀ : 0 ≤ t.W := zero_le_one.trans t.W_large
  have hD := mul_nonneg hg.le (add_nonneg r.hDstar z.hDstar)
  have he' : T.sharedDev ≤ t.W*t.δ*(v.g*(r.Dstar+z.Dstar)) := he.trans_eq (mul_assoc _ _ _)
  have hu' := mul_le_mul_of_nonneg_right t.W_large t.δ_pos.le
  rw [one_mul] at hu'
  constructor
  · have hl := he'.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hw₀ hδ) hD)
    refine hw.trans ((add_le_add hl (mul_le_mul_of_nonneg_right hW r.heB)).trans ?_)
    unfold Comparison.residual
    rw [mul_add _ (r.eB + z.eB),add_comm]
    exact add_le_add_left (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right z.heB) hw₀) _
  · have hl := he'.trans (mul_le_mul_of_nonneg_right hk hD)
    refine hu.trans ((add_le_add hl (mul_le_mul_of_nonneg_right (hu'.trans hk) r.heB)).trans ?_)
    unfold Comparison.residual
    rw [mul_add _ (r.eB + z.eB),add_comm]
    exact add_le_add_left (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right z.heB) k.res_nonneg) _

end Six.FrameClean.Table


namespace Six.PilotCharge

open Letters Letters.Entropy Letters.Channel Letters.ShiftLaw
open Label Comparison MeasureTheory Real Finset

section Joint
variable {ι κ Ω : Type} [Fintype ι] [Fintype κ] [MeasurableSpace Ω] {m : ℕ}

/-- A mixture divergence is integrable as a function of its probability
table. In particular no lower bound on posterior probabilities is needed. -/
private theorem integrable_centerD (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : Ω → Law ι) (hp : Measurable (fun z => (p z).prob))
    (V : ι → Space m) {g : ℝ} (hg : 0 < g) (B : ℝ) :
    Integrable (fun z => Heat.D (p z) (center (p z) V) g B) μ := by
  let M := (Module.finrank ℝ (Space m) : ℝ)
  let U (q : ι → ℝ) := ∑ i, q i • V i
  let f (q : ι → ℝ) :=
    M*log B + ((∑ i, q i * ‖V i - U q‖^2) + M*g)/B - M -
      (2 * (gaussian (units (√g) V) q + M*log (√g)) - M*(1+log (2*π)))
  have hu : Continuous U := continuous_finsetSum _ fun i _ =>
    (continuous_apply i).smul continuous_const
  have he : Continuous (fun q : ι → ℝ => ∑ i, q i * ‖V i - U q‖^2) :=
    continuous_finsetSum _ fun i _ =>
      (continuous_apply i).mul (((continuous_const.sub hu).norm).pow 2)
  have hf : ContinuousOn f (FiniteLabels.laws ι) :=
    ((continuousOn_const.add ((he.continuousOn.add continuousOn_const).div_const _)).sub
      continuousOn_const).sub ((continuousOn_const.mul
        ((FiniteLabels.continuousOn_entropy _).add continuousOn_const)).sub continuousOn_const)
  have heq (q : Law ι) : Heat.D q (center q V) g B = f q.prob := by
    have hh : units (√g) (center q V) = fun i => units (√g) V i - (√g)⁻¹ • U q.prob := by
      funext i
      exact smul_sub _ _ _
    rw [Heat.D, Heat.H, scaledEntropy_eq (sqrt_pos.mpr hg), hh, entropy_sub]
    simp only [f,gaussian_eq]
    rfl
  simp_rw [heq]
  exact integrable_posterior μ p hp hf

def joinedD (V : ι → Space m) (W : κ → Space m) (a g B : ℝ) (p : Law ι) (q : Law κ) :=
  Heat.D (mix p q) (center (mix p q) (fun z => V z.1 + a • W z.2)) g B

theorem joinedD_eq (V : ι → Space m) (W : κ → Space m) (a g B : ℝ) (p : Law ι) (q : Law κ) :
    joinedD V W a g B p q =
      Heat.D (mix p q) (fun z => center p V z.1 + a • center q W z.2) g B := by
  have hm : (∑ z, (mix p q).prob z • (V z.1 + a • W z.2)) =
      (∑ i, p.prob i • V i) + a • (∑ i, q.prob i • W i) := by
    rw [Fintype.sum_prod_type]
    simp only [mix, mul_smul, smul_add, sum_add_distrib, ← smul_sum,
      ← sum_smul, q.total, p.total, one_smul, smul_comm _ a]
  unfold joinedD
  congr 1
  funext z
  rw [center, hm, center, center, smul_sub]
  abel

end Joint

variable {n m : ℕ} (x y : Word n) (k : Constants)
    (d : Design x) (e : Design y) (s : Labels x k d) (l : Labels y k e)
    (V : Fin d.count → Space m) (W : Fin e.count → Space m) (a g B : ℝ)

def starReading (z : Space d.dimK × Space e.dimK) :=
  ∑ i, ∑ j, ((s z.1).weight.prob i * (l z.2).weight.prob j) *
    joinedD V W a g B ((s z.1).post i) ((l z.2).post j)

def star := ∫ z, starReading x y k d e s l V W a g B z ∂(law x k d).prod (law y k e)

theorem integrable_starReading
    (hw : Measurable (fun y => (s y).weight.prob))
    (hp : Measurable (fun y i => ((s y).post i).prob))
    (hw' : Measurable (fun y => (l y).weight.prob))
    (hp' : Measurable (fun y i => ((l y).post i).prob)) (hg : 0 < g) :
    Integrable (starReading x y k d e s l V W a g B) ((law x k d).prod (law y k e)) := by
  unfold starReading
  refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
  let p (z : Space d.dimK × Space e.dimK) := mix ((s z.1).post i) ((l z.2).post j)
  have hm : Measurable (fun z => (p z).prob) :=
    Measurable.of_eval fun u =>
      ((measurable_pi_apply u.1).comp ((measurable_pi_apply i).comp (hp.comp measurable_fst))).mul
      ((measurable_pi_apply u.2).comp ((measurable_pi_apply j).comp (hp'.comp measurable_snd)))
  have hi := integrable_centerD ((law x k d).prod (law y k e)) p hm
    (fun z => V z.1 + a • W z.2) hg B
  have hwz : Measurable (fun z : Space d.dimK × Space e.dimK =>
      (s z.1).weight.prob i * (l z.2).weight.prob j) :=
    ((measurable_pi_apply i).comp (hw.comp measurable_fst)).mul
      ((measurable_pi_apply j).comp (hw'.comp measurable_snd))
  unfold joinedD
  refine hi.norm.mono' (hwz.aestronglyMeasurable.mul hi.aestronglyMeasurable) ?_
  filter_upwards with z
  let q := mix (s z.1).weight (l z.2).weight
  have hq : q.prob (i,j) ≤ 1 := by
    rw [← q.total]
    exact single_le_sum (fun b _ => q.nonneg b) (mem_univ (i,j))
  rw [norm_mul, Real.norm_of_nonneg (mul_nonneg ((s z.1).weight.nonneg i)
    ((l z.2).weight.nonneg j))]
  exact mul_le_of_le_one_left (norm_nonneg _) hq

end Six.PilotCharge


namespace Six.PilotCharge

open Letters Letters.Entropy Letters.Channel Letters.ShiftLaw
open Label Comparison MeasureTheory Real Finset

variable {n m : ℕ} (x y : Word n) (k : Constants)
    (d : Design x) (e : Design y) (s : Labels x k d) (l : Labels y k e)
    (V : Fin d.count → Space m) (W : Fin e.count → Space m)
    (E : Finset (Fin d.dimV)) (a b g B : ℝ) {r δ C : ℝ}

private theorem finite_pair {α β : Type} [Fintype α] [Fintype β]
    (p : Law α) (q : Law β) (U : α → ℝ) (M : α → β → ℝ) (N : β → α → ℝ)
    (h : ∀ i j, 0 < p.prob i → 0 < q.prob j → U i ≤ C * (M i j + N j i)) :
    (∑ i, p.prob i * U i) ≤ C * ((∑ i, ∑ j, (p.prob i * q.prob j) * M i j) +
      (∑ j, ∑ i, (q.prob j * p.prob i) * N j i)) := by
  rw [sum_comm (f := fun j i => (q.prob j * p.prob i) * N j i),
    ← sum_add_distrib, mul_sum]
  apply sum_le_sum
  intro i _
  have he : p.prob i * U i = ∑ j, (p.prob i * q.prob j) * U i := by
    rw [← sum_mul, ← mul_sum, q.total, mul_one]
  rw [he, ← sum_add_distrib, mul_sum]
  apply sum_le_sum
  intro j _
  rw [mul_comm (q.prob j), ← mul_add, mul_left_comm C]
  rcases (p.nonneg i).eq_or_lt with hi | hi
  · rw [← hi, zero_mul, zero_mul, zero_mul]
  rcases (q.nonneg j).eq_or_lt with hj | hj
  · rw [← hj, mul_zero, zero_mul, zero_mul]
  exact mul_le_mul_of_nonneg_left (h i j hi hj) (mul_nonneg hi.le hj.le)

/-- Average a comparison on pairs of positive classes against the
independent pilot laws. The second receiver sees the swapped order. -/
theorem average_pair
    (hw : Measurable (fun y => (s y).weight.prob))
    (hp : Measurable (fun y i => ((s y).post i).prob))
    (hw' : Measurable (fun y => (l y).weight.prob))
    (hp' : Measurable (fun y i => ((l y).post i).prob))
    (ho : ∀ z, (s z).Optimal (units (√r) d.symbol) (1+δ))
    (ho' : ∀ z, (l z).Optimal (units (√r) e.symbol) (1+δ))
    (hr : 0 < r) (hd : 0 < δ) (hg : 0 < g)
    (h : ∀ p q, ClassBounds d.symbol r (1+δ) p → ClassBounds e.symbol r (1+δ) q →
      eClass x d E r p ≤ C * (joinedD V W a g B p q + joinedD W V b g B q p)) :
    (∫ z, eReading x k d s E r z ∂law x k d) ≤
      C * (star x y k d e s l V W a g B + star y x k e d l s W V b g B) := by
  have hi := (integrable_eReading x k d s E r hw hp).comp_fst (law y k e)
  have h₁ := integrable_starReading x y k d e s l V W a g B hw hp hw' hp' hg
  have h₂ := (integrable_starReading y x k e d l s W V b g B hw' hp' hw hp hg).swap
  have he : (∫ z : Space d.dimK × Space e.dimK, eReading x k d s E r z.1
      ∂(law x k d).prod (law y k e)) = ∫ z, eReading x k d s E r z ∂law x k d := by
    rw [integral_fun_fst (eReading x k d s E r), probReal_univ, one_smul]
  erw [← he, star, star, ← integral_prod_swap (starReading y x k e d l s W V b g B),
    ← integral_add h₁ h₂, ← integral_const_mul]
  apply integral_mono hi ((h₁.add h₂).const_mul C)
  intro z
  exact finite_pair (s z.1).weight (l z.2).weight
    (fun i => eClass x d E r ((s z.1).post i))
    (fun i j => joinedD V W a g B ((s z.1).post i) ((l z.2).post j))
    (fun j i => joinedD W V b g B ((l z.2).post j) ((s z.1).post i))
    (fun i j hi hj => h _ _
      (Split.Optimal.classBounds (ho z.1) hr (lt_add_of_pos_right _ hd) hi)
      (Split.Optimal.classBounds (ho' z.2) hr (lt_add_of_pos_right _ hd) hj))

end Six.PilotCharge


namespace Six.FrameClean.Table

open Letters.Channel Comparison FrameBridge FrameLabel PilotCharge MeasureTheory

variable {n : ℕ} {k : Constants} {v : Reference} {t : Scales k v}
    {P Q : Space n →ₗ[ℝ] Space n} {x : Word n}
    {d : Planes.Decomposition P Q} {w : ℝ} {j : Bool}
    (T : Table t x d w j)

local notation "F" => design d w j x v
local notation "E" => FrameCleanRef.shared d w j

/-- Only the shared-coordinate comparison at heat r remains. The
complementary energy is measured on the disclosed experiment. -/
theorem residual_bounds (r z : Row)
    (hb : r.eB = T.disclosure.residualPower (highAxis d w (!j)))
    (hg : 0 < v.g) (hδ : t.δ ≤ 1) (hW : 1/t.r ≤ t.W) (hk : t.W*t.δ ≤ k.res)
    (he : T.sharedDev ≤ t.W*t.δ*v.g*(r.Dstar+z.Dstar)) :
    T.dev t.r ≤ t.W*Comparison.residual v r z ∧ T.dev 1 ≤ k.res*Comparison.residual v r z := by
  have hQ : ∀ i ∈ Eᶜ, (F).Q i = 0 := by
    intro i hi
    refine (FrameCleanRef.reference d w j x v i).trans ?_
    exact ite_eq_right (Finset.mem_compl.mp hi)
  have hr : t.r ≤ 1 := t.r_small.le.trans (by norm_num)
  refine T.cost r z hg hδ hW hk he (T.average r hb le_rfl ?_) (T.average r hb hr ?_)
  · intro p _
    exact ResidualSplit.warm (F).basis p (F).symbol (F).Q E t.r_pos hQ
  · intro p hp
    exact ResidualSplit.unit (F).basis p (F).symbol (F).Q E hQ t.r_pos hr t.δ_pos hp

end Six.FrameClean.Table



namespace Six.FrameClean.Table

open Letters Letters.Channel Letters.Entropy Letters.ShiftLaw
open Comparison FrameLabel PilotCharge MeasureTheory Finset

variable {n : ℕ} {k : Constants} {v : Reference} {t : Scales k v}
    {P Q : Space n →ₗ[ℝ] Space n} {x y : Word n}
    {d : Planes.Decomposition P Q} {w : ℝ} {j j' : Bool}
    (T : Table t x d w j) (U : Table t y d w j')

local notation "F" => design d w j x v
local notation "G" => design d w j' y v
local notation "X" => (fun i => ResidualProject.project d w j (PilotCharge.Design.symbol F i))
local notation "Y" => (fun i => ResidualProject.project d w j' (PilotCharge.Design.symbol G i))

/-- The two posterior residuals are added in the same physical order on
the shared axes. The receiver chooses the real coefficient a. -/
def star (a : ℝ) :=
  PilotCharge.star x y k F G T.s U.s X Y a v.g (v.g*v.r + v.g*(1+v.g*v.r))

theorem star_nonneg (a : ℝ) (hg : 0 < v.g) : 0 ≤ T.star U a := by
  have hp := t.private_nonnegative
  have hB : 0 < v.g*v.r + v.g*(1+v.g*v.r) :=
    add_pos_of_nonneg_of_pos hp (mul_pos hg (add_pos_of_pos_of_nonneg one_pos hp))
  unfold Six.FrameClean.Table.star PilotCharge.star starReading
  refine integral_nonneg fun z => sum_nonneg fun i _ => sum_nonneg fun l _ =>
    mul_nonneg (mul_nonneg ((T.s z.1).weight.nonneg i) ((U.s z.2).weight.nonneg l)) ?_
  exact Heat.D_nonneg _ _ hg hB


/-- The divergence of each marginal is controlled by the sum of the
two receiver costs. Both signs of each mixing coefficient are allowed. -/
theorem shared_bound (a b B : ℝ) (ha : a^2 = v.g) (hb : b^2 = v.g) (hg : 0 < v.g)
    (hxb : v.g*v.r ≤ B*v.g) (hB : 3 ≤ B) (hd1 : t.δ ≤ 1)
    (hsmall : 64*B*v.g ≤ t.δ*t.r) (hW : 32*B/t.r ≤ t.W) :
    T.sharedDev ≤ t.W*t.δ*v.g*(T.star U a + U.star T b) := by
  have hc := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hW t.δ_pos.le) hg.le
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc
    (add_nonneg (T.star_nonneg U a hg) (U.star_nonneg T b hg)))
  refine average_pair x y k F G T.s U.s X Y (FrameCleanRef.shared d w j) a b v.g
    (v.g*v.r + v.g*(1+v.g*v.r)) T.hw T.hp U.hw U.hp T.optimal U.optimal
    t.r_pos t.δ_pos hg ?_
  intro p q hp hq
  let u := ResidualPair.word p X
  let z := ResidualPair.word q Y
  have hr : t.r ≤ 1 := t.r_small.le.trans (by norm_num)
  have he := ResidualPair.pair u z ha hb hg t.private_nonnegative hxb hB t.r_pos hr
    t.δ_pos hd1 hsmall le_rfl
    (ResidualPair.projected (ResidualProject.project d w j)
      (ResidualProject.project_std d w j) p (F).symbol t.δ_pos hp.noGain)
    (ResidualPair.projected (ResidualProject.project d w j')
      (ResidualProject.project_std d w j') q (G).symbol t.δ_pos hq.noGain)
  have hz := z.D_nonneg t.r_pos (add_pos_of_nonneg_of_pos t.private_nonnegative t.r_pos)
  have he' := (le_add_of_nonneg_right hz).trans he
  rw [u.D_eq_heat, (u.join z a).D_eq_heat, (z.join u b).D_eq_heat] at he'
  rw [joinedD_eq, joinedD_eq]
  exact (ResidualProject.D_project d w j x v p (F).symbol t.r_pos).trans_le he'

end Six.FrameClean.Table

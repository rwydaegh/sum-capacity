import Six.EntranceRealPower
import Six.EntranceRealResidual

/-! The shared row energy is exactly the first shared residual power
plus the gain times the second, for both signs of the cross coefficient. -/

noncomputable section
namespace Six.EntranceReal.Pilots

open Letters Letters.Channel Letters.Entropy Letters.ShiftLaw
  MeasureTheory ProbabilityTheory Comparison PilotCharge Finset HeatBlocks
open scoped ENNReal ProbabilityTheory RealInnerProductSpace

private theorem average_add {ι κ : Type} [Fintype ι] [Fintype κ]
    (p : Law ι) (q : Law κ) (f : ι → ℝ) (g : κ → ℝ) (a : ℝ) :
    (∑ i, ∑ j, (p.prob i * q.prob j) * (f i + a * g j)) =
      (∑ i, p.prob i * f i) + a * ∑ j, q.prob j * g j := by
  have he (i : ι) (j : κ) : p.prob i * q.prob j * (f i + a * g j) =
      q.prob j * (p.prob i * f i) + p.prob i * (a * (q.prob j * g j)) := by ring
  simp only [he,sum_add_distrib,← sum_mul,← mul_sum,q.total,p.total,one_mul]

variable {n : ℕ} (x y : Word n) (k : Constants)
    (F : Design x) (G : Design y)
    (s : Labels x k F) (t : Labels y k G)
    (hs : Measurable (fun z => (s z).weight.prob))
    (ht : Measurable (fun z => (t z).weight.prob))
    (hp : Measurable (fun z i => ((s z).post i).prob))
    (hq : Measurable (fun z i => ((t z).post i).prob))
    (S : Finset (Fin F.dimV)) (R : Finset (Fin G.dimV))
    (V : Fin G.count → Space F.dimV) (a : ℝ)

local notation "B" => coarse x y k F G s t hs ht S (Pair.signal F.symbol V a) hp hq
local notation "Ω₀" => joint x y k F G s t hs ht

set_option maxHeartbeats 600000 in
theorem shared_power
    (hv : ∀ p : Law (Fin G.count), (∑ i ∈ S, energy F.basis p (center p V) i) =
      ∑ i ∈ R, energy G.basis p (center p G.symbol) i) :
    (B).inputPower true =
      (∫ z, partEnergy x k F s S z ∂law x k F) +
        a^2 * ∫ z, partEnergy y k G t R z ∂law y k G := by
  let C (z : Side x y F G) := ∑ i ∈ S, energy F.basis ((B).q z) ((B).X z) i
  have hi : Integrable C Ω₀ := integrable_finsetSum S fun i _ => (B).energy_integrable i
  have he (z : Point x y F G) (i : LabelIndex x F) (j : LabelIndex y G) :
      C (z,(i,j)) =
      (∑ l ∈ S, energy F.basis ((s z.1).post i) (center ((s z.1).post i) F.symbol) l) +
      a^2 * ∑ l ∈ R, energy G.basis ((t z.2).post j) (center ((t z.2).post j) G.symbol) l := by
    rw [← hv, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun l _ => ?_
    exact Pair.joined_energy F.basis ((s z.1).post i) ((t z.2).post j) F.symbol V a l
  have hx := integrable_partEnergy x k F s S hs hp
  have hy := integrable_partEnergy y k G t R ht hq
  have ha (z : Point x y F G) :
      (∑ i, ∑ j, ((s z.1).weight.prob i * (t z.2).weight.prob j) * C (z,(i,j))) =
        partEnergy x k F s S z.1 + a^2 * partEnergy y k G t R z.2 := by
    simp_rw [he]
    exact average_add (s z.1).weight (t z.2).weight _ _ (a^2)
  rw [(B).power_eq rfl]
  change (∫ z, ∑ i ∈ (B).shared, energy F.basis ((B).q z) ((B).X z) i ∂Ω₀) = _
  rw [shared_eq]
  change (∫ z, C z ∂Ω₀) = _
  rw [average x y k F G s t hs ht C hi]
  simp_rw [ha]
  erw [integral_add (hx.comp_fst _) ((hy.comp_snd _).const_mul _),
    integral_const_mul,integral_fun_fst (partEnergy x k F s S),
    integral_fun_snd (partEnergy y k G t R),probReal_univ,probReal_univ,one_smul,one_smul]

end Six.EntranceReal.Pilots

namespace Six.EntranceReal.Measured

open Letters Letters.Channel Letters.Entropy Letters.ShiftLaw
  MeasureTheory ProbabilityTheory Comparison Comparison.TwoRows
  PilotCharge FrameLabel FrameClean FrameBridge

variable {n : ℕ} {k : Constants} {v : Reference} {t : Scales k v}
    {P Q : Space n →ₗ[ℝ] Space n} {x y : Word n}
    {d : Planes.Decomposition P Q} {w : ℝ} {j j' : Bool}
    (T : Table t x d w j) (U : Table t y d w j') (a : ℝ)

local notation "F" => FrameLabel.design d w j x v
local notation "G" => FrameLabel.design d w j' y v
local notation "S" => FrameCleanRef.shared d w j
local notation "R" => FrameCleanRef.shared d w j'

set_option maxHeartbeats 650000 in
theorem shared_power (ha : a^2 = v.g) :
    (original T U a).inputPower true =
      T.disclosure.residualPower (AngleTerminal.shared d w j) +
      v.g * U.disclosure.residualPower (AngleTerminal.shared d w j') := by
  rw [T.measured.1,U.measured.1,← ha]
  exact Pilots.shared_power x y k F G T.s U.s T.hw U.hw T.hp U.hp S R
    (padded x y d w j j' v) a (fun p =>
      Pair.projected_energy (F).basis p S (ResidualProject.order d w j)
        (G).basis R (ResidualProject.order d w j') (G).symbol)

theorem power (ha : a^2 = v.g) (f : Frame) (i z : Row)
    (he : i.mom.e = T.disclosure.residualPower (AngleTerminal.shared d w j) - f.nE*(v.g*v.r))
    (he' : z.mom.e = U.disclosure.residualPower (AngleTerminal.shared d w j') - f.nE*(v.g*v.r))
    (hb : i.eB = T.disclosure.residualPower (highAxis d w (!j))) (l : Bool) :
    (original T U a).inputPower l = noiseExcess v i z l + length f z l * offset v l := by
  cases l
  · rw [(original T U a).private_power rfl,private_cost]
    simp [noiseExcess,offset,hb]
  · rw [shared_power T U a ha]
    simp only [noiseExcess,length,offset,ite_true,he,he']
    ring

end Six.EntranceReal.Measured

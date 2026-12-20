import Six.RealFlowExperiment
import Six.RealFlowPower
import Six.RealFlowPlaced
import Six.RealFlowTrial
import Six.RealFlowOrthogonal

/-! The two measured receivers provide all the inputs to the
entropy path, including the transport cost at each heat. -/

noncomputable section
namespace Six.EntranceReal.RealFlow

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs Real Finset
  Comparison Comparison.TwoRows FrameLabel FrameClean MeanDegrade SyncJoin
open scoped Classical RealInnerProductSpace

variable {n : ℕ} {k : Constants} {v : Reference} {t : Scales k v}
    {P Q : Space n →ₗ[ℝ] Space n} {x y : Word n}
    {d : Planes.Decomposition P Q} {w : ℝ} {j : Bool}
    {T : Table t x d w (!j)} {U : Table t y d w j}
    {ι Λ : Type} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MeasurableSpace Λ]

local notation "I" => Frames.active d w (!j)
local notation "q" => Fintype.card (↥(I) ⊕ Fin 0)
local notation "r" => Fintype.card (parts d w (!j))
local notation "W" => (T.disclosure.experiment.Ω × U.disclosure.experiment.Ω) × Space q
local notation "G" => design d w (!j) x v
local notation "E" => FrameLabel.direct d w (!j)
local notation "R" => Stop.assigned d w (!j)
local notation "Ξ" => CoupledSpace W (Space n × Space n) n r

variable (c : Classes ι (Fin (Fintype.card (parts d w (!j)))) (Space (Fintype.card (parts d w (!j)))) Λ)
    (D : T.PilotDraw) (F : U.PilotDraw) (a : ℝ) (b : Heats) (s : ℝ) (f : Frame)
    (i z : Row) (h : PilotCharge.Record x k (design d w (!j) x v) T.s v i z)

local notation "L" => frameScale x d w (!j) v k b
local notation "J" => MeanDegrade.input x k G T.s L
local notation "Y" => replacement F b J s x (input_meas x k G T.s h L) (input_lp x k G T.s h L)

set_option maxHeartbeats 1700000 in
theorem physical_experiment (m : Smoothing k b) {δ : ℝ} (hv : Valid v δ)
    (hg : 5*v.g ≤ b.η₀) (hD : D.Matched) (ha : a = s * √v.g)
    (hb : c.e = (G).basis) (hr : c.row = fun i => decide (i ∈ FrameCleanRef.shared d w (!j)))
    (hn : ∀ l, ((univ.filter (fun i => c.row i = l)).card : ℝ) = length f z l)
    (hz : ∀ l, c.inputPower l = noiseExcess v i z l + length f z l * offset v l)
    (hy : (Y).Power R E k v f z)
    (hp : ∀ u ∈ Set.Icc b.ell 1, Nonempty (Measured.Placed c D F a b u)) :
    Nonempty (Experiment c k v f i z b R E (fun _ => 1) (MeanDegrade.kept d w k v)
      (receiver D F a) (Y).packed (Ξ)) := by
  have hk (j₀ : d.Index) (_ : (R) j₀ = none) : 0 < MeanDegrade.kept d w k v j₀ := by
    unfold MeanDegrade.kept
    split
    · exact (initial_bounds k v b m hv false).1
    · exact hv.hg
  have hx := receiver_power D F b s h a hv ha f z hy
  refine experiment_exists (K := parts d w (!j)) (β₀ := fun _ => 1) f i z m hv hg hn hz hk hx hy ?_
  intro u hu
  obtain ⟨p⟩ := hp u hu
  let L₀ : Space n →L[ℝ] Space r := (HeatBlocks.rootMap (G).basis
    (fun j₀ => variance k v b u (decide (j₀ ∈ FrameCleanRef.shared d w (!j))))).comp
      (G).part.toContinuousLinearMap
  subst a
  exact ⟨p.p,⟨placed_alignment c D F _ b s h u p (shift_law D F b s u h hv hD) hb hr⟩,
    placed_orthogonal c D F _ b u p hb (physical_orthogonal F (s * √v.g) T L₀)⟩

end Six.EntranceReal.RealFlow

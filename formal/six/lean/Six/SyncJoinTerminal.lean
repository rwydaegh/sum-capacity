import Six.SyncJoinTags
import Six.SyncJoinPilot

/-! Terminal value for the actual label experiment. The low signal
already contains the first pilot noise. The high signal is the scaled
mean of the symbol in the class selected from that pilot. -/

noncomputable section
namespace Six.SyncJoin

open MeasureTheory ProbabilityTheory InformationTheory Letters Letters.Channel
  Real Comparison PilotCharge
open scoped ENNReal

variable {n : ℕ} (x : Word n) (k : Constants) (d : Design x) (s : Labels x k d)
  {v : Reference} {i j : Row} (h : Record x k d s v i j) {T w : ℝ}
  (a : Fin d.dimV → ℝ)

def mean := HeatBlocks.inverseRoot d.basis a ∘ tagMean x k d s

def signal (z : Source x d) := mean x k d s a (z.1,z.2.1)

include h in
theorem mean_meas : Measurable (mean x k d s a) :=
  (HeatBlocks.inverseRoot d.basis a).continuous.measurable.comp (tagMean_meas x k d s h)

theorem mean_bound (z : Tag x d) :
    ‖mean x k d s a z‖ ≤ ‖HeatBlocks.inverseRoot d.basis a‖ * ‖d.symbol‖ :=
  ((HeatBlocks.inverseRoot d.basis a).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (MeanDegrade.tagMean_bound x k d s z) (norm_nonneg _))

include h in
theorem signal_meas : Measurable (signal x k d s a) :=
  (mean_meas x k d s h a).comp (measurable_fst.prodMk measurable_snd.fst)

theorem signal_lp : MemLp (signal x k d s a) 2 (source x k d s h) :=
  bounded_lp _ (signal_meas x k d s h a) (fun z => mean_bound x k d s a (z.1,z.2.1))

def info (T w : ℝ) :=
  ∫ y, 2 * (ListIndex.info (FineInformation.added (terminalPrior x k d s h T y).fst
    (mean x k d s a) id w) (terminalPrior x k d s h T y).fst).toReal ∂terminalLaw x k d s h T

theorem info_eq (T : ℝ) (hw : 0 < w) :
    info x k d s h a T w = 2 * Smoothed.entropyGiven (trials x k d s h T)
      (terminal x k d) (fun z => (√w)⁻¹ • signal x k d s a z.1) - d.dimV * (1+log (2*π)) := by
  let : Nonempty (Fin d.count) := Label.nonempty_of_law (prior x k d 0)
  let f : Tag x d × Fin d.count → Space d.dimV := fun z => (√w)⁻¹ • mean x k d s a z.1
  have hf : Measurable f := ((mean_meas x k d s h a).comp measurable_fst).const_smul (√w)⁻¹
  have he := Smoothed.entropyGiven_comp (μ := trials x k d s h T)
    (terminal_meas x k d) (retained_meas x d) hf
  exact (tag_average (terminalLaw x k d s h T) (terminalPrior x k d s h T)
    (mean_meas x k d s h a) (mean_bound x k d s a) hw).trans
      (congrArg (fun r => 2*r - d.dimV * (1+log (2*π))) he.symm)

theorem measured (hθ : 0 < k.θ) (hT : 0 < T) (hw : 0 < w) (P : Fin d.dimK → ℝ)
    (hp : ∀ l, 0 ≤ P l) :
    exitValue (source x k d s h) (pilot x k d) (signal x k d s a)
      (fun l => P l+k.θ) (fun _ => T) w =
      info x k d s h a T w - FramePilotRef.atHeat x d P (k.θ+T) := by
  have he := conditional_exit (pilot_meas x k d) (signal_meas x k d s h a)
    (pilot_lp x k d s h) (signal_lp x k d s h a) (fun _ => hT)
    (P := fun l => P l+k.θ) (fun l => add_pos (add_pos_of_nonneg_of_pos (hp l) hθ) hT) hw
  dsimp only at he
  simp only [FineBlock.gaussian_const] at he
  rw [he, info_eq x k d s h a T hw, ← pilot_kl x k d s h hθ hT.le P hp]
  rfl

theorem info_antitone (T : ℝ) (b : Heats) (hw : 1+b.ξend ≤ w) :
    info x k d s h a T w ≤ MeanDegrade.terminalInfo x k d s h T b a := by
  have hb : 0 < 1+b.ξend := by
    by_contra! hneg
    have hu := mul_nonpos_of_nonpos_of_nonneg hneg b.ell_pos.le
    unfold Heats.ell at hu
    linarith only [hu, b.noise, b.ξ_pos]
  have hc := MeanDegrade.compare d.basis (fun _ => 1) (terminalLaw x k d s h T)
    (heatedTrial x k d s h T (1+b.ξ)) (mean_meas x k d s h a) (mean_bound x k d s a)
    (fun _ => one_pos) hb (w := w) (fun _ => by simpa using hw)
  have he : HeatBlocks.inverseRoot d.basis (fun _ => 1) ∘ mean x k d s a = mean x k d s a := by
    funext z
    simp [HeatBlocks.inverseRoot, FineRotation.diag_const]
  rw [he] at hc
  refine le_trans (le_of_eq ?_) hc
  simp only [info, FineBlock.meanRead, heatedTrial, FineBlock.heated_fst, FineBlock.block_const]
  rfl

theorem measured_le (hθ : 0 < k.θ) (hT : 0 < T) (b : Heats)
    (hw : 1+b.ξend ≤ w) (hw' : 0 < w) (P : Fin d.dimK → ℝ) (hp : ∀ l, 0 ≤ P l) :
    exitValue (source x k d s h) (pilot x k d) (signal x k d s a)
      (fun l => P l+k.θ) (fun _ => T) w ≤
      MeanDegrade.terminalInfo x k d s h T b a - FramePilotRef.atHeat x d P (k.θ+T) := by
  rw [measured x k d s h a hθ hT hw' P hp]
  exact sub_le_sub (info_antitone x k d s h a T b hw) le_rfl

end Six.SyncJoin

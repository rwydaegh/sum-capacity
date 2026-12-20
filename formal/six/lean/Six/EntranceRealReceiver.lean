import Six.EntranceRealRelease
import Six.EntranceRealInterferer
import Six.EntranceRealWitness

/-! The two actual measured tables give the coarse receiver classes
and the classes of the interfering word. A single refinement of each
table works along the whole heat path. The remaining information inputs
describe joint laws, without a divergence, decay or score estimate. -/

noncomputable section
namespace Six.EntranceReal.Measured

open Letters Letters.Channel Letters.Entropy MeasureTheory ProbabilityTheory Comparison
  Comparison.TwoRows PilotCharge FrameLabel FrameClean FrameBridge Set Classes

variable {n : ℕ} {k : Constants} {v : Reference} {t : Scales k v}
    {P Q : Space n →ₗ[ℝ] Space n} {x y : Word n}
    {d : Planes.Decomposition P Q} {w : ℝ} {j j' : Bool}
    (T : Table t x d w j) (U : Table t y d w j') (a : ℝ)
    {A D : Type} [MeasurableSpace A] [MeasurableSpace D]
    (r : Refinement (original T U a) A) (s : Refinement (interferer U) D)
    {f : Frame} {i z : Row} {b : Heats} (m : Smoothing k b)
    {δ : ℝ} (hv : Valid v δ) (hg : 5*v.g ≤ b.η₀)
    {H : ℝ → Type} [∀ u, NormedAddCommGroup (H u)] [∀ u, InnerProductSpace ℝ (H u)]
    (path : Reading r.full k v f i z b H)

local notation "G" => FrameLabel.design d w j' y v
local notation "B" => original T U a

include hv hg in
set_option maxHeartbeats 1500000 in
theorem receiver (o : Observation) (ha : a^2 = v.g)
    (hr : 8*t.r ≤ b.η₀) (hl : 1 ≤ m.late) (hδ : t.δ ≤ 1)
    (hsmall : 64*3*v.g ≤ t.δ*t.r) (hw : 32*3/t.r ≤ t.W)
    (hw' : t.W ≤ m.warm) (hk : t.W*t.δ ≤ k.res)
    (hE : i.Dstar = T.star U a) (hB : i.eB = T.disclosure.residualPower (highAxis d w (!j)))
    (hwarm : U.dev t.r ≤ t.W * Comparison.residual v z i)
    (h₁ : r.Release ((B).S k v b 1) k f z)
    (h₂ : s.Release (fun _ => t.r) k f z)
    (h₃ : ∀ u ∈ Icc b.ell (1-b.η₀), r.Visible ((B).S k v b u) s.full
      (variance k v b u true / v.g))
    (hstart : i.Y ≤ kept v f i z + path.ψ 1)
    (hstop : o.ψ₀ = path.φ b.ell + entropyShift k v f z b false + entropyShift k v f z b true)
    (he : o.highEnergy = terminalEnergy k v f z b false + terminalEnergy k v f z b true) :
    Nonempty (PathWitness k v f i z b m o) := by
  have hQ (l) := (offset_bounds (t := t) (x := y) (d := d) (w := w) (j := j') l).1
  have hQ' (l) := (offset_bounds (t := t) (x := y) (d := d) (w := w) (j := j') l).2
  have h₀ : 1 ∈ Icc b.ell 1 := ⟨by unfold Heats.ell; linarith only [b.η_pos],le_rfl⟩
  have hh : 96/t.r*t.δ ≤ k.res := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ t.δ_pos.le) hk
    simpa only [show (32:ℝ)*3=96 by norm_num] using hw
  have hs : 18*v.g ≤ t.δ*t.r := by linarith only [hv.hg,hsmall]
  refine witness s.full (G).Q path m hv hg o t.r_pos hr t.δ_pos.le hδ hs hh hl
    ((B).correlation_refine r.old r.p r.hp (correlation T U a ha))
    ?_ ?_ hQ hQ' ?_ ?_ ?_ hstart hstop he
  · exact ((B).shared_refine r.old r.p r.hp v).trans_le
      ((shared_cost T U a hv.hg).trans hE.symm).le
  · exact ((B).private_refine r.old r.p r.hp).trans_le ((private_cost T U a).trans hB.symm).le
  · have hb := s.release_bound (G).Q (fun _ => t.r) hQ (fun _ => t.r_pos) t.θ_pos h₂
    have hc : Comparison.residual v z i = Comparison.residual v i z := by
      unfold Comparison.residual
      ring
    rw [hc] at hwarm
    exact hb.trans (add_le_add_left ((heated U t.r).trans_le
      (hwarm.trans (mul_le_mul_of_nonneg_right hw' (residual_nonneg v i z hv.hg)))) _)
  · rw [r.coarse rfl,sub_le_iff_le_add']
    exact r.release_bound ((B).Q v) ((B).S k v b 1) ((B).offset_nonneg v hv)
      ((B).pos k v b m hv hg h₀) t.θ_pos h₁
  · intro u hu
    have hu' := late_mem b hu
    rw [r.coarse rfl,sub_le_iff_le_add']
    exact r.visible_bound ((B).Q v) ((B).S k v b u) (G).Q ((B).offset_nonneg v hv)
      ((B).pos k v b m hv hg hu') hQ (div_pos (variance_pos k v b m hv hg hu' true) hv.hg)
      (h₃ u hu)

end Six.EntranceReal.Measured

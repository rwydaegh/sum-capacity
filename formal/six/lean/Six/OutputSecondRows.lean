import Six.OutputSecondBound

/-! The two receivers in TerminalRows.Changes. The same signed
observation supplies the high entropy comparison and the error cost.
No output divergence or pilot loss remains to be chosen. -/

noncomputable section
namespace Six.OutputSecond

open Letters.Channel PilotCharge FrameLabel FramePilotRef Comparison Real
  Frames FrameCov FrameClean TerminalRows PhasePrice FrameBridge

section One

variable {n : ℕ} {k : Constants} {v : Reference} {t : Scales k v}
    {P Q : Space n →ₗ[ℝ] Space n} {x y : Word n}
    {d : Planes.Decomposition P Q} {j : Bool}
    (T : Table t x d (width k v.g) (!j)) (U : Table t y d (width k v.g) j)
    (a : ℝ) (f : Frame) (i z : Row) (u : ℝ) {δ : ℝ}

local notation "ww" => width k v.g
local notation "Z" => OutputError.innovation d ww (!j) k v
local notation "b₀" => bSq d ww

def Inputs : Prop :=
  ∃ E A K₁ K₂ s : ℝ,
    High T U a (E+Z) A f z ∧
    0 ≤ K₁ ∧ 0 ≤ K₂ ∧ OutputError.rate k.θ u k.γ K₁ K₂ ≤ k.fine ∧
    0 ≤ E ∧ E ≤ K₁ * (1+OutputError.d v.g) * (OutputError.M v z i + f.B) ∧
    0 ≤ s ∧ s ≤ (1/C v.g v.s + 1/OutputError.d v.g)/b₀ ∧
    v.a*A ≤ OutputError.amplitude v f i z K₂ b₀ s ∧
    i.err = OutputError.cost k v f z (lowCost y d ww j v) (E+Z) A

theorem output (hv : Valid v δ) (hβα : v.β ≤ v.α) (hs : 6*√v.g ≤ k.θ)
    (hθ : k.θ ≤ 1/2) (hw : ww ≤ 1) (ha : a^2 = v.g)
    (hu : 0 ≤ u) (hu' : k.θ + u < 1)
    (hB : f.B = B d ww)
    (hR : z.R = TerminalRows.charge (x := y) (d := d) (w := ww) (j := j) (v := v) (k := k) u)
    (hn : i.n = Frames.count d ww (!(!j)) (!j)) (hm : z.n = Frames.count d ww (!j) j)
    (hl : f.k₀ = k₀ d ww) (he : f.nE = nE d ww)
    (hpi : i.mom.pp = activeExcess x d ww (!j) v) (hpu : z.mom.pp = activeExcess y d ww j v)
    (hli : i.mom.l = lowExcess x d ww (!j) v) (hlu : z.mom.l = lowExcess y d ww j v)
    (hei : i.mom.e = excess T) (heu : z.mom.e = excess U)
    (hdi : i.Dplus = FramePilotRef.loss x d ww (!j) v 1)
    (hdu : z.Dplus = FramePilotRef.loss y d ww j v 1)
    (hy : i.Y = (x.join y a).H v.g) (hd : i.Dstar = T.star U a)
    (hi : i.info = T.info) (hz : z.bU = U.cleanInfo 1)
    (h : Inputs T U a f i z u) : FrameResidual.Output k v f i z := by
  obtain ⟨E,A,K₁,K₂,s,hh,h₁,h₂,hr,hE,hp,ht,ht',ham,herr⟩ := h
  exact ⟨second T U a hv hβα hs (hθ.trans (by norm_num)) ha f i z hn hm hl he hpi hpu hli hlu
    hei heu hdi hdu hy hd hi hz hh herr.ge,
    OutputError.err (i := i) (j := z) (f := f) (k := k) (v := v) (u := u) y d j hv hβα hw t.θ_pos hθ hs (add_pos_of_pos_of_nonneg t.θ_pos hu)
      hu' hB hR h₁ h₂ hr hE hp ht ht' ham herr.le⟩

end One

end Six.OutputSecond

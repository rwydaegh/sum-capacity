import Six.OutputErrorFlow
import Six.OutputErrorPredict
import Six.OutputSecondRows

/-! # Physical inputs to the two scalar output costs

The risk uses the orthogonal projection of the actual interference.
The entropy increment is the difference of the endpoint values on the
path. The same pilot score controls the disclosure and the path.
-/

noncomputable section
namespace Six.OutputError

open Real Comparison PhasePrice Frames Letters.Channel FrameBridge FrameLabel
  FrameClean PilotCharge TerminalRows Set
open scoped RealInnerProductSpace

variable {n : ℕ} {k : Constants} {v : Reference} {t : Scales k v}
    {P Q : Space n →ₗ[ℝ] Space n} {x y : Word n}
    {a : Planes.Decomposition P Q} {j : Bool}
    (T : Table t x a (width k v.g) (!j)) (U : Table t y a (width k v.g) j)
    (σ : ℝ) (f : Frame) (i z : Row) (u : ℝ)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {δ K Δ : ℝ}

local notation "ww" => width k v.g
local notation "A₀" => Block (active a ww (!j)) E
local notation "B₀" => Block (active a ww j) E
local notation "sn" => sine a ww j
local notation "cs" => cosine a ww j
local notation "q" => (1/C v.g v.s)
local notation "p" => (1/d v.g)
local notation "R₀" => innovation a ww (!j) k v
local notation "D₀" => design a ww j y v

set_option maxHeartbeats 600000 in
theorem inputs (hv : Valid v δ) (hx : v.g*v.r ≤ t.ξ/8)
    (hB : f.B = Frames.B a ww)
    (h : PilotCharge.Record y k (design a ww j y v) U.s v z i)
    (hJ : z.J = U.change) (hD : z.D₁ = U.dev 1)
    (hres : z.D₁ ≤ k.res * Comparison.residual v z i)
    (hK : 0 ≤ K) (hrate : rate k.θ u k.γ (pilotRate t.ξ k.res K)
      (6*((√K+3)+2)) ≤ k.fine)
    (W : Submodule ℝ A₀) [W.HasOrthogonalProjection]
    (A B H μ V : A₀)
    (hH : ∀ l, ‖(H-A) l‖^2 = 1+d v.g)
    (hR : ‖B-μ‖^2 ≤ z.eB)
    (hW : interference a ww (!j) H V ∈ W)
    (S G J O m N Z R : B₀)
    (hN : ∀ l, ‖N l‖^2 = 1+t.ξ/4) (hZ : ∀ l, ‖Z l‖^2 = 1)
    (hO : ‖O-m‖^2 ≤ z.eB)
    (henergy : ‖R‖^2 = i.eB/v.g)
    (hscore : ‖S-q • G‖^2 ≤ K*M v z i)
    (hchange : Δ ≤ pilotInfo y k D₀ U.s h (1+t.ξ/4) -
      pilotInfo y k D₀ U.s h (1+3*t.ξ/4) + d v.g * ‖S-q • G‖^2)
    (hmmse : gap t.ξ * ‖μ-V‖^2 ≤ Δ)
    (F : ℝ → ℝ)
    (h₀ : ⟪linearScore cs q p (scale cs G + scale sn (O+Z)) (scale sn (m+N)) J,R⟫ = 0)
    (hflow : ∀ l ∈ Icc (0:ℝ) 1, ∃ L : Submodule ℝ B₀, ∃ _hL : L.HasOrthogonalProjection,
      linearScore cs q p (scale cs G + scale sn (O+Z) + l • R) (scale sn (m+N)) J ∈ L ∧
      HasDerivAt F (2 * ⟪L.starProjection (fullScore cs p S G J),R⟫) l)
    (hout : let Y := interference a ww (!j) A B
            let e := ‖Y - W.starProjection Y‖^2 + R₀
            OutputSecond.High T U σ e (F 1-F 0) f z ∧
            i.err = cost k v f z (lowCost y a ww j v) e (F 1-F 0)) :
    OutputSecond.Inputs T U σ f i z u := by
  have hm := mean_error y k D₀ U.s h hv.hg t.θ_pos t.ξ_pos t.ξ_small hx hJ hD hres
    hK hscore hchange hmmse
  have hp := predict a ww (!j) W hv.hg t.ξ_pos k.res_nonneg hK hB A B H μ V hH hR hm hW
  have hd := readings a ww j O m N Z (by linarith only [t.ξ_small]) hN hZ hB hO
  have ha := flow a ww j hv hK S G J _ _ R henergy hscore hd h₀ hflow
  exact ⟨_,_,_,_,_,hout.1,(rates_nonneg t.ξ_pos k.res_nonneg hK).2,
    by positivity,hrate,sq_nonneg _,hp,weight_nonneg a ww hv,le_rfl,ha,hout.2⟩

end Six.OutputError

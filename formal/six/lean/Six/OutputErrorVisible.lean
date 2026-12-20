import Six.OutputErrorObserve
import Six.OutputErrorLinear

/-! # The linear correction is observable

The retained observation contains the whitened perturbed coordinate,
the second high reading and the noisy estimate of the private mean.
Undoing the whitening and applying the diagonal correction therefore
requires only these observations.
-/

noncomputable section
namespace Six.OutputError

open Letters MeasureTheory ProbabilityTheory Real FineRotation
open scoped ENNReal ProbabilityTheory RealInnerProductSpace

variable {E Ω B ι : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace Ω] [MeasurableSpace B] (e : OrthonormalBasis ι ℝ E)
    {μ : Measure Ω} {V : Ω → B} {X Y : Ω → E}

local notation "A" => Block ι (Lp ℝ 2 μ)

omit [MeasurableSpace E] [BorelSpace E] in
theorem diag_cancel (a : ι → ℝ) (ha : ∀ i, a i ≠ 0) (z : E) :
    diag e (fun i => (a i)⁻¹) (diag e a z) = z := by
  apply e.repr.injective
  ext i
  rw [OrthonormalBasis.repr_apply_apply,OrthonormalBasis.repr_apply_apply,
    diag_inner,diag_inner,inv_mul_cancel_left₀ (ha i)]

omit [BorelSpace E] in
theorem observed (hx : MemLp X 2 μ) {G : B → E} (hg : Measurable G)
    (he : ∀ z, X z = G (V z)) : Observable e μ V (coord e hx) := by
  have hh : X = G ∘ V := funext he
  subst X
  exact ⟨G,hg,hx,rfl⟩

theorem Observable.smul {L : A} (h : Observable e μ V L) (r : ℝ) :
    Observable e μ V (r • L) := by
  obtain ⟨G,hm,hg,rfl⟩ := h
  exact ⟨fun z => r • G z,hm.const_smul r,hg.const_smul r,(coord_smul e hg r).symm⟩

variable [FiniteDimensional ℝ E]

theorem Observable.sub {L M : A} (h : Observable e μ V L) (h' : Observable e μ V M) :
    Observable e μ V (L-M) := by
  obtain ⟨G,hm,hg,rfl⟩ := h
  obtain ⟨H,hn,hh,rfl⟩ := h'
  exact ⟨fun z => G z-H z,hm.sub hn,hg.sub hh,(coord_sub e hg hh).symm⟩

theorem correction_visible {U H O N R : Ω → E} (c a : ι → ℝ) (l p q : ℝ)
    (ha : ∀ i, a i ≠ 0) (hu : MemLp U 2 μ) (hh : MemLp H 2 μ)
    (ho : MemLp O 2 μ) (hn : MemLp N 2 μ) (hr : MemLp R 2 μ)
    {B₀ : Type} [MeasurableSpace B₀] {W : Ω → (B₀ × E) × E}
    {G : B₀ → E} (hg : Measurable G) (hH : ∀ z, H z = (W z).1.2)
    (hN : ∀ z, N z = G (W z).1.1)
    (hW : ∀ z, (W z).2 = diag e a (diag e c (U z) + O z + l • R z)) :
    Observable e μ W (linearScore c q p
      (scale c (coord e hu) + coord e ho + l • coord e hr) (coord e hn) (coord e hh)) := by
  let L (w : (B₀ × E) × E) := diag e (fun i => (a i)⁻¹) w.2
  have hm : Measurable L := (diag e _).measurable.comp measurable_snd
  have hi := hu.continuousLinearMap_comp (diag e c)
  have hc := observed e (V := W) ((hi.add ho).add (hr.const_smul l)) hm (by
    intro z
    unfold L
    rw [hW,diag_cancel e a ha]
    rfl)
  rw [coord_add e (hi.add ho) (hr.const_smul l),coord_add e hi ho,
    coord_smul e hr,coord_diag e hu] at hc
  have hc' := observed e (V := W) hn (hg.comp measurable_fst.fst) hN
  have hc'' := observed e (V := W) hh measurable_fst.snd hH
  exact ((hc.sub e hc').diagonal e _).sub e ((hc''.diagonal e _).smul e _)

end Six.OutputError

import Six.OutputErrorSeedHigh
import Six.OutputErrorSeedNoise
import Six.OutputErrorProjectCost
import Six.OutputErrorReceiver

/-! # The law and cost of the observed errors on the message coupling -/

noncomputable section
namespace Six.OutputError.Pilot

open Letters Letters.Channel GaussianInputs MeasureTheory ProbabilityTheory Smoothed Real
  PilotCharge Comparison OutputSecond.Canonical
open scoped ENNReal ProbabilityTheory RealInnerProductSpace

variable {n b : ℕ} (y : Word n) (k : Constants) (G : Design y) (s : Labels y k G)
    {v : Reference} {i j : Row} (h : PilotCharge.Record y k G s v i j)
    (S : Finset (Fin G.dimK)) (R : Space (Fintype.card S) ≃ₗᵢ[ℝ] Space b)

local notation "A" => Space G.dimV
local notation "B" => Space b
local notation "X" => primeValue y G S R
local notation "p" => lifted y k G s h S b
local notation "μ" => extendedLaw y G S b
local notation "ν" => sample y k G s h S b
local notation "I" => letter y G S b
local notation "L" => label y G S b
local notation "Y" => message y G S b
local notation "H" => high y k G S R (d v.g)
local notation "M₀" => tagMean y k G s

theorem label_letter (b : ℕ) :
    MeasurePreserving (fun z => (label y G S b z,letter y G S b z))
      (sample y k G s h S b) (hotJoint y k G s h) := by
  have ht : MeasurePreserving (fun z : State y G S b => z.1.1.1.1.1)
      (sample y k G s h S b) (SyncJoin.source y k G s h) :=
    measurePreserving_fst.comp (measurePreserving_fst.comp (measurePreserving_fst.comp
      (measurePreserving_fst.comp measurePreserving_fst)))
  have hu : MeasurePreserving (fun z : SyncJoin.Source y G => (MeanDegrade.tag y G z,z.2.2))
      (SyncJoin.source y k G s h) (hotJoint y k G s h) :=
    ⟨(MeanDegrade.tag_meas y G).prodMk measurable_snd.snd,MeanDegrade.joint y k G s h⟩
  exact hu.comp ht

theorem sample_letter (b : ℕ) :
    MeasurePreserving (fun z =>
      (label y G S b (lifted y k G s h S b z),letter y G S b (lifted y k G s h S b z)))
      (extendedLaw y G S b) (hotJoint y k G s h) :=
  (label_letter y k G s h S b).comp (lifted_law y k G s h S b)

theorem sample_high (hθ : 0 < k.θ) (hg : 0 < v.g) (l : Fin b) :
    (∫ z, ((H (p z)-X (Y z)) l)^2 ∂μ) ≤ 1+d v.g := by
  let e := EuclideanSpace.basisFun (Fin b) ℝ
  have hd := d_pos hg
  have hh := seed_high y k G s h S R hθ hd.le
  have he := hh.hasLaw.integral_comp (f := fun z => ⟪e l,z⟫^2) (by fun_prop)
  have hc : (∫ z, ⟪e l,z⟫^2 ∂normal b (1+d v.g)) = 1+d v.g := by
    rw [normal,integral_map (by fun_prop) (by fun_prop)]
    simp only [real_inner_smul_right,mul_pow,sq_sqrt (by positivity : 0 ≤ 1+d v.g),
      integral_const_mul,HeatBlocks.noise_second,mul_one]
  rw [hc] at he
  simp only [e,EuclideanSpace.basisFun_inner,Function.comp_apply] at he
  exact he.le

theorem sample_high_lp (hθ : 0 < k.θ) (hg : 0 < v.g) :
    MemLp (H ∘ p) 2 μ := by
  have hh := seed_high y k G s h S R hθ (d_pos hg).le
  have hz : MemLp id 2 (normal b (1+d v.g)) :=
    (memLp_two_iff_integrable_sq_norm measurable_id.aestronglyMeasurable).mpr (normal_energy _ _)
  have hx : MemLp (X ∘ Y) 2 μ :=
    MemLp.of_bound ((measurable_of_finite X).comp (message_meas y G S b)).aestronglyMeasurable
      ‖X‖ (ae_of_all _ fun z => norm_le_pi_norm X (Y z))
  have he : H ∘ p = fun z => (H (p z)-X (Y z)) + X (Y z) := by
    funext z
    exact (sub_add_cancel _ _).symm
  rw [he]
  exact (hz.comp_measurePreserving hh).add hx

variable (ξ : ℝ)
local notation "T" => data y k G s S R (d v.g) ξ
local notation "P" => receiver y k G s h S R ξ

theorem sample_risk :
    (∫ z, ‖M₀ (L (p z)) - P (T (p z))‖^2 ∂μ) = pilotRisk y k G s h S ξ := by
  have hm := (tagMean_meas y k G s h).comp (label_meas y G S b)
  have hh := (receiver_meas y k G s h S R ξ).comp (data_meas y k G s h S R (d v.g) ξ)
  exact ((lifted_law y k G s h S b).hasLaw.integral_comp
    ((hm.sub hh).norm.pow_const 2).aestronglyMeasurable).trans (receiver_risk y k G s h S R ξ)

end Six.OutputError.Pilot

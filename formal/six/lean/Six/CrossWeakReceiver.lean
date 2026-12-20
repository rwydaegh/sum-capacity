import Six.CrossWeakSlack
import Six.DirectSimLaw

/-! # The rescaled high output and its extra noise -/

noncomputable section
namespace Six.CrossWeak

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs FrameLabel DirectSim
  Comparison Frames HeatBlocks FineRotation
open scoped Classical RealInnerProductSpace

variable {n : ℕ} {P Q : Space n →ₗ[ℝ] Space n}
    (d : Planes.Decomposition P Q) (w : ℝ) (j : Bool)
    (k : Constants) (v : Reference) (b : Heats) {δ : ℝ}

local notation "S" => weak d w j
local notation "T" => parts d w (!j)
local notation "m" => Fintype.card T
local notation "l" => Fintype.card (Sᶜ : Finset d.Index)
local notation "e" => FrameLabel.direct d w (!j)
local notation "a" => dA k v b
local notation "c₀" => dE v b
local notation "s₀" => DirectSim.scale d w j a c₀
local notation "G" => highSignal d w j a c₀

def middleHeat (i : Fin m) :=
  WeakNoise.variance k v b - v.s * s ((Fintype.equivFin T).symm i).val.1.val ^ 2

def totalHeat (i : Fin m) :=
  if i ∈ FrameCleanRef.shared d w (!j) then VE v b else VA k v b (middleHeat d w j k v b i)

theorem heat_margin (hv : Valid v δ) (hf : Fits b v.g) (i : Fin m) :
    (s₀ i)^2 * v.g < totalHeat d w j k v b i := by
  unfold DirectSim.scale totalHeat
  split
  · exact VE_increment v b hv hf
  · apply VA_increment k v b hv hf
    apply weak_floor k v b hv
    let r := ((Fintype.equivFin T).symm i).val.1.val
    linarith only [(s_c r).2.2,sq_nonneg (Frames.c r)]

def supplement :=
  gaussian (basis m) (fun i => totalHeat d w j k v b i - (s₀ i)^2 * v.g)

instance supplement_probability : IsProbabilityMeasure (supplement d w j k v b) := by
  unfold supplement
  infer_instance

def extract := project e T ∘ restore e S

theorem extract_meas : Measurable (extract d w j) :=
  (project e T).continuous_of_finiteDimensional.measurable.comp (restore_meas e S)

theorem extract_signal (z : Space n) : extract d w j (project e (Sᶜ) z) = project e T z :=
  restore_project e S e T (fun _ hi _ hr => (e).orthonormal.2 (fun h =>
    Finset.disjoint_left.mp (weak_disjoint d w j) hr (h ▸ hi))) z

theorem extract_normal (g : ℝ) : MeasurePreserving (extract d w j) (normal l g) (normal m g) :=
  from_complement e S g (extract_meas d w j) (extract_signal d w j) (project_normal e T g)

def rescale := diag (basis m) s₀ ∘ extract d w j

theorem rescale_meas : Measurable (rescale d w j k v b) :=
  (diag (basis m) s₀).continuous.measurable.comp (extract_meas d w j)

theorem rescale_signal (z : Space n) :
    rescale d w j k v b (project e (Sᶜ) z) = G z := by
  rw [rescale, Function.comp_apply, extract_signal]
  rfl

theorem rescale_add (z y : Space l) :
    rescale d w j k v b (z+y) = rescale d w j k v b z + rescale d w j k v b y := by
  have he : extract d w j (z+y) = extract d w j z + extract d w j y :=
    congrArg Prod.fst (recover_add e S e T T z y)
  simp only [rescale, Function.comp_apply, he, map_add]

def processHigh (z : Space l × Space m) := rescale d w j k v b z.1 + z.2

theorem processHigh_meas : Measurable (processHigh d w j k v b) :=
  ((rescale_meas d w j k v b).comp measurable_fst).add measurable_snd

private theorem scale_add {u h : ℕ} (a₀ B : Fin h → ℝ) (g : ℝ)
    {F : Space u → Space h} (hF : MeasurePreserving F (normal u g) (normal h g))
    (hg : 0 ≤ g) (ha : ∀ i, 0 ≤ a₀ i) (hB : ∀ i, a₀ i ^ 2 * g ≤ B i) :
    MeasurePreserving (fun z => diag (basis h) a₀ (F z.1) + z.2)
      ((normal u g).prod (gaussian (basis h) (fun i => B i - a₀ i ^ 2 * g)))
      (gaussian (basis h) B) := by
  let R := fun i => a₀ i ^ 2 * g
  have hp := (scale_normal (B := g) _ ha).comp hF
  have he := FineBlock.gaussian_add (basis h) R (fun i => B i - R i)
    (fun _ => mul_nonneg (sq_nonneg _) hg) (fun i => sub_nonneg.mpr (hB i))
  simp only [add_sub_cancel] at he
  exact he.comp (hp.prod (MeasurePreserving.id _))

theorem processHigh_noise (hv : Valid v δ) (hf : Fits b v.g) :
    MeasurePreserving (processHigh d w j k v b)
      ((normal l v.g).prod (supplement d w j k v b))
      (gaussian (basis m) (totalHeat d w j k v b)) := by
  exact scale_add s₀ (totalHeat d w j k v b) v.g (extract_normal d w j v.g) hv.hg.le
    (fun _ => ite_nonneg (dE_pos v b hv).le (dA_pos k v b hv).le)
    (fun i => (heat_margin d w j k v b hv hf i).le)

end Six.CrossWeak

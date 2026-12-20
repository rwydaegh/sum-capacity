import Six.OutputAxesPrime

/-! The shared component in the second disclosure is a measurable
function of the complementary clean observation and the independent
direct signal. The opposite high observation is already disclosed. -/

noncomputable section
namespace Six.OutputSecond

open Letters.Channel FrameLabel Frames Comparison PilotCharge MeasureTheory SyncJoin
open scoped Classical

variable {n : ℕ} (x : Word n) {P Q : Space n →ₗ[ℝ] Space n}
    (d : Planes.Decomposition P Q) (w : ℝ) (j : Bool) (v : Reference)

local notation "r" => Fintype.card (parts d w (!j))
local notation "h" => Fintype.card (parts d w j)
local notation "q" => Fintype.card (AngleTerminal.indices d w)
local notation "m" => dimA x d w (!j) v
local notation "G" => cleanSplit x d w j v
local notation "F" => restSplit d w j
local notation "L" => cleanArrange x d w j v

def sharedDecode : Space h → Space q :=
  Prod.snd ∘ (pack m q).symm ∘ (L).symm

theorem sharedDecode_measurable : Measurable (sharedDecode x d w j v) :=
  measurable_snd.comp ((pack m q).symm.measurable.comp (L).symm.continuous.measurable)

theorem sharedDecode_apply (z : Space r × Space m) :
    sharedDecode x d w j v ((G) z).2 = ((F) z.1).2 := by
  rw [cleanSplit_apply]
  change ((pack m q).symm ((L).symm ((L) ((pack m q) (z.2,((F) z.1).2))))).2 = _
  rw [LinearIsometryEquiv.symm_apply_apply,MeasurableEquiv.symm_apply_apply]

variable {Ξ : Type} [MeasurableSpace Ξ] (V : Ξ → Space (Fintype.card (parts d w (!j)))) (a : ℝ)

private def mixed {p b c u : ℕ} (f : Space p ≃ᵐ Space b × Space c)
    (l : Space u → Space c) (v₀ : Ξ → Space p) (a₀ : ℝ) (z : Space u × Ξ) :=
  (f (v₀ z.2)).2 + a₀ • l z.1

def sharedOutput : Space h × Ξ → Space q :=
  mixed F (sharedDecode x d w j v) V a

private theorem mixed_measurable {p b c u : ℕ} (f : Space p ≃ᵐ Space b × Space c)
    {l : Space u → Space c} {v₀ : Ξ → Space p} (a₀ : ℝ)
    (hl : Measurable l) (hv : Measurable v₀) :
    Measurable (mixed f l v₀ a₀) :=
  (f.measurable.comp (hv.comp measurable_snd)).snd.add
    ((hl.comp measurable_fst).const_smul a₀)

omit [MeasurableSpace Ξ] in
private theorem mixed_read {p b c u t : ℕ} (f : Space p ≃ᵐ Space b × Space c)
    (g : Space p × Space t ≃ᵐ Space b × Space u) (l : Space u → Space c)
    (v₀ : Ξ → Space p) (a₀ : ℝ)
    (ha : ∀ z z', f (z+z') = f z + f z') (hs : ∀ z, f (a₀ • z) = a₀ • f z)
    (hl : ∀ z, l (g z).2 = (f z.1).2) (z : Space p × Space t) (u₀ : Ξ) :
    (f (v₀ u₀ + a₀ • z.1)).2 = mixed f l v₀ a₀ ((g z).2,u₀) := by
  rw [ha,hs,Prod.snd_add,Prod.smul_snd,mixed]
  exact congrArg (fun q' => (f (v₀ u₀)).2 + a₀ • q') (hl z).symm

theorem sharedOutput_measurable (hv : Measurable V) :
    Measurable (sharedOutput x d w j v V a) :=
  mixed_measurable F a (sharedDecode_measurable x d w j v) hv

omit [MeasurableSpace Ξ] in
theorem sharedOutput_apply (z : Space r × Space m) (t : Ξ) :
    ((F) (V t + a • z.1)).2 = sharedOutput x d w j v V a (((G) z).2,t) :=
  mixed_read F G (sharedDecode x d w j v) V a (restSplit_add d w j)
    (restSplit_smul d w j a) (sharedDecode_apply x d w j v) z t

omit [MeasurableSpace Ξ] in
theorem sharedOutput_sub (z : Space r × Space m) (t : Ξ) :
    ((F) (V t - a • z.1)).2 = sharedOutput x d w j v V (-a) (((G) z).2,t) := by
  rw [sub_eq_add_neg,← neg_smul]
  exact sharedOutput_apply x d w j v V (-a) z t

variable (y : Word n)

theorem sharedDecode_frame (z : Space n) :
    let A := TerminalRows.lowSet y d w j v
    let e := terminalAxes y (design d w j y v)
    let o := highChange x y d w j v (project e Aᶜ z)
    sharedDecode x d w j v ((G) o).2 =
      ResidualProject.project d w j ((design d w j y v).part z) := by
  intro A e o
  rw [sharedDecode_apply]
  unfold o A e
  rw [highChange_apply]
  exact restSplit_shared x y d w j v z

section Prime

variable (y₀ : Word n)

local notation "F₀" => cleanSplit x d w j v
local notation "G₀" => primeSplit x y₀ d w j v
local notation "A₀" => TerminalRows.lowSet y₀ d w j v
local notation "e₀" => terminalAxes y₀ (design d w j y₀ v)

theorem sharedDecode_prime (o : Space r × Space m) :
    sharedDecode x d w j v ((F₀) o).2 = ResidualProject.project d w j ((G₀) o).2 := by
  obtain ⟨u,rfl⟩ := (highChange x y₀ d w j v).surjective o
  obtain ⟨z,rfl⟩ := complement_onto e₀ A₀ u
  rw [primeSplit_apply]
  exact sharedDecode_frame x d w j v y₀ z

end Prime

end Six.OutputSecond

import Six.OutputAxesPrime

/-! The projection of active direct noise onto the opposite pilot has
precisely the squared sine weight on each paired plane. -/

noncomputable section
namespace Six.OutputSecond
open Letters.Channel FrameLabel Frames Comparison PilotCharge TerminalRows Finset FineRotation
open scoped Classical RealInnerProductSpace

variable {n : ℕ} (x y : Word n) {P Q : Space n →ₗ[ℝ] Space n}
    (d : Planes.Decomposition P Q) (w : ℝ) (j : Bool) (v : Reference)

local notation "I" => Frames.active d w j
local notation "J" => Frames.active d w (!j)
local notation "r" => Fintype.card (parts d w (!j))
local notation "m" => dimA x d w (!j) v
local notation "b" => MeanDegrade.count d w j
local notation "F" => primeSplit x y d w j v
local notation "G" => highChange x y d w j v
local notation "A" => lowSet y d w j v
local notation "e" => terminalAxes y (design d w j y v)
local notation "L" => activeBasis x d w (!j) v
local notation "s₀" => OutputError.sine d w (!j)

theorem primeSplit_add (o u : Space r × Space m) :
    (F) (o+u) = (F) o + (F) u := by
  obtain ⟨a,rfl⟩ := (G).surjective o
  obtain ⟨z,rfl⟩ := complement_onto e A a
  obtain ⟨a,rfl⟩ := (G).surjective u
  obtain ⟨z',rfl⟩ := complement_onto e A a
  rw [← highChange_add,← map_add,primeSplit_apply,primeSplit_apply,primeSplit_apply,
    map_add,map_add]
  rfl

theorem primeSplit_smul (t : ℝ) (o : Space r × Space m) :
    (F) (t • o) = t • (F) o := by
  obtain ⟨a,rfl⟩ := (G).surjective o
  obtain ⟨z,rfl⟩ := complement_onto e A a
  rw [← highChange_smul,← map_smul,primeSplit_apply,primeSplit_apply,map_smul,map_smul]
  rfl

private theorem weighted_pairs (f : d.blocks → ℝ) :
    (∑ i : I, (Frames.s i.val.val * f i.val)^2) =
      ∑ u : d.blocks, if paired w u.val then (Frames.s u.val * f u)^2 else 0 := by
  rw [sum_pairs d w j]
  symm
  apply sum_subset (subset_univ _)
  intro i _ hi
  have hn : paired w i.val.val ≠ true :=
    fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩)
  have ht := (mem_filter.mp i.property).2
  have hz : Frames.s i.val.val = 0 := by
    generalize i.val.val = t at ht hn ⊢
    cases t with
    | line => rfl
    | plane => simp [lineType,hn] at ht
  rw [hz,zero_mul,zero_pow (by decide : (2:ℕ) ≠ 0)]

private theorem prime_energy (z : Space n) (hz : (design d w (!j) x v).part z = 0) :
    ‖primeSignal y d w j v z‖^2 =
      ∑ i : I, (Frames.s i.val.val * ⟪lo i.val.val j,z⟫)^2 := by
  rw [EuclideanSpace.real_norm_sq_eq,← Equiv.sum_comp (Fintype.equivFin I)
    (fun i => (primeSignal y d w j v z i)^2)]
  apply sum_congr rfl
  intro i _
  have hh : ⟪hi i.val.val j,z⟫ = 0 := by
    have hu := restSplit_left x d w j v z i
    have he := restSplit_smul d w j 0 0
    rw [zero_smul,zero_smul] at he
    erw [hz,he] at hu
    exact hu.symm
  rw [primeSignal_apply,direct_hi,inner_sub_left,real_inner_smul_left,real_inner_smul_left,
    hh,mul_zero,zero_sub,neg_sq]

theorem primeSplit_dual (z : Space m) :
    ‖((F) (0,z)).1‖^2 = ‖diag L s₀ z‖^2 := by
  obtain ⟨u,hu⟩ := (G).surjective (0,z)
  obtain ⟨t,rfl⟩ := complement_onto e A u
  have he := hu
  rw [highChange_apply] at he
  have hz := congrArg Prod.fst he
  have ht := congrArg Prod.snd he
  rw [← hu,primeSplit_apply,prime_energy x y d w j v t hz,weighted_pairs d w j
    (fun i => ⟪lo i.val j,t⟫),← weighted_pairs d w (!j) (fun i => ⟪lo i.val j,t⟫),
    ← (L).sum_sq_inner_right]
  apply sum_congr rfl
  intro i _
  rw [diag_inner]
  have hi := activeBasis_lo x d w (!j) v i t
  rw [Bool.not_not] at hi
  rw [← hi]
  exact congrArg (fun p => (s₀ i * ⟪(L) i,p⟫)^2) ht

end Six.OutputSecond

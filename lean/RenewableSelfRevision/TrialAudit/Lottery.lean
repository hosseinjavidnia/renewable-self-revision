import RenewableSelfRevision.TrialAudit.Full
noncomputable section
namespace RenewableSelfRevision.TrialAudit
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped Classical
open WitnessAudit.Graph
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : Type} [Fintype S] {d : Ω → Net S} {seed : S}
    {s η f p r t h q : ℝ}

structure Bits {ι : Type} (μ : Measure Ω) (E : ι → Set Ω) (p : ℝ) : Prop where
  read : ∀ i, MeasurableSet (E i)
  indep : iIndepSet (fun i => (E i)ᶜ) μ
  marginal : ∀ i, μ.real (E i) = p

theorem Bits.chance {ι : Type} [Fintype ι] {E : ι → Set Ω} (b : Bits μ E p) :
    μ.real {w | ∃ i, w ∈ E i} = offered (Fintype.card ι) p := by
  rw [show {w | ∃ i, w ∈ E i} = ⋃ i, E i by ext; simp]
  exact iid b.read b.indep b.marginal

def pattern (d : Ω → Net S) : Fin 4 → Set Ω :=
  ![{w | (d w).allow false false},{w | (d w).allow true true},
    {w | (d w).allow false true}ᶜ,{w | (d w).allow true false}ᶜ]

def door (d : Ω → Net S) (seed : S) (w : Ω) : Prop :=
  ∃ i : {i : S // i ≠ seed}, (d w).shell i
def qualify (d : Ω → Net S) (seed : S) (A : Set Ω) : Fin 10 → Set Ω :=
  ![A,(bad (fun w => (d w).arcs))ᶜ,{w | (d w).shell seed},{w | door d seed w},
    {w | ∃ i, (d w).mount i false},{w | ∃ i, (d w).mount i true},
    {w | ∃ i, (d w).intake i},{w | ∃ i, (d w).switch i false},
    {w | ∃ i, (d w).switch i true},⋂ i, pattern d i]
variable {A : Set Ω}
omit [MeasurableSpace Ω] in
theorem drawn {w : Ω} (hs : (d w).start = seed)
    (hh : w ∈ A → (d w).enabled) (hd : (d w).shellLoss)
    (hc : 0 < (d w).cost) (he : (d w).cost < (d w).capacity)
    (hw : w ∈ ⋂ i, qualify d seed A i) : (d w).Capable := by
  have ha := Set.mem_iInter.mp hw
  have hu : door d seed w := ha 3
  obtain ⟨i,hi⟩ := hu
  have hp : w ∈ ⋂ k, pattern d k := ha 9
  refine ⟨hh (ha 0),connected (E:=fun w => (d w).arcs) (ha 1),
    by rw [hs]; exact ha 2,⟨i,by rw [hs]; exact i.property,hi⟩,
    ha 6,?_,?_,?_,he,hc,hd⟩
  · intro j;cases j
    · exact ha 4
    exact ha 5
  · intro j;cases j
    · exact ha 7
    exact ha 8
  intro j;cases j
  · exact Set.mem_iInter.mp hp 0
  exact Set.mem_iInter.mp hp 1

structure Law (d : Ω → Net S) (seed : S) (A : Set Ω) (μ : Measure Ω)
    (s η p r t h q f : ℝ) : Prop where
  graph : Edges (fun w => (d w).arcs) μ p
  start : ∀ w, (d w).start = seed
  gate : ∀ w ∈ A, (d w).enabled
  damaged : ∀ w, (d w).shellLoss
  need : ∀ w, 0 < (d w).cost
  fits : ∀ w, (d w).cost < (d w).capacity
  activated : μ.real A = s*η
  shell : μ.real {w | (d w).shell seed} = r
  extra : Bits μ (fun i : {i : S // i ≠ seed} => {w | (d w).shell i}) r
  mount : ∀ z, Bits μ (fun i => {w | (d w).mount i z}) t
  intake : Bits μ (fun i => {w | (d w).intake i}) h
  change : ∀ z, Bits μ (fun i => {w | (d w).switch i z}) q
  mask : iIndepSet (pattern d) μ
  enable : ∀ i j, MeasurableSet {w | (d w).allow i j} ∧ μ.real {w | (d w).allow i j} = f
  independent : iIndepSet (qualify d seed A) μ

end RenewableSelfRevision.TrialAudit

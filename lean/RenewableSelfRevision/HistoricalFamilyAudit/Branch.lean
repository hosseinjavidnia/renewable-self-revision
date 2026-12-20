import RenewableSelfRevision.HistoricalFamilyAudit.Generating

noncomputable section
namespace RenewableSelfRevision.HistoricalFamilyAudit
open ProbabilityTheory MeasureTheory Filter Set Finset Topology
open scoped ENNReal Classical

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {a b s : ℝ} {t : Tape μ a b s}

/-- Index none denotes the parent count event. Other indices refer to
individual qualified children with a common test on their future. -/
def cylinder (t : Tape μ a b s) (d : ℕ → Ω → Ω) (B : Set Ω) (k : ℕ) :
    Option (Fin k) → Set Ω
  | none => {w | t.count true w=k}
  | some i => d i ⁻¹' B

/-- Descendants have fresh independent futures under one fixed sampled law.
Independence is imposed only on the tests of finitely many child copies. -/
structure Branch (t : Tape μ a b s) where
  child : ℕ → Ω → Ω
  copy : ∀ i, MeasurePreserving (child i) μ μ
  free : ∀ B, MeasurableSet B → ∀ k,iIndepSet (cylinder t child B k) μ

namespace Branch
variable (d : Branch t)

def children (w : Ω) : Finset Ω :=
  (range (t.count true w)).image (fun i => d.child i w)

def generation (n : ℕ) := {w | Family.live d.children n w}

theorem recurse (n : ℕ) :
    d.generation (n+1) =
      ⋃ i : ℕ,{w | i < t.count true w} ∩ (d.child i ⁻¹' d.generation n) := by
  ext w
  simp only [generation,mem_setOf_eq,Family.live,children,Finset.mem_image,Finset.mem_range,
    mem_iUnion,Set.mem_inter_iff,Set.mem_preimage]
  exact ⟨fun ⟨_,⟨i,hi,he⟩,h⟩ => ⟨i,hi,he.symm ▸ h⟩,
    fun ⟨i,hi,h⟩ => ⟨_,⟨i,hi,rfl⟩,h⟩⟩

theorem seen (n : ℕ) : MeasurableSet (d.generation n) := by
  induction n with
  | zero => simp [generation,Family.live]
  | succ n ih =>
    rw [d.recurse]
    refine MeasurableSet.iUnion fun i => ?_
    exact (measurableSet_lt measurable_const (t.countable true)).inter ((d.copy i).measurable ih)

theorem identity (n k : ℕ) :
    {w | t.count true w=k} ∩ (d.generation (n+1))ᶜ =
      ⋂ i,cylinder t d.child (d.generation n)ᶜ k i := by
  ext w
  rw [d.recurse]
  simp only [Set.mem_inter_iff,mem_setOf_eq,mem_compl_iff,mem_iUnion,Set.mem_preimage,mem_iInter]
  constructor
  · rintro ⟨he,h⟩ (_|i)
    · exact he
    · exact fun hi => h ⟨i,he.symm ▸ i.isLt,hi⟩
  · intro h
    have he : t.count true w=k := h none
    refine ⟨he,?_⟩
    rintro ⟨i,hi,hc⟩
    exact h (some ⟨i,he ▸ hi⟩) hc

theorem factor (n k : ℕ) :
    μ.real ({w | t.count true w=k} ∩ (d.generation (n+1))ᶜ) =
      μ.real {w | t.count true w=k} * ∏ _i : Fin k,μ.real (d.generation n)ᶜ := by
  have hh := (d.free (d.generation n)ᶜ (d.seen n).compl k).meas_biInter univ
  simp only [Finset.mem_univ,iInter_true,Fintype.prod_option,cylinder] at hh
  have he (i : ℕ) : μ (d.child i ⁻¹' (d.generation n)ᶜ) = μ (d.generation n)ᶜ :=
    (d.copy i).measure_preimage (d.seen n).compl.nullMeasurableSet
  simp_rw [he] at hh
  rw [d.identity,measureReal_def]
  refine (congrArg ENNReal.toReal hh).trans ?_
  rw [ENNReal.toReal_mul,ENNReal.toReal_prod]
  rfl

variable [IsProbabilityMeasure μ]

theorem law : Family.Law μ (t.count true) d.generation where
  obs := t.countable true
  paid := (t.mean true).1
  here := by ext w; simp [generation,Family.live]
  seen := d.seen
  decreasing := antitone_nat_of_succ_le fun n w => Family.shorter _ w n
  split := d.factor

theorem recursion (n : ℕ) :
    μ.real (d.generation (n+1)) =
      1-HistoricalFormation.Family.attempts a b
      (1-s+s*(1-μ.real (d.generation n))) := by
  have hx : 1-μ.real (d.generation n) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr measureReal_le_one,sub_le_self _ measureReal_nonneg⟩
  rw [d.law.successor,Family.next,integral_sub (integrable_const _) (t.scalar true _ hx)]
  simp only [integral_const,measureReal_univ_eq_one,one_smul]
  rw [←Tape.pgf,t.generating true hx]
  simp [select]

end Branch
end RenewableSelfRevision.HistoricalFamilyAudit

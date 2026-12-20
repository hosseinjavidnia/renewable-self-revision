import RenewableSelfRevision.Centered.Symmetry
import RenewableSelfRevision.Joint.Pressure

/-! No optimization over a starting vector in either pure regime. -/
noncomputable section
namespace RenewableSelfRevision.Centered
open Filter Set MeasureTheory Wiener Coefficient LogConcave Service
open scoped NNReal Topology Classical
variable {ι E I F V : Type*} [Fintype I] [Fintype F] [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    (R : I ⊕ F → E →L[ℝ] ℝ) (Z : E →L[ℝ] ℝ) (L : (ι → ℝ) →L[ℝ] E)
    {G : Set (I ⊕ F → ℝ)} {T ε : ℝ} {x y : I → ℝ}

variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (P : E →L[ℝ] V) [DecidableEq I] [DecidableEq F]

theorem lower_sup (hs : driverSplit R L P) (hT : 0 < T) (z : residual R L P) :
    Real.exp (jointRate R L P (box _) * T) ≤
      sectionSup R (priceMap (projectedMark R L P) z) L (box _) T := by
  have hd := box_geometry (κ:=I ⊕ F)
  exact (Real.le_log_iff_exp_le (sectionSup_pos R _ L hd.down hd.nn hd.compact.isClosed
    hd.pos hd.box hT.le)).mp ((le_div_iff₀ hT).mp (joint_le_block R L P hs
    hd.down hd.nn hd.compact hd.pos hd.box hT z))

theorem direct_start (hs : driverSplit R L P) (hem : IsEmpty I ∨ IsEmpty F) (hT : 0 < T) :
    middle I ∈ startDomain (box (I ⊕ F)) ∧ ∀ z : residual R L P,
      Real.exp (jointRate R L P (box _) * T) ≤
        sectionMass R (priceMap (projectedMark R L P) z) L (box _) T (middle I) := by
  constructor
  · constructor <;> intro i <;> cases i <;> norm_num [middle]
  intro z
  rcases hem with hi|hf
  · apply (lower_sup R L P hs hT z).trans
    apply ciSup_le
    exact fun y => le_of_eq (congrArg (sectionMass R _ L _ T) (Subsingleton.elim y _))
  · have hh := lower_sup R L P hs hT 0
    rw [map_zero] at hh
    exact hh.trans (maximal R _ L hT.le)

theorem reindexed {κ κ' : Type*} (e : κ' ≃ κ) : reindex e (box κ) = box κ' := by
  ext x
  constructor
  · intro h
    exact ⟨fun i => by simpa using h.1 (e i),fun i => by simpa using h.2 (e i)⟩
  · intro h
    exact ⟨fun i => h.1 _,fun i => h.2 _⟩

theorem pure {α : Type*} [Subsingleton α] (p : α → Prop) :
    IsEmpty {a // p a} ∨ IsEmpty {a // ¬p a} := by
  by_cases h : ∃ a, p a
  · obtain ⟨a,ha⟩ := h
    exact Or.inr ⟨fun x => x.property ((Subsingleton.elim a x.val) ▸ ha)⟩
  exact Or.inl ⟨fun x => h ⟨x.val,x.property⟩⟩

end RenewableSelfRevision.Centered

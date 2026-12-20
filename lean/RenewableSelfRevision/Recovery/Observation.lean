import RenewableSelfRevision.Recovery.Strobe
noncomputable section
namespace RenewableSelfRevision.Recovery
open Filter Set Topology Real RenewableSelfRevision.Learning RenewableSelfRevision.Formation
open scoped RealInnerProductSpace Classical

variable {i : Plant} {C p ε : ℝ}

open MeasureTheory ProbabilityTheory RenewableSelfRevision.Response RenewableSelfRevision.Response.Assay
variable {Ω : Type*} {m : MeasurableSpace Ω}
    {μ : Measure Ω} {F : Filtration ℕ m}
    {α τ : ℝ} {n : ℕ}

open RenewableSelfRevision.Predictor
namespace Block

structure Channel where
  a : Bool → Option Bool → ℝ
  law : ∀ b, Law (a b)

def correct (T : Channel) (ε : ℝ) :=
  ∀ b, 1-ε ≤ T.a b (some b)
def hold (T : Channel) (y : Bool) :=
  T.a y (some y) + T.a (!y) (some y)
def posterior (T : Channel) (y : Bool) :=
  T.a (!y) (some y) / hold T y

theorem error (T : Channel) (hc : correct T ε) (y : Bool) :
    T.a (!y) (some y) ≤ ε := by
  have hh := (T.law (!y)).sum
  rw [Fintype.sum_option,Fintype.sum_bool] at hh
  have ha := (T.law (!y)).nn none
  specialize hc (!y)
  cases y <;>simp only [Bool.not_true,Bool.not_false] at * <;>linarith

theorem report (T : Channel) (hc : correct T ε) (he : ε ∈ Ioo (0:ℝ) 0.0001)
    (y : Bool) :
    (1-ε)/2 ≤ hold T y/2 ∧ posterior T y ≤ ε/(1-ε) ∧
    posterior T y < 0.001 ∧ 0.999 < T.a y (some y) / hold T y := by
  have hh : 1-ε ≤ hold T y := (hc y).trans
    (le_add_of_nonneg_right ((T.law y.not).nn _))
  have hl : 0 < 1-ε := by linarith [he.2]
  have hp := hl.trans_le hh
  have ha := div_le_div₀ he.1.le (error T hc y) hl hh
  have hb : ε/(1-ε) < 0.001 := (div_lt_iff₀ hl).mpr (by linarith [he.2])
  have ht := ha.trans_lt hb
  refine ⟨by linarith,ha,ht,(lt_div_iff₀ hp).mpr ?_⟩
  have hh' := (div_lt_iff₀ hp).mp ht
  unfold hold at hh' ⊢
  linarith

variable (f : Bool → Ω → Frame n) (ν : Bool → Measure Ω)
def entries (i : Plant) (b : Bool) (y : Option Bool) :=
  (ν b).real {ω | strobe i (f b ω) = y}

theorem correct_live (i : Plant) (b : Bool) [IsProbabilityMeasure (ν b)]
    (h : (ν b).real (missed (f b) i b) ≤ ε) :
    1-ε ≤ entries f ν i b (some b) := by
  let A := {ω | strobe i (f b ω) = some b}
  have hh := measureReal_union_le (μ:=ν b) A Aᶜ
  rw [Set.union_compl_self,measureReal_univ_eq_one] at hh
  change (ν b).real Aᶜ ≤ ε at h
  change 1-ε ≤ (ν b).real A
  linarith

theorem reached (i : Plant) [∀ b, IsProbabilityMeasure (ν b)]
    (hm : ∀ b y, MeasurableSet {ω | strobe i (f b ω) = y})
    (h : ∀ b, (ν b).real (missed (f b) i b) ≤ ε) :
    ∃ T : Channel, T.a = entries f ν i ∧ correct T ε := by
  have hl (b : Bool) : Law (entries f ν i b) := by
    refine ⟨fun _ => measureReal_nonneg,?_⟩
    let A := fun y => {ω | strobe i (f b ω) = y}
    have hd : Pairwise (Function.onFun Disjoint A) := by
      intro y z hy
      exact Set.disjoint_left.mpr fun _ h₁ h₂ =>
        hy (Eq.trans (Eq.symm h₁) h₂)
    have ha : ∀ y, MeasurableSet (A y) := fun y =>
      hm b y
    have he : (⋃ y, A y) = Set.univ := by ext ω;simp [A]
    change (∑ y, (ν b).real (A y)) = 1
    rw [←measureReal_iUnion_fintype hd ha,he,measureReal_univ_eq_one]
  exact ⟨⟨_,hl⟩,rfl,fun b => correct_live f ν i b (h b)⟩

end Block
end RenewableSelfRevision.Recovery

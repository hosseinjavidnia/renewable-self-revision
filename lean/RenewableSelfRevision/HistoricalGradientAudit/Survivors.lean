import RenewableSelfRevision.HistoricalGradientAudit.Conditioning
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

noncomputable section
namespace RenewableSelfRevision.HistoricalGradientAudit
open MeasureTheory ProbabilityTheory Set Real Finset Filter Topology
open scoped ENNReal NNReal
variable {Ω : Type*} {m : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Filtration ℕ m}
    {S : ℕ → Set Ω} {a : ℕ → ℝ} {β : ℝ}

theorem History.capped (h : History F S) {u : ℕ → Ω → ℝ}
    (hu : ∀ i, Integrable (u i) μ)
    (hh : ∀ i, ∀ᵐ ω ∂μ.restrict (S i), hazard μ F S i ω ≤ u i ω)
    (hs : ∀ n, ∀ᵐ ω ∂μ, ∑ i ∈ range n, (S i).indicator (u i) ω ≤ β) :
    max 0 (1-β) ≤ μ.real (⋂ n, S n) := by
  apply h.expected (fun i => (hu i).integrableOn) hh
  intro n
  let v (i : ℕ) := (S i).indicator (u i)
  have hv (i : ℕ) (_ : i ∈ range n) : Integrable (v i) μ :=
    (hu i).indicator (h.observed _)
  have he := integral_mono_ae (integrable_finset_sum (range n) hv)
    (integrable_const β) (hs n)
  rw [integral_finset_sum _ hv,integral_const,measureReal_univ_eq_one,one_smul] at he
  simp_rw [v,integral_indicator (h.observed _)] at he
  exact he

/-- All survivors form one atom. The ambient sigma algebra remains visible after exit. -/
def blind (m : MeasurableSpace Ω) (T : Set Ω) : MeasurableSpace Ω where
  MeasurableSet' A := MeasurableSet[m] A ∧ (T ⊆ A ∨ T ⊆ Aᶜ)
  measurableSet_empty := ⟨MeasurableSet.empty,Or.inr (by simp)⟩
  measurableSet_compl := by
    rintro A ⟨ha,h|h⟩
    · exact ⟨ha.compl,Or.inr (by simpa)⟩
    exact ⟨ha.compl,Or.inl h⟩
  measurableSet_iUnion := by
    intro f h
    refine ⟨MeasurableSet.iUnion (fun i => (h i).1),?_⟩
    by_cases hex : ∃ i, T ⊆ f i
    · obtain ⟨j,hj⟩ := hex
      exact Or.inl (hj.trans (Set.subset_iUnion _ _))
    exact Or.inr fun _ hx hu => by
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hu
      exact ((h i).2.resolve_left (fun hh => hex ⟨i,hh⟩)) hx hi

def blindPast (m : MeasurableSpace Ω) (S : ℕ → Set Ω) (hh : Antitone S) : Filtration ℕ m where
  seq i := blind m (S i)
  mono' := by
    intro i j hij A hA
    exact ⟨hA.1,hA.2.imp (fun h => (hh hij).trans h) (fun h => (hh hij).trans h)⟩
  le' _ _ h := h.1

theorem asHistory (m : MeasurableSpace Ω) (h0 : S 0 = univ)
    (hm : ∀ i, MeasurableSet[m] (S i)) (hh : Antitone S) :
    History (blindPast m S hh) S :=
  ⟨h0,fun i => ⟨hm i,Or.inl (Set.Subset.refl _)⟩,hh⟩

theorem exactHazard (h0 : S 0 = univ) (hm : ∀ i, MeasurableSet (S i))
    (hh : Antitone S) (hp : ∀ i, μ.real (S (i+1)) = μ.real (S i)*(1-β)) (i : ℕ) :
    ∀ᵐ ω ∂μ.restrict (S i), hazard μ (blindPast m S hh) S i ω = β := by
  let F := blindPast m S hh
  have he : History F S := asHistory m h0 hm hh
  have hx := he.exits i
  have hu : (S i).indicator (fun _ => β) =ᵐ[μ] hazard μ F S i := by
    apply ae_eq_condExp_of_forall_setIntegral_eq (F.le i) ((integrable_const _).indicator hx)
      (fun _ _ _ => ((integrable_const _).indicator (hm i)).integrableOn) _
      ((stronglyMeasurable_const.indicator (he.past i)).aestronglyMeasurable)
    intro A hA _
    rw [setIntegral_indicator (hm i),setIntegral_indicator hx,setIntegral_const,setIntegral_const,
      smul_eq_mul,smul_eq_mul,mul_one]
    rcases hA.2 with h|h
    · have hsub : firstExit S i ⊆ A := fun _ h' => h h'.1
      rw [inter_eq_self_of_subset_right h,inter_eq_self_of_subset_right hsub,firstExit,
        measureReal_diff (hh (Nat.le_succ i)) (hm _),hp]
      ring
    have h1 : A ∩ S i = ∅ := by
      ext ω; exact iff_of_false (fun hw => h hw.2 hw.1) (by simp)
    have h2 : A ∩ firstExit S i = ∅ := by
      ext ω; exact iff_of_false (fun hw => h hw.2.1 hw.1) (by simp)
    rw [h1,h2]
    simp
  filter_upwards [ae_restrict_mem (μ:=μ) (hm i),ae_restrict_of_ae hu] with ω hw hω
  exact hω.symm.trans (Set.indicator_of_mem hw _)

def uniformUnit : Measure ℝ := volume.restrict (Set.Icc (0:ℝ) 1)

instance unitMass : IsProbabilityMeasure uniformUnit :=
  ⟨by simp [uniformUnit,volume_Icc]⟩

def strips (r : ℝ) : ℕ → Set ℝ
  | 0 => univ
  | n+1 => Set.Icc 0 (r^(n+1))

theorem stripsLaw {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :
    uniformUnit.real (strips r n) = r^n := by
  cases n with
  | zero => simp [strips]
  | succ n =>
    have hsub : Set.Icc 0 (r^(n+1)) ⊆ Set.Icc (0:ℝ) 1 :=
      Icc_subset_Icc le_rfl (pow_le_one₀ hr.1 hr.2)
    rw [strips,uniformUnit,Measure.real,Measure.restrict_apply' measurableSet_Icc,
      inter_eq_self_of_subset_left hsub,volume_Icc,sub_zero,ENNReal.toReal_ofReal (pow_nonneg hr.1 _)]

theorem positiveAllowance {r : ℝ} (hr : r ∈ Set.Ico (0:ℝ) 1) :
    ∃ (F : Filtration ℕ (inferInstance : MeasurableSpace ℝ)) (S : ℕ → Set ℝ),
      History F S ∧ (∀ i, ∀ᵐ ω ∂uniformUnit.restrict (S i), hazard uniformUnit F S i ω = 1-r) ∧
      (∀ i, uniformUnit.real (S i) = r^i) ∧ uniformUnit.real (⋂ n, S n) = 0 := by
  have hm (i : ℕ) : MeasurableSet (strips r i) := by
    cases i; exact MeasurableSet.univ; exact measurableSet_Icc
  have hd : Antitone (strips r) := by
    apply antitone_nat_of_succ_le
    intro i
    cases i
    · exact Set.subset_univ _
    exact Icc_subset_Icc le_rfl (pow_le_pow_of_le_one hr.1 hr.2.le (Nat.le_succ _))
  have hl := stripsLaw ⟨hr.1,hr.2.le⟩
  have hh := asHistory (S:=strips r) inferInstance rfl hm hd
  refine ⟨_,_,hh,exactHazard rfl hm hd ?_,hl,?_⟩
  · intro i
    rw [hl,hl,pow_succ]
    ring
  have hlim := hh.limit uniformUnit
  simp_rw [hl] at hlim
  exact tendsto_nhds_unique hlim (tendsto_pow_atTop_nhds_zero_of_lt_one hr.1 hr.2)

end RenewableSelfRevision.HistoricalGradientAudit

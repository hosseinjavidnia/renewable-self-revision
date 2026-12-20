import RenewableSelfRevision.HistoricalGradientAudit.Survivors
import Mathlib.MeasureTheory.Measure.Support

noncomputable section
namespace RenewableSelfRevision.HistoricalGradientAudit
open MeasureTheory ProbabilityTheory Set Real Finset Filter Topology
open scoped ENNReal NNReal
variable {Ω : Type*} {m : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Filtration ℕ m}
    {S : ℕ → Set Ω} {a : ℕ → ℝ} {β : ℝ}

theorem History.support {X : Type*} (h : History F S)
    (hh : Bounded μ F S (fun _ => 0)) {state : ℕ → Ω → X} {K : ℕ → Set X}
    (hk : ∀ i, ∀ ω ∈ S i, state i ω ∈ K i)
    (i : ℕ) (x : X) (hp : 0 < μ.real {ω | state i ω = x}) :
    x ∈ K i := by
  by_contra hb
  have he : {ω | state i ω = x} ⊆ (⋂ n, S n)ᶜ := by
    intro ω hw hω
    exact hb ((show state i ω = x from hw) ▸ hk i ω (Set.mem_iInter.mp hω i))
  have hu := measureReal_mono (μ:=μ) he
  rw [measureReal_compl (MeasurableSet.iInter h.observed),measureReal_univ_eq_one,h.zero hh,
      sub_self] at hu
  exact hp.not_ge hu

theorem History.next {X : Type*} (h : History F S)
    (hh : Bounded μ F S (fun _ => 0)) {state : ℕ → Ω → X} {K : ℕ → Set X}
    (hk : ∀ i, ∀ ω ∈ S i, state i ω ∈ K i)
    (i : ℕ) (x y : X) (hp : 0 < μ.real {ω | state i ω = x})
    (ht : 0 < μ.real ({ω | state i ω = x} ∩ {ω | state (i+1) ω = y}) /
        μ.real {ω | state i ω = x}) :
    0 < μ.real {ω | state (i+1) ω = y} ∧ y ∈ K (i+1) := by
  have he := (lt_div_iff₀ hp).mp ht
  rw [zero_mul] at he
  have hp' := he.trans_le (measureReal_mono Set.inter_subset_right)
  exact ⟨hp',h.support hh hk _ _ hp'⟩

theorem populationSupport [TopologicalSpace Ω] {K : Set Ω} (hK : IsClosed K)
    {ν : Ω → Measure Ω} (h : ∀ x ∈ K, ν x Kᶜ = 0) : ∀ x ∈ K, (ν x).support ⊆ K :=
  fun x hx => Measure.support_subset_of_isClosed hK (mem_ae_iff.mpr (h x hx))

theorem openGap :
    let K := Set.Ioo (0:ℝ) 1
    let ν := (volume : Measure ℝ).restrict K
    IsProbabilityMeasure ν ∧ ν Kᶜ = 0 ∧ ν.support = Set.Icc (0:ℝ) 1 ∧ ¬ν.support ⊆ K := by
  intro K ν
  have hm : IsProbabilityMeasure ν := ⟨by simp [ν,K,volume_Ioo]⟩
  have hc : closure K = Set.Icc (0:ℝ) 1 := closure_Ioo zero_ne_one
  have hu : ν.support ⊆ closure K :=
    (Measure.support_restrict_subset (μ:=volume) (s:=K)).trans Set.inter_subset_left
  have hl : K ⊆ ν.support := by
    have hh := Measure.interior_inter_support (μ:=(volume:Measure ℝ)) (s:=K)
    have ho : IsOpen K := isOpen_Ioo
    rw [ho.interior_eq,Measure.support_eq_univ,Set.inter_univ] at hh
    exact hh
  have he := (Set.Subset.antisymm hu (closure_minimal hl Measure.isClosed_support)).trans hc
  refine ⟨hm,?_,he,?_⟩
  · rw [show ν = volume.restrict K from rfl,Measure.restrict_apply' measurableSet_Ioo]
    simp [K]
  rw [he]
  intro hs
  exact (lt_irrefl (0:ℝ)) (hs (Set.left_mem_Icc.mpr zero_le_one)).1

theorem partialClosure :
    ∃ (T : Fin 3 → Fin 3) (K : Set (Fin 3)), 0 ∈ K ∧
      (∀ n, T^[n] 0 ∈ K) ∧ ¬Set.MapsTo T K K := by
  let T (x : Fin 3) : Fin 3 := if x=0 then 0 else 2
  refine ⟨T,{0,1},by simp,fun n => ?_,?_⟩
  · have hh : T^[n] 0 = 0 := Function.iterate_fixed (show T 0=0 by rfl) n
    simp [hh]
  intro h
  have : T 1 ∈ ({0,1} : Set (Fin 3)) := h (by simp)
  exact (by decide : (2 : Fin 3) ∉ ({0,1} : Set (Fin 3))) this

theorem looseCertificate :
    ∃ (T : Unit → Unit) (p e : ℝ), Set.MapsTo T Set.univ Set.univ ∧
      p = 0 ∧ |p-0| ≤ e ∧ ¬p+e ≤ 0 :=
  ⟨id,0,1,fun _ _ => trivial,by norm_num⟩

end RenewableSelfRevision.HistoricalGradientAudit

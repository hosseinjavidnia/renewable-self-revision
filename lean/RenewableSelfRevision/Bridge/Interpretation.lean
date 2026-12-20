import RenewableSelfRevision.Bridge.Gate
noncomputable section
namespace RenewableSelfRevision.Bridge
open Set Filter Topology MeasureTheory
open scoped ENNReal Classical
variable {X M : Type*} [MeasurableSpace X] {ε : ℝ}

def occurrence (a : ℝ) : ℝ := if 0 < a then 1 else 0
theorem vanishing {g : ℝ} (hg : 0 < g) :
    Continuous (fun t : ℝ => t*g) ∧ Tendsto (fun t : ℝ => t*g) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun t : ℝ => occurrence (t*g)) (𝓝[>] 0) (𝓝 1) ∧
    ¬ContinuousWithinAt (fun t : ℝ => occurrence (t*g)) (Icc 0 1) 0 := by
  have hc : Continuous (fun t : ℝ => t*g) := by fun_prop
  have ht : Tendsto (fun t : ℝ => occurrence (t*g)) (𝓝[>] 0) (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t h
    exact (if_pos (mul_pos h hg)).symm
  refine ⟨hc,by simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi 0)),ht,?_⟩
  intro hn
  have hf : 𝓝[>] (0:ℝ) ≤ 𝓝[Icc 0 1] 0 := by
    apply le_inf nhdsWithin_le_nhds
    rw [le_principal_iff]
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)] with t h h'
    exact ⟨le_of_lt h,le_of_lt h'⟩
  have hx := tendsto_nhds_unique ht (hn.mono_left hf)
  norm_num [occurrence] at hx

/-- An observation experiment includes all permitted interventions.
An extra interpretation gives an assignment for each subject. -/
structure Physical (S D : Type*) where
  data : D
  prospective : S → Prop
  coupling : S → Option ℝ

structure Extended (S D : Type*) where
  world : Physical S D
  grade : S → ℝ

variable {S D : Type*}
def necessary (x : Extended S D) := ∀ i, 0 < x.grade i → x.world.prospective i
def sufficient (x : Extended S D) := ∀ i, x.world.prospective i → 0 < x.grade i

theorem independent (w : Physical S D) (A : Physical S D → Prop)
    (ha : A w) (i j : S) (hi : w.prospective i) (hj : ¬w.prospective j)
    (g : S → ℝ) (hg : ∀ i r, w.coupling i = some r → g i = r) :
    ∃ a b c : Extended S D, a.world = w ∧ b.world = w ∧ c.world = w ∧
      A a.world ∧ A b.world ∧ A c.world ∧ (∀ t, a.grade t = 0) ∧
      (∀ t r, w.coupling t = some r → b.grade t = r) ∧ (∀ t, c.grade t = 1) ∧
      ¬sufficient a ∧ ¬necessary c := by
  refine ⟨⟨w,fun _ => 0⟩,⟨w,g⟩,⟨w,fun _ => 1⟩,rfl,rfl,rfl,ha,ha,ha,fun _ => rfl,hg,
    fun _ => rfl,fun h => ?_,fun h => hj (h j zero_lt_one)⟩
  exact lt_irrefl (0:ℝ) (h i hi)

open Matched.Press
/-- The direct process contains no prospective bit. The stored-bit
intervention is available only in the first process. -/
def system (x : Chamber) (cue target : Bool) (h : ε ∈ Icc (0:ℝ) 1) :
    Physical Bool ((Bool → Prob Record) × Prob Record) where
  data := (experiment x target cue h,sure (trace x target cue false false))
  prospective t := t = true ∧ 0 < ε
  coupling t := if t then strength visits (experiment x target cue h) else none

theorem interpretation (x : Chamber) (cue target : Bool) (h : ε ∈ Ioc (0:ℝ) 1)
    (A : Physical Bool ((Bool → Prob Record) × Prob Record) → Prop)
    (ha : A (system x cue target (Ioc_subset_Icc_self h))) :
    let w := system x cue target (Ioc_subset_Icc_self h)
    w.coupling true = some ε ∧ w.coupling false = none ∧
    ∃ a b c : Extended Bool ((Bool → Prob Record) × Prob Record),
      a.world = w ∧ b.world = w ∧ c.world = w ∧
      A a.world ∧ A b.world ∧ A c.world ∧ (∀ t, a.grade t = 0) ∧
      (∀ t r, w.coupling t = some r → b.grade t = r) ∧ (∀ t, c.grade t = 1) ∧
      ¬sufficient a ∧ ¬necessary c := by
  intro w
  have he : w.coupling true = some ε := reflected _ _ _ _
  have hn : w.coupling false = none := rfl
  refine ⟨he,hn,independent w A ha true false ⟨rfl,h.1⟩ (fun h => Bool.false_ne_true h.1)
    (fun t => if t then ε else 0) ?_⟩
  intro t r hr
  cases t <;>simp [he,hn] at hr ⊢
  exact hr

end RenewableSelfRevision.Bridge

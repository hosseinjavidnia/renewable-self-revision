import RenewableSelfRevision.Learning.Attainment

noncomputable section
namespace RenewableSelfRevision.JointLearning
open Filter Topology Set Real Finset
open scoped Classical
open RenewableSelfRevision.Learning MeasureTheory ProbabilityTheory

variable {Ω : Type*}

structure Protocol (Ω : Type*) where
  cycle : ℕ → Set Ω
  starts : ℕ → Set Ω
  null : ℕ → Set Ω
  releases : ℕ → Set Ω
  fits : ℕ → Set Ω
  fitNull : ℕ → Set Ω
  admits : ℕ → Set Ω
  later : Antitone cycle
  trigger : ∀ i, starts i ⊆ cycle i
  tested : ∀ i, releases i ⊆ starts i
  after : ∀ i, fits i ⊆ releases i
  guarded : ∀ i, admits i ⊆ fits i

namespace Protocol
variable (X : Protocol Ω)

def allNull := {ω | ∀ i,
  (ω ∈ X.starts i → ω ∈ X.null i) ∧ (ω ∈ X.fits i → ω ∈ X.fitNull i)}

def failure := {ω | ∃ i,
  ω ∈ X.releases i ∩ X.null i ∨ ω ∈ X.admits i ∩ X.fitNull i}

def live (i : ℕ) := {ω | ω ∈ X.cycle i ∧ ω ∈ X.null i ∧
  ∀ j < i, (ω ∈ X.starts j → ω ∈ X.null j) ∧ ω ∉ X.releases j}

def stop (i : ℕ) := X.live i \ (X.releases i ∪ X.cycle (i+1))

theorem first_error :
    X.allNull ∩ X.failure ⊆ ⋃ i, X.live i ∩ X.releases i := by
  rintro ω ⟨hg,i,hi⟩
  have he : ∃ n, ω ∈ X.releases n := by
    refine ⟨i,?_⟩
    exact hi.elim (fun h => h.1) (fun h => X.after i (X.guarded i h.1))
  have hr := Nat.find_spec he
  have hh := X.tested _ hr
  exact mem_iUnion.mpr ⟨Nat.find he,⟨X.trigger _ hh,(hg _).1 hh,
    fun j hj => ⟨(hg j).1,Nat.find_min he hj⟩⟩,hr⟩

theorem no_later {i j : ℕ} (h : i < j) {ω : Ω} (hs : ω ∈ X.stop i) :
    ω ∉ X.cycle j := fun hj => hs.2 (Or.inr (X.later h hj))

theorem terminal {i : ℕ} : X.stop i ⊆ X.allNull \ X.failure := by
  intro ω h
  have hn (j : ℕ) : (ω ∈ X.starts j → ω ∈ X.null j) ∧ ω ∉ X.releases j := by
    rcases lt_trichotomy j i with hj | rfl | hj
    · exact h.1.2.2 _ hj
    · exact ⟨fun _ => h.1.2.1,fun hr => h.2 (Or.inl hr)⟩
    have he := X.no_later hj h
    exact ⟨fun hs => (he (X.trigger j hs)).elim,
      fun hr => he (X.trigger j (X.tested j hr))⟩
  refine ⟨fun j => ⟨(hn j).1,fun hf => ((hn j).2 (X.after j hf)).elim⟩,?_⟩
  rintro ⟨j,hj⟩
  exact (hn j).2 (hj.elim (fun hr => hr.1) (fun ha => X.after j (X.guarded j ha.1)))

theorem disjoint {i j : ℕ} (h : i ≠ j) : Disjoint (X.stop i) (X.stop j) := by
  rw [Set.disjoint_left]
  intro ω hi hj
  rcases h.lt_or_gt with he|he
  · exact X.no_later he hi hj.1.1
  exact X.no_later he hj hi.1.1

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {a s : ℝ}

theorem conditional_lifetime (ha : 0 ≤ a) (hs : s < 1)
    (hstart : ∀ i, μ.real (X.live i ∩ X.cycle (i+1)) ≤ s * μ.real (X.live i))
    (hlevel : ∀ i, μ.real (X.live i ∩ X.releases i) ≤ a * μ.real (X.live i))
    (hm : ∀ i, MeasurableSet (X.stop i)) (hf : MeasurableSet X.failure)
    (hg' : MeasurableSet X.allNull) (hg : 0 < μ.real X.allNull) :
    μ.real (X.allNull ∩ X.failure) / μ.real X.allNull ≤ a / (1-s) := by
  have hs' := sub_pos.mpr hs
  by_cases h : 1-s ≤ a
  · exact ((div_le_one hg).mpr (measureReal_mono Set.inter_subset_left)).trans
      ((one_le_div hs').mpr h)
  let c := 1-s-a
  have hc : 0 < c := sub_pos.mpr (not_le.mp h)
  have he (i : ℕ) : μ.real (X.live i ∩ X.releases i) ≤ a * μ.real (X.stop i) / c := by
    have hi : X.live i ⊆ (X.live i ∩ X.releases i) ∪
        (X.live i ∩ X.cycle (i+1)) ∪ X.stop i := by
      intro ω hw
      by_cases hr : ω ∈ X.releases i
      · exact Or.inl (Or.inl ⟨hw,hr⟩)
      by_cases hl : ω ∈ X.cycle (i+1)
      · exact Or.inl (Or.inr ⟨hw,hl⟩)
      exact Or.inr ⟨hw,not_or.mpr ⟨hr,hl⟩⟩
    have hh := (measureReal_mono (μ:=μ) hi).trans ((measureReal_union_le ..).trans
      (add_le_add_right ((measureReal_union_le ..).trans (add_le_add (hlevel i) (hstart i))) _))
    have ht : c * μ.real (X.live i) ≤ μ.real (X.stop i) := by unfold c;linarith
    rw [le_div_iff₀ hc]
    exact (mul_le_mul_of_nonneg_right (hlevel i) hc.le).trans
      ((by ring : a*μ.real (X.live i)*c = a*(c*μ.real (X.live i))).trans_le
        (mul_le_mul_of_nonneg_left ht ha))
  have sum (n : ℕ) :
      ∑ i ∈ range n, a * μ.real (X.stop i)/c ≤ a * μ.real (X.allNull \ X.failure)/c := by
    rw [←sum_div,←mul_sum,←measureReal_biUnion_finset
      (fun i _ j _ hij => X.disjoint hij) (fun i _ => hm i)]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (measureReal_mono (Set.iUnion₂_subset fun _ _ => X.terminal)) ha) hc.le
  have he' := (measureReal_mono X.first_error).trans (spending _ _ he sum)
  rw [le_div_iff₀ hc,←Set.diff_inter_self_eq_diff,Set.inter_comm X.failure,
    measureReal_diff Set.inter_subset_left (hg'.inter hf)] at he'
  rw [div_le_div_iff₀ hg hs']
  unfold c at he'
  linarith

end Protocol
open Protocol

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {a b s p : ℝ}

theorem coverage {E R : ℕ → Set Ω} (ha : 0 ≤ a) (hs : s ∈ Set.Ico 0 1)
    (hr : ∀ i, μ.real (R (i+1)) ≤ s * μ.real (R i))
    (he : ∀ i, μ.real (E i) ≤ a * μ.real (R i)) :
    μ.real (⋃ i, E i) ≤ a/(1-s) := by
  have hh (n : ℕ) : μ.real (R n) ≤ s^n := by
    induction n with
    | zero => rw [pow_zero];exact measureReal_le_one
    | succ n ih =>
      rw [pow_succ']
      exact (hr n).trans (mul_le_mul_of_nonneg_left ih hs.1)
  apply spending E (fun i => a*s^i)
    (fun i => (he i).trans (mul_le_mul_of_nonneg_left (hh i) ha))
  intro n
  rw [←mul_sum,le_div_iff₀ (sub_pos.mpr hs.2),mul_assoc,geom_sum_mul_neg]
  exact mul_le_of_le_one_right ha (sub_le_self _ (pow_nonneg hs.1 n))

theorem lifetime (X : Protocol Ω) (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : s ∈ Set.Ico 0 1)
    (hr : ∀ i, μ.real (X.cycle (i+1)) ≤ s * μ.real (X.cycle i))
    (hl : ∀ i, μ.real (X.releases i ∩ X.null i) ≤ a * μ.real (X.cycle i))
    (he : ∀ i, μ.real (X.admits i ∩ X.fitNull i) ≤ b * μ.real (X.cycle i)) :
    μ.real X.failure ≤ (a+b)/(1-s) := by
  let W := fun i => (X.releases i ∩ X.null i) ∪ (X.admits i ∩ X.fitNull i)
  have he' : X.failure = ⋃ i, W i := by ext; simp [Protocol.failure,W]
  rw [he']
  exact coverage (add_nonneg ha hb) hs hr (fun i => by
    rw [add_mul]; exact (measureReal_union_le ..).trans (add_le_add (hl i) (he i)))

theorem switching_lifetime (X : Protocol Ω) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : 0 ≤ p) (hs : s ∈ Set.Ico 0 1)
    (hr : ∀ i, μ.real (X.cycle (i+1)) ≤ s * μ.real (X.cycle i))
    (J : ℕ → Set Ω) (hj : ∀ i, μ.real (J i) ≤ p * μ.real (X.cycle i))
    (hl : ∀ i, μ.real ((X.releases i ∩ X.null i) \ J i) ≤ a * μ.real (X.cycle i))
    (he : ∀ i, μ.real ((X.admits i ∩ X.fitNull i) \ J i) ≤ b * μ.real (X.cycle i)) :
    μ.real X.failure ≤ (a+b+p)/(1-s) := by
  let W := fun i => ((X.releases i ∩ X.null i) \ J i) ∪
    ((X.admits i ∩ X.fitNull i) \ J i) ∪ J i
  have he' : X.failure ⊆ ⋃ i, W i := by
    rintro ω ⟨i,hi⟩
    refine mem_iUnion.mpr ⟨i,?_⟩
    by_cases hz : ω ∈ J i
    · exact Or.inr hz
    exact Or.inl (hi.imp (fun h => ⟨h,hz⟩) (fun h => ⟨h,hz⟩))
  apply (measureReal_mono he').trans
  exact coverage (add_nonneg (add_nonneg ha hb) hp) hs hr (fun i => by
    rw [add_mul,add_mul]
    exact (measureReal_union_le ..).trans (add_le_add
      ((measureReal_union_le ..).trans (add_le_add (hl i) (he i))) (hj i)))

end RenewableSelfRevision.JointLearning




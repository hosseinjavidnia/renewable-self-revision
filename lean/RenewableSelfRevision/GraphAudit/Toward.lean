import RenewableSelfRevision.GraphAudit.Full
noncomputable section
namespace RenewableSelfRevision.GraphAudit
open Finset HistoricalFormation
open scoped Classical
variable {S : Type} [Fintype S] {R : S → S → Prop} {s r : S} {k : Rates} {E : ℕ}

def left (E : ℕ) (a : State S) :=
  Fintype.card S - a.active.card + (1-a.installed.toNat) + (E-a.stock)

def Good (E : ℕ) (a : State S) := a.stock ≤ E
def floor (k : Rates) := min k.start (min k.gain (min k.install k.credit))
theorem floor_positive (hs : 0 < k.start) : 0 < floor k :=
  lt_min hs (lt_min k.hg (lt_min k.hi k.hc))

theorem safe {a : State S} {j : Tag S} (ha : Good E a) (hj : j ∈ enabled R s r E a) :
    Good E (move s a j) := by
  rw [mem] at hj
  cases j with
  | credit => exact hj.2.2
  | _ => exact ha

theorem toward (k : Rates) (h : ∀ i, Relation.ReflTransGen R s i) (r : S)
    {a : State S} (ha : Good E a) (hn : ¬ready E a) :
    ∃ j ∈ enabled R s r E a, floor k ≤ weight k j ∧ left E (move s a j) < left E a := by
  by_cases hs : s ∈ a.active
  · by_cases hf : a.active = univ
    · cases hi : a.installed with
      | false =>
        refine ⟨.install, ?_, ?_, ?_⟩
        · rw [mem]; exact ⟨by simp [hf],hi⟩
        · exact le_trans (min_le_right _ _) ((min_le_right _ _).trans (min_le_left _ _))
        · simp [left,move,hi]
      | true =>
        have hx := lt_of_le_of_ne ha (fun e => hn ⟨hf,hi,e⟩)
        refine ⟨.credit,?_,?_,?_⟩
        · rw [mem]; exact ⟨hs,hi,hx⟩
        · exact le_trans (min_le_right _ _) ((min_le_right _ _).trans (min_le_right _ _))
        · simp [left,move]; omega
    obtain ⟨i,hi⟩ := not_forall.mp (mt eq_univ_iff_forall.mpr hf)
    obtain ⟨u,hu,v,hv,he⟩ := outgoing R s hs hi (h i)
    refine ⟨.gain u v,?_,?_,?_⟩
    · rw [mem]; exact ⟨hu,hv,he⟩
    · exact le_trans (min_le_right _ _) (min_le_left _ _)
    · have h' := card_le_univ (insert v a.active)
      rw [card_insert_of_notMem hv] at h'
      simp only [left,move,card_insert_of_notMem hv]
      omega
  refine ⟨.activate,?_,min_le_left _ _,?_⟩
  · rw [mem]; exact hs
  · have h' := card_le_univ (insert s a.active)
    rw [card_insert_of_notMem hs] at h'
    simp only [left,move,card_insert_of_notMem hs]
    omega

open Filter Topology
theorem harmonic {a : State S} (hn : ¬ready E a) (R : S → S → Prop) (s r : S) (k : Rates) :
    mass R s r k E a * total R s r k E a =
      ∑ j ∈ enabled R s r E a, weight k j * mass R s r k E (move s a j) := by
  have ht := ((limit R s r k E a).comp (tendsto_add_atTop_nat 1)).mul_const (total R s r k E a)
  have he (n : ℕ) :
      curve R s r k E (n+1) a * total R s r k E a =
        ∑ j ∈ enabled R s r E a, weight k j * curve R s r k E n (move s a j) := by
    conv_lhs => rw [curve,if_neg hn,div_mul_cancel₀ _ (positive _ _ _ _ _ _).ne']
  refine tendsto_nhds_unique ht ?_
  simp only [Function.comp_def,he]
  exact tendsto_finset_sum _ (fun j _ => (limit R s r k E _).const_mul _)

end RenewableSelfRevision.GraphAudit

import RenewableSelfRevision.HistoricalCore.S012_007_010
import RenewableSelfRevision.HistoricalCore.S012_012_014
import RenewableSelfRevision.HistoricalCore.S012_009
import RenewableSelfRevision.HistoricalInformation.Transport

noncomputable section
namespace RenewableSelfRevision.HistoricalBasal
open Set HistoricalCore
open scoped Classical

variable {S : Type*} (A M : Set S) (E : S → S → Prop)

inductive RootPath : S → ℕ → Prop where
  | here (x) (ha : x ∈ A) : RootPath x 0
  | step (x y n) (hm : x ∈ M) (h : E x y) (hy : RootPath y n) : RootPath x (n+1)

def layer : ℕ → Set S
  | 0 => A
  | n+1 => layer n ∪ {x | x ∈ M ∧ ∃ y ∈ layer n,E x y}

theorem layer_mono : Monotone (layer A M E) := monotone_nat_of_le_succ fun _ => subset_union_left

theorem bounded_path {x : S} {k : ℕ} (h : RootPath A M E x k) : x ∈ layer A M E k := by
  induction h with
  | here _ ha => exact ha
  | step _ y _ hm he _ ih => exact Or.inr ⟨hm,y,ih,he⟩

theorem recovered (x : S) (n : ℕ) :
    x ∈ layer A M E n ↔ ∃ k ≤ n,RootPath A M E x k := by
  constructor
  · intro h
    induction n generalizing x with
    | zero => exact ⟨0,le_rfl,.here _ h⟩
    | succ n ih =>
      rcases h with hx|⟨hm,y,hy,he⟩
      · obtain ⟨k,hk,h⟩ := ih _ hx
        exact ⟨k,by omega,h⟩
      · obtain ⟨k,hk,h⟩ := ih _ hy
        exact ⟨k+1,by omega,.step _ _ _ hm he h⟩
  · rintro ⟨k,hk,h⟩
    exact layer_mono A M E hk (bounded_path A M E h)

theorem lock (n : ℕ) : layer A M E n = A ∪ (M \ (M \ layer A M E n)) := by
  ext x
  constructor
  · intro h
    have hu : x ∈ A ∨ x ∈ M := by
      obtain ⟨k,_,hh⟩ := (recovered A M E x n).mp h
      cases hh with
      | here _ ha => exact Or.inl ha
      | step _ _ _ hm => exact Or.inr hm
    exact hu.imp_right fun hm => ⟨hm,fun he => he.2 h⟩
  · rintro (ha|⟨hm,h⟩)
    · exact layer_mono A M E (Nat.zero_le n) ha
    exact by_contradiction fun hn => h ⟨hm,hn⟩

variable [Fintype S]
theorem stable (h : Disjoint M A) :
    layer A M E (M.toFinset.card+1) = layer A M E M.toFinset.card := by
  let d := fun n => M \ layer A M E n
  let F := fun X : Set S =>
    M \ ((A ∪ (M \ X)) ∪ {x | x ∈ M ∧ ∃ y ∈ A ∪ (M \ X),E x y})
  have hs (i : ℕ) : d (i+1) = F (d i) := by
    change M \ (layer A M E i ∪ {x | x ∈ M ∧ ∃ y ∈ layer A M E i,E x y}) = _
    rw [lock A M E i]
  have ha : Antitone d := fun _ _ he _ hx =>
    ⟨hx.1,fun hy => hx.2 (layer_mono A M E he hy)⟩
  have he := Test.stable hs ha
  have hz : d 0=M := Set.Subset.antisymm diff_subset (fun x hx => ⟨hx,Set.disjoint_left.mp h hx⟩)
  rw [hz,←hs] at he
  rw [lock A M E (M.toFinset.card+1),lock A M E M.toFinset.card]
  exact congrArg (fun X => A ∪ (M \ X)) he

def returns := layer A M E M.toFinset.card

theorem no_return (h : Disjoint M A) {x y : S} (hx : x ∈ M) (hn : x ∉ returns A M E)
    (he : E x y) : y ∉ returns A M E := by
  intro hy
  apply hn
  unfold returns
  rw [←stable A M E h]
  exact Or.inr ⟨hx,y,hy,he⟩

theorem path_iff (h : Disjoint M A) (x : S) :
    x ∈ returns A M E ↔ ∃ k,RootPath A M E x k := by
  constructor
  · intro hx
    obtain ⟨k,_,hk⟩ := (recovered A M E x _).mp hx
    exact ⟨k,hk⟩
  · rintro ⟨k,hk⟩
    induction hk with
    | here _ ha => exact layer_mono A M E (Nat.zero_le _) ha
    | step _ _ _ hm he _ ih => exact by_contradiction fun hn => no_return A M E h hm hn he ih

theorem common_detection [Nonempty S] (p : S → ℝ → ℝ)
    (h : ∀ i, ∃ t,0 < p i t) (hm : ∀ i,Monotone (p i)) :
    ∃ t ε : ℝ,0 < ε ∧ ∀ i,ε < p i t := by
  choose t ht using h
  obtain ⟨a,_,ha⟩ := Finset.univ.exists_max_image t Finset.univ_nonempty
  obtain ⟨b,_,hb⟩ := Finset.univ.exists_min_image (fun x => p x (t x)) Finset.univ_nonempty
  refine ⟨t a,p b (t b)/2,half_pos (ht _),fun i => ?_⟩
  exact (half_lt_self (ht _)).trans_le
    ((hb i (Finset.mem_univ _)).trans (hm i (ha i (Finset.mem_univ _))))

theorem frontier {P : Type*} [PartialOrder P] [Finite P] (pass : P → Prop)
    (hp : ∀ a b,a ≤ b → pass b → pass a) (x : P) :
    ¬ pass x ↔ ∃ y,Minimal (fun z => ¬pass z) y ∧ y ≤ x := by
  constructor
  · intro hx
    let B : Set P := {y | ¬pass y ∧ y ≤ x}
    obtain ⟨y,hy⟩ := B.toFinite.exists_minimal ⟨x,hx,le_rfl⟩
    exact ⟨y,⟨hy.1.1,fun _ h hl => hy.2 ⟨h,hl.trans hy.1.2⟩ hl⟩,hy.1.2⟩
  · exact fun ⟨_,h,hy⟩ hx => h.1 (hp _ _ hy hx)

end RenewableSelfRevision.HistoricalBasal

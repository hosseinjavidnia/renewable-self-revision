import RenewableSelfRevision.Contract.Dynamics

noncomputable section
namespace RenewableSelfRevision.Contract
open Set Filter Topology Markov Markov.Law
open scoped Classical

variable {S A I : Type*} [Fintype A] [Fintype I] {Q : Law S A}

variable {i j : S} {a : A} {p : ℕ → S × A}

def source (j : S) (p : ℕ → S × A) : ℕ → S
  | 0 => j
  | n+1 => (p n).1

def suffix (p : ℕ → S × A) : ℕ → List A
  | 0 => []
  | n+1 => (p n).2 :: suffix p n

def past (Q : Law S A) (j : S) := {p : ℕ → S × A |
  ∀ n : ℕ, 0 < Q.p (p n).1 (p n).2 ∧ Q.dest (p n).1 (p n).2 = source j p n}

omit [Fintype A] in
theorem suffix_length (p : ℕ → S × A) (n : ℕ) : (suffix p n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [suffix,ih]

theorem suffix_legal (h : p ∈ past Q j) (n : ℕ) :
    Q.admissible (source j p n) (suffix p n) ∧ Q.last (source j p n) (suffix p n) = j := by
  induction n with
  | zero => exact ⟨trivial,rfl⟩
  | succ n ih =>
    rw [source,suffix,admissible,last,(h n).2]
    exact ⟨⟨(h n).1,ih.1⟩,ih.2⟩

theorem incoming (Q : Law S A) (j : S) : ∃ e : S × A,
    0 < Q.p e.1 e.2 ∧ Q.dest e.1 e.2 = j := by
  have ht := Q.total j
  have hp : ∃ a, 0 < Q.p j a := by
    by_contra! hh
    have := Finset.sum_nonpos (s:=Finset.univ) (fun a _ => hh a)
    linarith
  obtain ⟨a,ha⟩ := hp
  obtain ⟨w,hw,hj⟩ := Perron.reach_word Q (Q.dest j a) j
  suffices ∀ (i : S) (a : A) (w : List A), 0 < Q.p i a →
      Q.admissible (Q.dest i a) w → Q.last (Q.dest i a) w = j →
      ∃ e : S × A, 0 < Q.p e.1 e.2 ∧ Q.dest e.1 e.2 = j from this j a w ha hw hj
  intro i a w h he hf
  induction w generalizing i a with
  | nil => exact ⟨(i,a),h,hf⟩
  | cons u v ih => exact ih _ _ he.1 he.2 hf

def backwards (e : S → S × A) (j : S) : ℕ → S × A
  | 0 => e j
  | n+1 => e (backwards e j n).1

theorem past_nonempty (Q : Law S A) (j : S) : (past Q j).Nonempty := by
  choose e he using incoming Q
  refine ⟨backwards e j,fun n => ?_⟩
  cases n with
  | zero => exact he j
  | succ n => exact he (backwards e j n).1

def tail (p : ℕ → S × A) (n : ℕ) := p (n+1)
def push (i : S) (a : A) (p : ℕ → S × A) : ℕ → S × A
  | 0 => (i,a)
  | n+1 => p n

theorem tail_legal (h : p ∈ past Q j) : tail p ∈ past Q (p 0).1 := by
  intro n
  cases n <;> exact h (_+1)

theorem push_legal (h : p ∈ past Q i) (ha : 0 < Q.p i a) :
    push i a p ∈ past Q (Q.dest i a) := by
  intro n
  cases n with
  | zero => exact ⟨ha,rfl⟩
  | succ n => cases n <;> exact h _

omit [Fintype A] in
theorem suffix_tail (p : ℕ → S × A) (n : ℕ) :
    suffix p (n+1) = suffix (tail p) n ++ [(p 0).2] := by
  induction n with
  | zero => rfl
  | succ n ih => rw [suffix,ih,suffix,tail,List.cons_append]

omit [Fintype A] in
theorem source_tail (j : S) (p : ℕ → S × A) (n : ℕ) :
    source j p (n+1) = source (p 0).1 (tail p) n := by
  cases n <;> rfl


theorem suffix_extend (h : p ∈ past Q j) {n m : ℕ} (hm : n ≤ m) :
    ∃ w, suffix p m = w ++ suffix p n ∧ Q.admissible (source j p m) w ∧
      Q.last (source j p m) w = source j p n := by
  induction m, hm using Nat.le_induction with
  | base => exact ⟨[],rfl,trivial,rfl⟩
  | succ m hm ih =>
    obtain ⟨w,hw,he,hj⟩ := ih
    refine ⟨(p m).2 :: w,?_,?_,?_⟩
    · rw [suffix,hw,List.cons_append]
    · rw [source,admissible,(h m).2]
      exact ⟨(h m).1,he⟩
    · rw [source,last,(h m).2]
      exact hj

section Product
variable [TopologicalSpace S] [TopologicalSpace A] [DiscreteTopology S] [DiscreteTopology A]

omit [Fintype A] [DiscreteTopology S] [DiscreteTopology A] in
theorem source_cont (j : S) (n : ℕ) : Continuous (fun p : ℕ → S × A => source j p n) := by
  cases n with
  | zero => exact continuous_const
  | succ n => exact (continuous_apply n).fst

theorem past_compact [Fintype S] (Q : Law S A) (j : S) : IsCompact (past Q j) := by
  apply IsClosed.isCompact
  unfold past
  rw [setOf_forall]
  refine isClosed_iInter fun n => ?_
  let D := {x : (S × A) × S | 0 < Q.p x.1.1 x.1.2 ∧ Q.dest x.1.1 x.1.2 = x.2}
  exact (isClosed_discrete D).preimage ((continuous_apply n).prodMk (source_cont j n))

omit [Fintype A] [DiscreteTopology S] in
theorem suffix_cont [TopologicalSpace (List A)] [DiscreteTopology (List A)] (n : ℕ) :
    Continuous (fun p : ℕ → S × A => suffix p n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    have he : Continuous (fun p : A × List A => p.1 :: p.2) := continuous_of_discreteTopology
    exact he.comp ((continuous_apply n).snd.prodMk ih)

end Product
end RenewableSelfRevision.Contract


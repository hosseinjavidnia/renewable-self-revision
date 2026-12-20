import RenewableSelfRevision.Supply.Schedule

noncomputable section
namespace RenewableSelfRevision.Supply
open Finset Matrix Sparse Filter Topology
open scoped Classical
variable {S : Type*} [Fintype S] [DecidableEq S] (K : Matrix S S ℝ) (b : ℝ)
  (M : ℕ)

def once (a : ℕ) (u : S → ℝ) := if a = 0 then b • u else K *ᵥ u
def scheduled (n j : ℕ) := b^(n-j) • ((K^j) *ᵥ (1:S → ℝ))
def chosen (h : ℕ) (w : List Tick) := scheduled K b w.length (funded M h w)

/-- The upper relaxation even knows the entire future external schedule.
A different action and continuation bound may be selected at each state. -/
def policy : ℕ → List Tick → (S → ℝ) → Prop
  | _, [], v => v ≤ 1
  | h, t::w, v => ∀ i, ∃ a ≤ take h t.1, ∃ z,
      policy (finishStep M h a t) w z ∧ v i ≤ once K b a z i

variable {K b M} {n j l a : ℕ} {u v : S → ℝ}

omit [DecidableEq S] in
theorem once_mono (nn : NN K) (hb : 0 ≤ b) (hu : u ≤ v) (a : ℕ) :
    once K b a u ≤ once K b a v := by
  unfold once
  split
  · exact fun i => mul_le_mul_of_nonneg_left (hu i) hb
  · exact monotone_vec nn hu

theorem once_eq (K : Matrix S S ℝ) (b : ℝ) (ha : a ≤ 1) (hj : j ≤ n) :
    once K b a (scheduled K b n j) = scheduled K b (n+1) (a+j) := by
  interval_cases a
  · rw [once,if_pos rfl,scheduled,scheduled,zero_add,show n+1-j=n-j+1 by omega,
      pow_succ',smul_smul]
  rw [once,if_neg (by decide : (1:ℕ) ≠ 0),scheduled,scheduled,show n+1-(1+j)=n-j by omega,
      Nat.add_comm 1 j,pow_succ',←mulVec_mulVec,mulVec_smul]

theorem scheduled_mono (nn : NN K) (hb : 0 ≤ b) (hp : b • (1:S → ℝ) ≤ K *ᵥ 1)
    (hj : j ≤ l) (hl : l ≤ n) : scheduled K b n j ≤ scheduled K b n l := by
  induction l,hj using Nat.le_induction with
  | base => exact le_rfl
  | succ l _ ih =>
    refine (ih (by omega)).trans ?_
    have h := monotone_vec (pow_nn nn l) hp
    rw [mulVec_smul,mulVec_mulVec,←pow_succ] at h
    rw [scheduled,scheduled,show n-l=n-(l+1)+1 by omega,pow_succ,←smul_smul]
    exact fun i => mul_le_mul_of_nonneg_left (h i) (pow_nonneg hb _)

theorem greedy_eq (K : Matrix S S ℝ) (b : ℝ) (M h : ℕ) (t : Tick) (w : List Tick) :
    chosen K b M h (t::w) =
      once K b (take h t.1) (chosen K b M (finishStep M h (take h t.1) t) w) :=
  (once_eq K b (take_le _ _) (funded_le _ _ _)).symm

theorem greedy_policy (K : Matrix S S ℝ) (b : ℝ) (M h : ℕ) (w : List Tick) :
    policy K b M h w (chosen K b M h w) := by
  induction w generalizing h with
  | nil => simp [policy,chosen,scheduled,funded]
  | cons t w ih =>
    rw [greedy_eq]
    exact fun i => ⟨_,le_refl _,_,ih _,le_rfl⟩

theorem dominates (nn : NN K) (hb : 0 ≤ b) (hp : b • (1:S → ℝ) ≤ K *ᵥ 1)
    {h : ℕ} {w : List Tick} (hu : policy K b M h w u) : u ≤ chosen K b M h w := by
  induction w generalizing h u with
  | nil => simpa [policy,chosen,scheduled,funded] using hu
  | cons t w ih =>
    intro i
    obtain ⟨a,ha,z,hz,hi⟩ := hu i
    refine hi.trans (((once_mono nn hb (ih hz) a) i).trans ?_)
    rw [chosen,once_eq K b (ha.trans (take_le _ _)) (funded_le _ _ _)]
    let y := finishStep M h a t
    have hc : attainable M h (t::w) (a+funded M y w) (leftOver M y w) :=
      ⟨a,ha,_,rfl,affordable M y w⟩
    exact scheduled_mono nn hb hp (greedy_count le_rfl le_rfl hc) (funded_le _ _ _) i

omit [DecidableEq S] in
theorem skip_dominates (nn : NN K) (hb : 0 ≤ b) (hp : K *ᵥ 1 ≤ b • (1:S → ℝ))
    {h : ℕ} {w : List Tick} (hu : policy K b M h w u) : u ≤ b^w.length • (1:S → ℝ) := by
  induction w generalizing h u with
  | nil => simpa [policy] using hu
  | cons t w ih =>
    intro i
    obtain ⟨a,_,z,hz,hi⟩ := hu i
    refine hi.trans (((once_mono nn hb (ih hz) a) i).trans ?_)
    rw [once,List.length_cons]
    split
    · rw [smul_smul,pow_succ']
    rw [mulVec_smul,pow_succ,←smul_smul]
    exact mul_le_mul_of_nonneg_left (hp i) (pow_nonneg hb _)

end RenewableSelfRevision.Supply

import RenewableSelfRevision.Tenure.Terminal

noncomputable section
namespace RenewableSelfRevision.Tenure.Feeder
open Matrix Sparse Finset Filter Topology
open scoped Classical
variable {S : Type*} [Fintype S] (F : Feeder S) {g : S → ℝ}

/-- Up to n−1 moves. At a first entrance the reward g is fixed. -/
def hit (g : S → ℝ) : ℕ → S → ℝ
  | 0 => 0
  | n+1 => fun i => if F.terminal i then g i else (F.P *ᵥ hit g n) i

theorem increasing (h : 0 ≤ g) : Monotone (F.hit g) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero =>
    intro i
    simp only [hit,Pi.zero_apply,mulVec_zero]
    split; exact h i; exact le_rfl
  | succ n ih =>
    intro i
    rw [hit,hit]
    dsimp only
    split; exact le_rfl
    exact monotone_vec F.nn ih i

theorem hit_bound (h : 0 ≤ g) (ht : g ≤ 1) (n : ℕ) :
    0 ≤ F.hit g n ∧ F.hit g n ≤ 1 := by
  refine ⟨F.increasing h (Nat.zero_le n),?_⟩
  induction n with
  | zero => simp [hit]
  | succ n ih =>
    intro i
    rw [hit]
    dsimp only
    split; exact ht i
    exact (monotone_vec F.nn ih i).trans_eq (congrFun F.total i)

theorem reward_limit (hg : 0 ≤ g) (hu : g ≤ 1) :
    ∃ h : S → ℝ, (∀ i, Tendsto (fun n => F.hit g n i) atTop (𝓝 (h i))) ∧
      (∀ i, F.terminal i → h i = g i) ∧
      (∀ i, ¬F.terminal i → (F.P *ᵥ h) i = h i) := by
  let h (i : S) := ⨆ n, F.hit g n i
  have hh (i : S) : Tendsto (fun n => F.hit g n i) atTop (𝓝 (h i)) :=
    tendsto_atTop_ciSup (fun _ _ h => F.increasing hg h i)
      ⟨1,Set.forall_mem_range.mpr fun n => (F.hit_bound hg hu n).2 i⟩
  refine ⟨h,hh,?_,?_⟩
  · intro i hi
    have hs := (hh i).comp (tendsto_add_atTop_nat 1)
    exact tendsto_nhds_unique hs (tendsto_const_nhds.congr fun n => by
      simp only [Function.comp_apply,hit,if_pos hi])
  intro i hi
  have hs := (hh i).comp (tendsto_add_atTop_nat 1)
  have hc : Tendsto (fun n => (F.P *ᵥ F.hit g n) i) atTop (𝓝 ((F.P *ᵥ h) i)) :=
    tendsto_finset_sum _ (fun j _ => (hh j).const_mul _)
  exact tendsto_nhds_unique hc (hs.congr fun n => by
    simp only [Function.comp_apply,hit,if_neg hi])

theorem terminal_hit {h : S → ℝ} (hh : F.P *ᵥ h = h)
    (ht : ∀ i, F.terminal i → h i = g i) (hg : 0 ≤ g) (hu : g ≤ 1) (i : S) :
    Tendsto (fun n => F.hit g n i) atTop (𝓝 (h i)) := by
  obtain ⟨v,hv,he,hv'⟩ := F.reward_limit hg hu
  have ha := F.unique (fun j _ => congrFun hh j) hv' (fun j hj =>
    (ht j hj).trans (he j hj).symm)
  exact ha.symm ▸ hv i

theorem almost_sure (i : S) : Tendsto (fun n => F.hit 1 n i) atTop (𝓝 1) :=
  F.terminal_hit F.total (fun _ _ => rfl) zero_le_one le_rfl i

end RenewableSelfRevision.Tenure.Feeder

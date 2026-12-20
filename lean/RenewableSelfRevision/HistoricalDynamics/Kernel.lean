import RenewableSelfRevision.HistoricalDynamics.Bellman

noncomputable section
namespace RenewableSelfRevision.HistoricalDynamics.Network
open Filter Topology Finset
open scoped Classical
variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] (N : Network S A)

def K (n : ℕ) := univ.filter (fun x => N.V n x = 1)

theorem Kmem (n : ℕ) (x : S) : x ∈ N.K n ↔ N.V n x = 1 := by simp [K]

theorem Kanti : Antitone N.K := by
  intro i j h x hx
  rw [Kmem] at *
  exact le_antisymm (N.Vle _ _) (hx ▸ (N.Vanti x h))

theorem Knext (n : ℕ) (x : S) :
    x ∈ N.K (n+1) ↔ ∃ a, ∑ y, N.P x a y = 1 ∧ ∀ y, 0 < N.P x a y → y ∈ N.K n := by
  simp only [N.Kmem, ← N.rowEquality x _ (N.Vle n)]
  constructor
  · intro h
    exact ⟨N.best (N.V n) x, h⟩
  · rintro ⟨a,h⟩
    exact le_antisymm (N.Vle _ _) (h ▸ N.rowBest (N.V n) x a)

theorem stableExists : ∃ n ≤ Fintype.card S, N.K (n+1) = N.K n := by
  by_contra! h
  have hh (n : ℕ) (hn : n ≤ Fintype.card S + 1) : (N.K n).card + n ≤ Fintype.card S := by
    induction n with
    | zero => simpa using card_le_univ (N.K 0)
    | succ n ih =>
      have lt := card_lt_card (show N.K (n+1) ⊂ N.K n from
        ⟨N.Kanti (Nat.le_succ n), fun h' => h n (by omega)
          (Subset.antisymm (N.Kanti (Nat.le_succ n)) h')⟩)
      specialize ih (by omega)
      omega
  specialize hh _ le_rfl
  omega

theorem stabilized (x : S) : N.v x = 1 ↔ x ∈ N.K (Fintype.card S) := by
  obtain ⟨m,hm,hs⟩ := N.stableExists
  have hk : ∀ i, N.K (m+i) = N.K m := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      ext y
      calc
        _ ↔ y ∈ N.K (m+1) := by rw [← Nat.add_assoc, N.Knext,N.Knext,ih]
        _ ↔ _ := by rw [hs]
  constructor
  · intro h
    rw [Kmem]
    have hh := ciInf_le (f := fun n => N.V n x)
      ⟨0, by rintro _ ⟨n,rfl⟩; exact N.Vpos n x⟩ (Fintype.card S)
    exact le_antisymm (N.Vle _ _) (h ▸ show N.v x ≤ _ from hh)
  · intro h
    have hu := N.Kanti hm h
    apply tendsto_nhds_unique (N.limit x)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop m] with i hi
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi
    exact ((N.Kmem _ _).mp ((hk j).symm ▸ hu)).symm

theorem longEnough {n : ℕ} (hn : Fintype.card S ≤ n) (x : S) (hx : N.v x ≠ 1) :
    N.V n x < 1 := by
  exact lt_of_le_of_ne (N.Vle n x) (fun h => hx
    ((N.stabilized x).mpr (N.Kanti hn ((N.Kmem _ _).mpr h))))

theorem uniformGap {n : ℕ} (hn : Fintype.card S ≤ n) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ x, N.v x ≠ 1 → N.V n x ≤ r := by
  have H : ∀ᶠ r : ℝ in 𝓝[<] 1, ∀ x, N.v x ≠ 1 → N.V n x ≤ r := by
    apply eventually_all.mpr
    intro x
    by_cases h : N.v x = 1
    · exact Eventually.of_forall (fun _ hx => (hx h).elim)
    exact ((lt_mem_nhds (N.longEnough hn x h) : ∀ᶠ t : ℝ in 𝓝 1, N.V n x < t).filter_mono
      nhdsWithin_le_nhds).mono (fun _ hr _ => hr.le)
  obtain ⟨r,hr,h0,h1⟩ := (H.and
    (((lt_mem_nhds (zero_lt_one : (0:ℝ) < 1) : ∀ᶠ t : ℝ in 𝓝 1, 0 < t).filter_mono
      nhdsWithin_le_nhds).and (show ∀ᶠ t : ℝ in 𝓝[<] 1, t < 1 from self_mem_nhdsWithin))).exists
  exact ⟨r,h0,h1,hr⟩

end RenewableSelfRevision.HistoricalDynamics.Network

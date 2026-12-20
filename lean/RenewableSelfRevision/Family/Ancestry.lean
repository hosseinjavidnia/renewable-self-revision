import RenewableSelfRevision.Family.Examples
noncomputable section
namespace RenewableSelfRevision.Family
open MeasureTheory Set
open scoped Classical
variable {A : Type*}

def live (c : A → Finset A) : ℕ → A → Prop
  | 0,_ => True
  | n+1,i => ∃ j ∈ c i, live c n j

theorem shorter (c : A → Finset A) (i : A) (n : ℕ) :
    live c (n+1) i → live c n i := by
  induction n generalizing i with
  | zero => intro _; trivial
  | succ n ih =>
    rintro ⟨j,hj,h⟩
    exact ⟨j,hj,ih j h⟩

theorem unbounded (c : A → Finset A) (i : A) (h : ∀ n, live c n i) :
    ∃ j ∈ c i, ∀ n, live c n j := by
  by_contra! hh
  have he : ∀ j, ∃ n, j ∈ c i → ¬live c n j := by
    intro j
    by_cases hj : j ∈ c i
    · obtain ⟨n,hn⟩ := hh j hj
      exact ⟨n,fun _ => hn⟩
    exact ⟨0,fun h => False.elim (hj h)⟩
  choose b hb using he
  let m := (c i).sup b
  obtain ⟨j,hj,hl⟩ := h (m+1)
  have ha : Antitone (fun n => live c n j) :=
    antitone_nat_of_succ_le (fun n => shorter c j n)
  exact hb j hj (ha (Finset.le_sup (f:=b) hj) hl)

theorem ancestry (c : A → Finset A) (i : A) :
    (∀ n, live c n i) ↔ ∃ z : ℕ → A, z 0=i ∧ ∀ n, z (n+1) ∈ c (z n) := by
  constructor
  · intro h
    let B := {j : A // ∀ n, live c n j}
    have hs (j : B) : ∃ k : B, k.val ∈ c j.val := by
      obtain ⟨k,hk,hb⟩ := unbounded c j.val j.property
      exact ⟨⟨k,hb⟩,hk⟩
    choose f hf using hs
    let z := fun n => f^[n] (⟨i,h⟩ : B)
    refine ⟨fun n => (z n).val,rfl,fun n => ?_⟩
    simp only [z,Function.iterate_succ_apply']
    exact hf _
  rintro ⟨z,hz,h⟩ n
  have ht (k : ℕ) : ∀ m, live c k (z m) := by
    induction k with
    | zero => intro m;trivial
    | succ k ih => exact fun m => ⟨_,h m,ih _⟩
  exact hz ▸ ht n 0

theorem line {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N : Ω → ℕ} (c : Ω → A → Finset A) (i : A)
    (L : Law μ N (fun n => {w | live (c w) n i})) (h : ¬∀ᵐ z ∂μ, N z = 1) :
    0 < μ.real {w | ∃ z : ℕ → A, z 0=i ∧ ∀ n, z (n+1) ∈ c w (z n)} ↔ 1 < mean μ N := by
  have he : {w | ∃ z : ℕ → A, z 0=i ∧ ∀ n, z (n+1) ∈ c w (z n)} =
      ⋂ n, {w | live (c w) n i} := by
    ext w
    simp only [mem_setOf_eq,mem_iInter,ancestry]
  rw [he]
  exact L.lives h

end RenewableSelfRevision.Family

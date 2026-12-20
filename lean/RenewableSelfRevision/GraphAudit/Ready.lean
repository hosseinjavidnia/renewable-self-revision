import RenewableSelfRevision.GraphAudit.Trial
noncomputable section
namespace RenewableSelfRevision.GraphAudit
open Finset HistoricalFormation
open scoped Classical
variable {S : Type} [Fintype S] {R : S → S → Prop} {s r : S} {k : Rates} {E : ℕ}

namespace Use
def armed (d : Law S) (v : Clocks S) (z : Bool) :=
  ∃ u, Trace d z (beginAt d (!z)) u (beginAt d z) ∧
       tally changes u = 1 ∧ u.length = 2+d.cost ∧
       0 < chance d v z (beginAt d (!z)) u ∧
       ¬accepts d z (beginAt d z) .turn ∧ accepts d (!z) (beginAt d z) .turn

variable {d : Law S} {v : Clocks S}
theorem firing (hd : d.key ≠ d.inlet) (h : repair d.g d.key)
    (hv : ∀ i, 0 < v.rate i) (z : Bool) : armed d v z := by
  obtain ⟨u,ht,hc,hl,hr⟩ := rearm hd h z
  exact ⟨u,ht,hc,hl,positive ht (fun i _ => hv i),hr⟩

theorem role (hd : d.key ≠ d.inlet) (h : repair d.g d.key)
    (hv : ∀ i, (∀ j, i ≠ .decay j) → 0 < v.rate i) (n : ℕ) :
    ∃ u, Trace d true (beginAt d false) u (whole true (d.cap-d.cost)) ∧
      tally jobs u = n ∧ tally changes u = 1 ∧ 0 < chance d v true (beginAt d false) u := by
  obtain ⟨i,he⟩ := replace hd h true
  obtain ⟨hc,hm,hw⟩ := rounds d (Nat.sub_pos_of_lt d.fits)
    (Nat.sub_lt (d.paid.trans d.fits) d.paid) n
  refine ⟨_,append he hc,?_,?_,positive (append he hc) ?_⟩
  · rw [tally_add,hm]; exact Nat.zero_add _
  · rw [tally_add,hw]; rfl
  intro j hj
  apply hv j
  rintro t rfl
  have hx (m : ℕ) : Op.decay t ∉ round m := by
    induction m with
    | zero => simp [round]
    | succ m ih => simp [round,ih]
  simp [hx] at hj

theorem boundary (k : Rates) (hh : ∀ i j, Relation.ReflTransGen d.g i j)
    (hs : 0 < k.start) (hd : d.key ≠ d.inlet) (hv : ∀ i, 0 < v.rate i) :
    0 < mass d.g d.inlet d.key k d.cap (initial S) ∧
    bound k (Fintype.card S) d.cap ≤ mass d.g d.inlet d.key k d.cap (initial S) ∧
    (∀ i, ∃ j, Trace d false (beginAt d false) [.decay i,.mend j i] (beginAt d false) ∧
      0 < chance d v false (beginAt d false) [.decay i,.mend j i]) ∧ armed d v true := by
  have hr := (connects hh hd).1
  refine ⟨(entry _ _ _ _ _).mpr ⟨hs,hh _⟩,(build _ _ _ (hh _)).trans (le_mass _ _ _ _ _ _ _),
    ?_,firing hd (hr _) hv _⟩
  intro i
  have ht : ∃ t, t ≠ i := by
    by_cases h : i = d.key
    · exact ⟨d.inlet,by rw [h]; exact hd.symm⟩
    exact ⟨d.key,Ne.symm h⟩
  obtain ⟨j,hj⟩ := lose i false (d:=d) (hr _) ht
  exact ⟨j,hj,positive hj (fun i _ => hv i)⟩

end Use

end RenewableSelfRevision.GraphAudit

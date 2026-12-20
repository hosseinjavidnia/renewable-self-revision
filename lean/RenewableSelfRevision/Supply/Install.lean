import RenewableSelfRevision.Supply.Access

noncomputable section
namespace RenewableSelfRevision.Supply.Design
open Finset Matrix Relation Sparse Filter Topology
open scoped Classical
variable {X W : Type} [Preorder X] [Fintype W] (D : Design X W) {p : W → ℝ}

def service (p : W → ℝ) (B : ℕ) (n : ℕ) :=
  survival (D.matrix p B) (D.bin B).μ n

theorem service_iff (hp : ∀ w, 0 < p w) (B n : ℕ) :
    0 < D.service p B n ↔ ∃ i, 0 < (D.bin B).μ i ∧ deep (D.bin B).move n i := by
  rw [service,survival,matrix,kernel_power,dotProduct]
  rw [sum_pos_iff_of_nonneg (fun i _ => mul_nonneg ((D.bin B).nn i)
    (expand_nonneg hp zero_le_one _ _))]
  constructor
  · rintro ⟨i,_,hi⟩
    exact ⟨i,pos_of_mul_pos_left hi (expand_nonneg hp zero_le_one _ _),
      (positive_depth hp _).mp (pos_of_mul_pos_right hi ((D.bin B).nn i))⟩
  rintro ⟨i,hi,hh⟩
  exact ⟨i,mem_univ _,mul_pos hi ((positive_depth hp _).mpr hh)⟩

theorem service_lifts (hp : ∀ w, 0 < p w) {B n : ℕ} (h : 0 < D.service p B n) :
    ∃ x ∈ D.entry, deep D.step n x := by
  obtain ⟨i,hi,hf⟩ := (D.service_iff hp B n).mp h
  obtain ⟨x,hx,hx'⟩ := D.launch B i hi
  refine ⟨x,hx,(positive_depth hp n).mp ?_⟩
  exact ((positive_depth hp _).mpr hf).trans_le
    (D.projection hp 1 zero_le_one 1 (fun _ _ _ => le_rfl) _ _ _ hx')

theorem single [WellQuasiOrderedLE X] (hp : ∀ w, 0 < p w) (hf : D.entry.Finite)
    (ha : ∀ n, ∃ B, 0 < D.service p B n) : ∃ B, 0 < D.rate p B := by
  obtain ⟨x,hx,h⟩ := arbitrarily (F:=D.step) hf fun n => by
    obtain ⟨B,hB⟩ := ha n
    exact D.service_lifts hp hB
  obtain ⟨z,hz,hz'⟩ := branch h
  obtain ⟨m,n,hm,hle⟩ := wellQuasiOrdered_le z
  apply (D.cover hp le_rfl).mpr
  refine ⟨z m,n-m,⟨z m,⟨z 0,hz.symm ▸ hx,prefix_reach hz' m⟩,le_rfl⟩,by omega,?_⟩
  rw [zero_pow (by omega : n-m ≠ 0)]
  exact positive_trace hp hz' _ _ _ (by rw [Nat.add_sub_of_le hm.le]; exact hle)

theorem positive_rate (hp : ∀ w, 0 < p w) (B : ℕ) :
    0 < D.rate p B ↔ ∀ n, 0 < D.service p B n := by
  have nn := kernel_nn hp (D.bin B).move
  constructor
  · exact survives nn (D.bin B).nn
  intro h
  apply lt_of_not_ge
  intro he
  exact (h _).ne' (zero_peak nn (D.bin B).nn (le_antisymm he (peak_nn _ _))
    (Fintype.card (D.bin B).S) le_rfl)

theorem fixed_starts [WellQuasiOrderedLE X] (hp : ∀ w, 0 < p w) (hf : D.entry.Finite) :
    (∀ n, ∃ B, 0 < D.service p B n) ↔ ∃ B, ∀ n, 0 < D.service p B n := by
  constructor
  · intro h
    obtain ⟨B,hB⟩ := D.single hp hf h
    exact ⟨B,(D.positive_rate hp B).mp hB⟩
  rintro ⟨B,hB⟩ n
  exact ⟨B,hB n⟩

end RenewableSelfRevision.Supply.Design

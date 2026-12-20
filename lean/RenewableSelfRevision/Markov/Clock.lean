import RenewableSelfRevision.Markov.Carry

noncomputable section
namespace RenewableSelfRevision.Markov.Law
open RenewableSelfRevision.Reserve RenewableSelfRevision.Coefficient
variable {S A E : Type*} [Fintype S] [Fintype A] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (Q : Law S A) (o : S) (Y : S → A → E)
    {i : S} {K U x B T : ℝ} {w : List A}

/-- The clock holds the terminal value on the final fractional interval. -/
def checkpoint (B : ℝ) (n m : ℕ) {T : ℝ} (t : Time T) : Prop :=
  B^2*(t:ℝ) = (m:ℝ) ∨ (m=n ∧ (n:ℝ) ≤ B^2*(t:ℝ))

theorem at_cut (hB : 0 < B) {m n : ℕ} (hm : m ≤ n) {t : Time T}
    (ht : (n:ℝ) ≤ B^2*(t:ℝ)) :
    ∃ s : Set.Iic t, B^2*(s.val:ℝ) = (m:ℝ) := by
  have he : (m:ℝ) ≤ B^2*(t:ℝ) := (Nat.cast_le.mpr hm).trans ht
  have hl := (div_le_iff₀' (by positivity : 0 < B^2)).mpr he
  refine ⟨⟨⟨(m:ℝ)/B^2,by positivity,hl.trans t.property.2⟩,hl⟩,?_⟩
  exact mul_div_cancel₀ _ (by positivity)

omit [Fintype A] in
theorem at_prefix (ht : 0 ≤ T) (hB : 0 < B) (hw : w.length = horizon T B)
    {m : ℕ} (hm : m ≤ w.length) :
    ∃ t : Time T, checkpoint B w.length m t := by
  have he : (w.length:ℝ) ≤ B^2*T := by rw [hw]; exact Nat.floor_le (by positivity)
  obtain ⟨s,h⟩ := at_cut (t := (⟨T,ht,le_rfl⟩ : Time T)) hB hm he
  exact ⟨s.val,Or.inl h⟩

def potential (ℓ : E →L[ℝ] ℝ) (i : S) := ℓ (Q.corrector o (Q.row Y) i)

variable (L : S → A → List ℝ) (ℓ : E →L[ℝ] ℝ)
    (h : ∀ i a, net L i a = ℓ (Y i a))
include h

theorem at_checkpoint (hB : 0 < B) {t : Time T} {m : ℕ} (ht : checkpoint B w.length m t)
    (i : S) :
    B * ℓ (Q.scaledPath (Q.correct o Y) i T B w t) =
      Q.partialSum (net L) i w m + Q.potential o Y ℓ (Q.last i (w.take m)) -
        Q.potential o Y ℓ i := by
  change B * ℓ (B⁻¹ • Q.line (Q.correct o Y) i w (B^2*(t:ℝ))) = _
  rw [map_smul,smul_eq_mul,← mul_assoc,mul_inv_cancel₀ hB.ne',one_mul]
  have e : Q.line (Q.correct o Y) i w (B^2*(t:ℝ)) =
      Q.accumulated (Q.correct o Y) i (w.take m) := by
    rcases ht with e|⟨rfl,e⟩
    · rw [e,line_at_nat]; rfl
    · rw [line_after _ _ _ _ e,List.take_length]
  rw [e,telescope,map_sub,map_add,partialSum,Q.read_total Y ℓ h]
  rfl

theorem at_checkpoint_covered (hK : 0 ≤ K) (hL : boundedLists L K)
    (hu : ∀ j, |Q.potential o Y ℓ j| ≤ U) (hB : 0 < B) {d : ℝ}
    (hc : covered x (Q.potential o Y ℓ) i K U (B*d))
    {t : Time T} {m : ℕ} (ht : checkpoint B w.length m t) (hm : m ≤ w.length)
    {y : ℝ}
    (hy : reflected d (ℓ (Q.scaledPath (Q.correct o Y) i T B w t))
      (Set.range (fun s : Set.Iic t => ℓ (Q.scaledPath (Q.correct o Y) i T B w s.val))) ≤ y) :
    covered (run x (Q.book L i (w.take m))) (Q.potential o Y ℓ)
      (Q.last i (w.take m)) K U (B*y) := by
  have hn : (m:ℝ) ≤ B^2*(t:ℝ) := by
    rcases ht with e|⟨e,hl⟩
    · exact e.symm.le
    · rw [e]; exact hl
  letI : CompactSpace (Set.Iic t) := isCompact_iff_compactSpace.mp isClosed_Iic.isCompact
  refine Q.carry_reflection L (v := fun s => ℓ (Q.scaledPath (Q.correct o Y) i T B w s)) _ hK hL hu hB hc t (isCompact_range (by fun_prop)).bddBelow
    (Q.at_checkpoint o Y L ℓ h hB ht i) ?_ hy
  intro b hb
  rw [List.length_take,min_eq_left hm] at hb
  obtain ⟨s,hs⟩ := at_cut hB hb hn
  refine ⟨s,?_⟩
  rw [partialSum,List.take_take,min_eq_left hb]
  exact Q.at_checkpoint o Y L ℓ h hB (w := w) (t := s.val) (Or.inl hs) i

end RenewableSelfRevision.Markov.Law

import RenewableSelfRevision.WitnessAudit.Operations

noncomputable section
namespace RenewableSelfRevision.WitnessAudit
open Finset MeasureTheory Real Predictor Stage
open scoped Classical
variable {S : Type} [Fintype S] {R : S → S → Prop} {s : S}
    {r : Rates} {ε T : ℝ} {Ω : Type*} [MeasurableSpace Ω]

inductive Follow (R : S → S → Prop) (s : S) (r : Rates) (ε : ℝ) :
    Stage S → List ℝ → Prop where
  | endAt : Follow R s r ε done []
  | next {x z : Stage S} {k : ℝ} {l : List ℝ} (g : Step R s r ε x z k)
    (tail : Follow R s r ε z l) : Follow R s r ε x (k::l)

def lastThree (r : Rates) (ε : ℝ) := [r.s*ε, r.c*ε, r.c*ε]
def rates (r : Rates) (ε : ℝ) (m : ℕ) :=
  r.a :: (r.k*ε) :: (List.replicate (m-1) (r.g*ε) ++ lastThree r ε)

theorem found (h : ∀ t, Relation.ReflTransGen R s t) (r : Rates) (ε : ℝ) :
    Follow R s r ε empty (rates r ε (Fintype.card S)) := by
  have hx {A : Finset S} {n : ℕ} (he : HistoricalFormation.extendsBy R A n univ) :
      Follow R s r ε (growing A) (List.replicate n (r.g*ε) ++ lastThree r ε) := by
    generalize hb : (univ : Finset S) = B at he
    induction he with
    | endAt A =>
      subst A
      exact .next .install (.next .first (.next .second .endAt))
    | next h1 h2 h3 _ ih =>
      rw [List.replicate_succ,List.cons_append]
      exact .next (.add h1 h2 h3) (ih hb)
  refine .next .receive (.next .start (hx ?_))
  simpa only [card_singleton] using HistoricalFormation.expansion R s {s} (by simp) h

theorem size (m : ℕ) (hm : 1 ≤ m) :
    (rates r ε m).length = m+4 ∧
    (rates r ε m).prod = r.a * r.k * r.g^(m-1) * r.s * r.c^2 * ε^(m+3) := by
  simp only [rates,lastThree,List.length_cons,List.length_append,List.length_nil,
    List.length_replicate,List.prod_cons,List.prod_append,List.prod_replicate,List.prod_nil]
  refine ⟨by omega,?_⟩
  rw [mul_pow,show m+3 = (m-1)+4 by omega,pow_add]
  ring

def modulated (x : Stage S) (r : Rates) (k y : ℝ) :=
  match x with
  | empty => r.a
  | _ => k*y

theorem Step.rate {x z : Stage S} {q : ℝ} (h : Step R s r ε x z q)
    (he : 0 < ε) : 0 < q ∧ ∃ k : ℝ, 0 < k ∧ q = modulated x r k ε := by
  cases h with
  | receive => exact ⟨r.ha,1,one_pos,rfl⟩
  | start => exact ⟨mul_pos r.hk he,r.k,r.hk,rfl⟩
  | add => exact ⟨mul_pos r.hg he,r.g,r.hg,rfl⟩
  | install => exact ⟨mul_pos r.hs he,r.s,r.hs,rfl⟩
  | first | second => exact ⟨mul_pos r.hc he,r.c,r.hc,rfl⟩

/-- Uniformization is stopped on the first exit from the retained states. The measure
on each tick contains the mass of histories with the prescribed total number of ticks,
including the current field value before the mark is drawn. -/
structure Ticks (R : S → S → Prop) (s : S) (r : Rates) (ε T : ℝ) (m : ℕ)
    (vis : ℕ → Stage S → Measure Ω) (Y : ℕ → Ω → ℝ) : Prop where
  fin : ∀ i x, IsFiniteMeasure (vis i x)
  low : ∀ i, ∀ w, ε ≤ Y i w
  law : (vis 0 empty).real Set.univ = poisson (r.cap m*T) (m+4)
  mark : ∀ i, i < m+4 → ∀ {x z q}, Step R s r ε x z q →
    ∀ k : ℝ, 0 < k → q = modulated x r k ε →
    Integrable (fun w => modulated x r k (Y i w) / r.cap m) (vis i x) ∧
    (∫ w, modulated x r k (Y i w) / r.cap m ∂vis i x) ≤ (vis (i+1) z).real Set.univ

variable {m : ℕ} {vis : ℕ → Stage S → Measure Ω} {Y : ℕ → Ω → ℝ}

theorem Ticks.follow (h : Ticks R s r ε T m vis Y) (hm : 1 ≤ m) (he : 0 < ε)
    {x : Stage S} {l : List ℝ} (g : Follow R s r ε x l) {i : ℕ} (hi : i+l.length = m+4) :
    (vis i x).real Set.univ * l.prod / r.cap m ^ l.length ≤
      (vis (m+4) done).real Set.univ := by
  have hu := r.positive hm
  induction g generalizing i with
  | endAt => simp at hi; simp [hi]
  | @next x z q l hg ht ih =>
    obtain ⟨hq,k,hk,e⟩ := hg.rate he
    rw [List.length_cons] at hi
    haveI := h.fin i x
    obtain ⟨hf,ha⟩ := h.mark i (by omega) hg k hk e
    have hq' : (vis i x).real Set.univ * (q / r.cap m) ≤ (vis (i+1) z).real Set.univ := by
      rw [← smul_eq_mul,← integral_const]
      refine (integral_mono (integrable_const _) hf ?_).trans ha
      intro w
      dsimp
      rw [e]
      have hr := mul_le_mul_of_nonneg_left (h.low i w) hk.le
      apply div_le_div_of_nonneg_right _ hu.le
      cases x <;> simp [modulated,hr]
    have hn : 0 ≤ l.prod := by
      clear ih hi hg ha hq'
      induction ht with
      | endAt => simp
      | next h1 _ ih => rw [List.prod_cons]; exact mul_nonneg (h1.rate he).1.le ih
    refine le_trans ?_ (ih (i:=i+1) (by omega))
    rw [List.length_cons,List.prod_cons,pow_succ]
    convert div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hq' hn) (pow_nonneg hu.le l.length) using 1
    field_simp
end RenewableSelfRevision.WitnessAudit

import RenewableSelfRevision.Predictor.Arrival

noncomputable section
namespace RenewableSelfRevision.Predictor
open RenewableSelfRevision.Learning MeasureTheory ProbabilityTheory Set Real Topology Filter
open scoped ENNReal NNReal Classical

variable {Ω : Type*} {m : MeasurableSpace Ω}
    {μ : Measure Ω} {F : Filtration ℕ m}

def signAt (H : Set Ω) (ω : Ω) : ℝ := if ω ∈ H then -1 else 1

theorem sign_abs (H : Set Ω) (ω : Ω) : |signAt H ω| = 1 := by
  unfold signAt
  split <;> simp

def oriented (T : Trials μ F) (H : Set Ω) (hH : MeasurableSet[F 0] H) : Trials μ F where
  mark i ω := signAt H ω*T.mark i ω
  mean i ω := signAt H ω*T.mean i ω
  keep := T.keep
  mark_bound i ω := by rw [abs_mul,sign_abs,one_mul];exact T.mark_bound _ _
  mean_bound i ω := by rw [abs_mul,sign_abs,one_mul];exact T.mean_bound _ _
  keep_cases := T.keep_cases
  observed i := (Measurable.ite ((F.mono (Nat.zero_le _)) _ hH)
    measurable_const measurable_const).mul (T.observed i)
  expected i := (Measurable.ite ((F.mono (Nat.zero_le _)) _ hH)
    measurable_const measurable_const).mul (T.expected i)
  completion := T.completion
  centered i A hA V hV hB := by
    obtain ⟨B,hB⟩ := hB
    have hh := T.centered i A hA (fun ω => V ω*signAt H ω)
      (hV.mul (Measurable.ite ((F.mono (Nat.zero_le _)) _ hH)
        measurable_const measurable_const))
      ⟨B,fun ω => by rw [abs_mul,sign_abs,mul_one];exact hB ω⟩
    convert hh using 1
    congr 1
    ext ω
    ring

theorem oriented_score (T : Assay μ F) {H : Set Ω} (h : MeasurableSet[F 0] H)
    (k : ℕ) (ω : Ω) (hk : 0 < count T k ω) :
    centeredScore (oriented T.lift H h) k ω =
      signAt H ω*(2*count T k ω*(empirical T k ω - average T k ω)) := by
  rw [←score_identity T k ω hk,centeredScore,centeredScore,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by simp only [increment,oriented];ring

def directionalMiss (T : Assay μ F) (H : Set Ω) (n Δ : ℝ) :=
  {ω | ∃ k, count T k ω = n ∧ Δ/2 ≤ signAt H ω*(empirical T k ω-average T k ω)}

variable [IsProbabilityMeasure μ]

theorem directional_bound (T : Assay μ F) {H : Set Ω} (h : MeasurableSet[F 0] H)
    {n Δ : ℝ} (hn : 0 < n) (hd : 0 ≤ Δ) :
    μ.real (directionalMiss T H n Δ) ≤ exp (-(n*Δ^2/2)) := by
  rw [exp_neg,←one_div]
  refine (measureReal_mono ?_).trans (trial_crossing (oriented T.lift H h) Δ (exp_pos _))
  rintro ω ⟨k,hk,hv⟩
  refine ⟨k,exp_le_exp.mpr ?_⟩
  rw [oriented_score T h _ _ (by rwa [hk]),hk]
  change n*Δ^2/2 ≤ _ - count T k ω*Δ^2/2
  rw [hk]
  linarith [mul_le_mul_of_nonneg_left hv (show 0 ≤ 2*n*Δ by positivity)]

theorem midpoint {y p l u Δ : ℝ} (h : Δ ≤ u-l) (H : Set Ω) (ω : Ω)
    (hp : (ω ∈ H → u ≤ p) ∧ (ω ∉ H → p ≤ l))
    (he : ¬((l+u)/2 < y ↔ ω ∈ H)) : Δ/2 ≤ signAt H ω*(y-p) := by
  by_cases hh : ω ∈ H
  · simp [signAt,hh] at he ⊢
    linarith [hp.1 hh]
  simp [signAt,hh] at he ⊢
  linarith [hp.2 hh]

theorem count_bits (n : ℕ) : Nonempty (Fin (n+1) ↪ (Fin (Nat.clog 2 (n+1)) → Bool)) := by
  have hh : Fintype.card (Fin (n+1)) ≤ Fintype.card (Fin (Nat.clog 2 (n+1)) → Bool) := by
    simpa using Nat.le_pow_clog (show 1 < 2 by decide) (n+1)
  exact Function.Embedding.nonempty_of_card_le hh

theorem enough {a W ε η Δ n : ℝ} (hd : 0 < Δ) (he : a*W+η < ε)
    (hn : 2/Δ^2*log (1/(ε-a*W-η)) < n) :
    η+a*W + exp (-(n*Δ^2/2)) < ε := by
  have hp : 0 < ε-a*W-η := by linarith
  rw [one_div,log_inv,div_mul_eq_mul_div,div_lt_iff₀ (by positivity)] at hn
  have hh := (lt_log_iff_exp_lt hp).mp (show -(n*Δ^2/2) < log (ε-a*W-η) by linarith)
  linarith

structure Tracking (μ : Measure Ω) (F : Filtration ℕ m) (a Δ : ℝ) (E : Set Ω) where
  clock : Clock μ a
  W : ℝ
  τ : Ω → ℝ
  T : Assay μ F
  H : Set Ω
  readHigh : Set Ω
  complete : Set Ω
  l : Ω → ℝ
  u : Ω → ℝ
  y : Ω → ℝ
  n : ℕ
  hH : MeasurableSet[F 0] H
  hW : 0 ≤ W
  hτ : clock.epochOK τ
  hn : 0 < n
  sep : ∀ ω ∈ complete, Δ ≤ u ω - l ω
  coupled : ∀ ω ∈ complete, ω ∉ clock.arrival τ W → ω ∉ E →
    (ω ∈ readHigh ↔ ω ∈ H) ∧ ∃ k, count T k ω = n ∧ empirical T k ω = y ω ∧
      (ω ∈ H → u ω ≤ average T k ω) ∧ (ω ∉ H → average T k ω ≤ l ω)

variable {a Δ η : ℝ} {E : Set Ω} (t : Tracking μ F a Δ E)

def Tracking.correct := {ω | (t.l ω+t.u ω)/2 < t.y ω ↔ ω ∈ t.readHigh}

def Tracking.error := t.clock.arrival t.τ t.W ∪ directionalMiss t.T t.H t.n Δ

def Tracking.price := a*t.W+exp (-(t.n*Δ^2/2))

omit [IsProbabilityMeasure μ] in
theorem Tracking.success {ω : Ω} (hc : ω ∈ t.complete) (he : ω ∉ E) (hh : ω ∉ t.error) :
    ω ∈ t.correct := by
  obtain ⟨hr,k,hk,hv,hp⟩ := t.coupled ω hc (fun h => hh (Or.inl h)) he
  change _ ↔ _
  rw [hr,←hv]
  exact by_contra fun h => hh (Or.inr ⟨k,hk,midpoint (t.sep ω hc) _ _ hp h⟩)

theorem Tracking.cost (ha : 0 ≤ a) (hd : 0 ≤ Δ) : μ.real t.error ≤ t.price :=
  (measureReal_union_le ..).trans (add_le_add (t.clock.simple_bound ha t.hW t.hτ)
    (directional_bound t.T t.hH (by exact_mod_cast t.hn) hd))

theorem Tracking.single (ha : 0 ≤ a) (hd : 0 ≤ Δ) (he : μ.real E ≤ η) :
    μ.real (t.complete ∩ t.correctᶜ) ≤ η + t.price ∧
    max 0 (μ.real t.complete - (η+t.price)) ≤ μ.real (t.complete ∩ t.correct) := by
  have hh := (measureReal_union_le ..).trans (add_le_add he (t.cost ha hd))
  constructor
  · refine (measureReal_mono ?_).trans hh
    rintro ω ⟨hc,h⟩
    by_contra hn
    exact h (t.success hc (fun he => hn (Or.inl he)) (fun he => hn (Or.inr he)))
  exact first_passage hh (fun _ hc hn =>
    ⟨hc,t.success hc (fun he => hn (Or.inl he)) (fun he => hn (Or.inr he))⟩)

theorem multiple {K : Type*} [Fintype K] (t : K → Tracking μ F a Δ E)
    (ha : 0 ≤ a) (hd : 0 ≤ Δ) (he : μ.real E ≤ η) :
    max 0 (μ.real (⋂ k, (t k).complete) - (η+∑ k, (t k).price)) ≤
      μ.real (⋂ k, ((t k).complete ∩ (t k).correct)) := by
  have hh := (measureReal_iUnion_fintype_le _).trans
    (Finset.sum_le_sum (fun k _ => (t k).cost ha hd))
  refine first_passage ((measureReal_union_le ..).trans (add_le_add he hh)) ?_
  intro ω hω h
  refine mem_iInter.mpr fun k => ⟨mem_iInter.mp hω k,?_⟩
  exact (t k).success (mem_iInter.mp hω k) (fun he => h (Or.inl he))
    (fun he => h (Or.inr (mem_iUnion.mpr ⟨k,he⟩)))

theorem work_cost {n : ℕ} (p r : Fin n → ℝ) {h cp cr ch : ℝ}
    (hp : ∀ i, cp ≤ p i) (hr : ∀ i, cr ≤ r i) (hh : ch ≤ h) :
    n*(cp+cr)+ch ≤ (∑ i, (p i+r i))+h := by
  apply add_le_add _ hh
  simpa [mul_add] using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => add_le_add (hp i) (hr i))

end RenewableSelfRevision.Predictor



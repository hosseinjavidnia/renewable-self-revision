import RenewableSelfRevision.HistoricalBelief.Clock

noncomputable section
namespace RenewableSelfRevision.HistoricalBelief
open HistoricalInformation MeasureTheory Set Real Filter Topology
open scoped Classical

variable {X Ω O V : Type*}

theorem stopping (F : ℕ → MeasurableSpace Ω) (h : Monotone F) (R : ℕ → Set Ω)
    (ha : ∀ i, MeasurableSet[F i] (R i)) (n : ℕ) :
    MeasurableSet[F n] {x | ∃ i ≤ n,x ∈ R i} := by
  letI := F n
  have he : {x | ∃ i ≤ n,x ∈ R i} = ⋃ i ∈ Set.Iic n,R i := by ext; simp
  rw [he]
  exact MeasurableSet.biUnion (Set.to_countable _) (fun i hi => h hi _ (ha i))

theorem backdating : ¬MeasurableSet[⊥] {b : Bool | b=true} := by
  rw [MeasurableSpace.measurableSet_bot_iff]
  rintro (he|he)
  · have hh : true ∈ {b : Bool | b=true} := rfl
    simp [he] at hh
  have hh : false ∈ {b : Bool | b=true} := he.symm ▸ Set.mem_univ _
  exact Bool.false_ne_true hh

namespace Clock
variable [MeasurableSpace Ω] [MeasurableSpace O] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {P Q : Measure O}
    {B u r : ℝ} {F G : Ω → O} {f g : Ω → V}

theorem records (hF : Measurable F) (hG : Measurable G)
    (hf : Integrable f μ) (hg : Integrable g μ)
    (hf' : ∀ x, ‖f x‖ ≤ B) (hg' : ∀ x, ‖g x‖ ≤ B)
    {A : Set Ω} (ha : MeasurableSet A) (hb : 0 ≤ B)
    (hq : exp (-u) ≤ μ.real A)
    (h : ∀ x ∈ A,F x=G x ∧ f x=g x) :
    tv (μ.map F) (μ.map G) ≤ 1-exp (-u) ∧
    tv (μ.map F) (μ.map G)+ ‖(∫ x,f x ∂μ) - (∫ x,g x ∂μ)‖ ≤ (1+2*B)*u := by
  have hs : μ.real Aᶜ ≤ 1-exp (-u) := by
    rw [measureReal_compl ha,measureReal_univ_eq_one]
    exact sub_le_sub_left hq _
  have hx := (sync (μ:=μ) (A:=Aᶜ) hF hG
    (fun x hh => (h x (not_not.mp hh)).1)).trans hs
  have hu : 1-exp (-u) ≤ u := by linarith [add_one_le_exp (-u)]
  have he (x) : ‖f x-g x‖ ≤ 2*B := (norm_sub_le _ _).trans (by linarith [hf' x,hg' x])
  have hy := (ledger hf hg ha.compl (fun x hh => (h x (not_not.mp hh)).2) he).trans
    (mul_le_mul_of_nonneg_left (hs.trans hu) (by positivity))
  exact ⟨hx,by linarith⟩

theorem test [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (decision : Boundary.Distance.Choice O) (h : tv P Q ≤ 1-exp (-u)) :
    exp (-u)/2 ≤ ((1-∫ x, decision.f x ∂P) + ∫ x, decision.f x ∂Q)/2 := by
  have hd : Boundary.Distance.tv P Q ≤ tv P Q := le_tv (Boundary.Distance.test P Q)
  have he := (Boundary.Distance.upper P Q decision).trans (hd.trans h)
  unfold Boundary.Distance.advantage at he
  linarith

variable {I : ℕ → Type*} [∀ n,Nonempty (I n)] (D : ∀ n,I n → Contrast X)

theorem distance {x y : X}
    (h : ∀ n j,(D n j).d x y ≤ (1+2*B)*(r*((n:ℝ)+1))) :
    (signature D).d x y ≤ 2*(1+2*B)*r := by
  rw [mul_assoc]
  apply linear
  intro n j
  exact (h n j).trans_eq (by ring)

theorem jumps (x : ℕ → X) (y : X) (χ : X → ℝ) (r : ℕ → ℝ)
    (hr : Tendsto r atTop (𝓝 0))
    (h : ∀ k n j,(D n j).d (x k) y ≤ (1+2*B)*(r k*((n:ℝ)+1)))
    (hs : ∀ k,χ (x k)=1) (hz : χ y=0)
    (hc : ∀ ε > 0,∃ δ > 0,∀ z,(signature D).d z y < δ → |χ z-χ y| < ε) : False := by
  obtain ⟨δ,hd,hu⟩ := hc 1 zero_lt_one
  have ht := hr.const_mul (2*(1+2*B))
  rw [mul_zero] at ht
  obtain ⟨k,hk⟩ := (ht.eventually (gt_mem_nhds hd)).exists
  have hi := hu (x k) ((distance D (h k)).trans_lt hk)
  simp [hs,hz] at hi

end Clock
end RenewableSelfRevision.HistoricalBelief

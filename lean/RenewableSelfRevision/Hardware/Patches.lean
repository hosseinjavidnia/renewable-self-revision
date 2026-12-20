import RenewableSelfRevision.Hardware.Stock
import RenewableSelfRevision.Hardware.Mixture
import RenewableSelfRevision.Hardware.Threshold

open Set Real MeasureTheory RenewableSelfRevision.Formation Finset
open scoped Classical
noncomputable section
namespace RenewableSelfRevision.Hardware.Bearing

/-- Either adsorption or the hard one-admission law. -/
theorem site {a l x X p : ℝ} (hl : 0 < l) (ha : a ∈ Icc l 1)
    (hx : x ∈ Ioc (0:ℝ) X) (h : p = occupied a x ∨ p = a*(1-exp (-x))) :
    l*exp (-X)*x ≤ p ∧ p ≤ x ∧ exp (-X) ≤ 1 - p := by
  rcases h with rfl|rfl
  · simpa using adhesion hl ha (show x ∈ Icc (0:ℝ) X from ⟨hx.1.le,hx.2⟩)
  obtain ⟨he,hf,hg⟩ := rough_bounds hl ha le_rfl hx (m:=1) le_rfl
  simpa [oneOnly] using And.intro (he.trans hf) hg

variable {V Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (C : Collar V) (M : Marks V μ) {x z a : ℝ} {d m n : ℕ}

def retained (ω : Ω) := C.sites.filter fun j => ω ∈ M.hit j

/-- Necessary projection on an actual patch, with no shape restriction
apart from the finite size and lower distance. -/
theorem required (e : Need) (h : C.gap d) (hm : C.sites.card ≤ m)
    (A : Set Ω)
    (hw : ∀ ω ∈ A, C.port ∈ retained C M ω ∧
      ∃ b w, physical C (retained C M ω) b w ∧ tests w e)
    (hx : 0 ≤ x) (hh : ∀ j ∈ C.sites, μ.real (M.hit j) ≤ x) :
    μ.real A ≤ (m.choose (grains d e):ℝ)*x^(grains d e) := by
  apply le_trans _ (M.upper_cells hm _ hx hh)
  refine measureReal_mono ?_
  intro ω hω
  obtain ⟨ho,b,w,hp,ht⟩ := hw ω hω
  obtain ⟨s,hs,hj⟩ := Finset.exists_subset_card_eq
    (C.count h e (necessary C _ hp ho e ht))
  refine mem_iUnion.mpr ⟨s,mem_iUnion.mpr ⟨Finset.mem_powersetCard.mpr
    ⟨fun _ hv => (mem_filter.mp (hs hv)).1,hj⟩,?_⟩⟩
  exact mem_iInter.mpr fun _ => mem_iInter.mpr fun hv => (mem_filter.mp (hs hv)).2

/-- Sufficient history charged on the chosen geometry. All rates are
uniform lower bounds on the indicated local conditional factors. -/
theorem patch (e : Need) (c : Rates) (n : ℕ) (h : C.gap d) (hm : C.sites.card ≤ m)
    (p : C.graph.Walk C.outer C.port) (hp : p.length = d)
    (A : Set Ω) (hx : 0 < x) (ha : 0 < a) (hz : z ∈ Ioc (0:ℝ) 1)
    (hr : ∀ j ∈ C.sites, a*x ≤ μ.real (M.hit j) ∧ z ≤ 1-μ.real (M.hit j))
    (hw : isolated p → C.port ∈ C.sitesFor p e →
      physical C (C.sitesFor p e) (route n e).1 (route n e).2 → tests (route n e).2 e →
      ∃ W ⊆ A, Charged μ (M.pattern C.sites (C.sitesFor p e)) (c.steps d n e) W) :
    let b := c.price d n e * (a^(grains d e)*z^m)
    0 < b ∧ b*x^(grains d e) ≤ μ.real A := by
  intro b
  obtain ⟨hi,hs,hc,_⟩ := C.enough h p hp e
  obtain ⟨ho,hp',ht⟩ := prepared C e n p
  obtain ⟨W,hW,hw'⟩ := hw hi ho hp' ht
  have hh := c.positive d n e
  have he := hz.1
  refine ⟨by unfold b; positivity,?_⟩
  rw [show b = c.price d n e*(a^(grains d e)*z^m) by rfl,mul_assoc]
  exact (mul_le_mul_of_nonneg_left (M.lower_pattern ha.le ⟨hz.1.le,hz.2⟩
    hx.le hm hs hc hr) hh.le).trans (debit hw' hW)

theorem geometry_average {I : Type*} [Fintype I] (w p : I → ℝ) (s : Finset I)
    {g L U : ℝ} (hw : ∀ i, 0 ≤ w i) (hs : g ≤ ∑ i ∈ s, w i)
    (ht : ∑ i, w i = 1) (hl : 0 ≤ L) (hp : ∀ i, p i ∈ Icc (0:ℝ) U)
    (h : ∀ i ∈ s, L ≤ p i) :
    g*L ≤ ∑ i, w i*p i ∧ ∑ i, w i*p i ≤ U := by
  refine ⟨(mul_le_mul_of_nonneg_right hs hl).trans ?_,?_⟩
  · rw [sum_mul]
    exact (sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (h i hi) (hw i))).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => mul_nonneg (hw i) (hp i).1)
  exact (sum_le_sum (s:=Finset.univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (hp i).2 (hw i))).trans_eq (by rw [←sum_mul,ht,one_mul])

theorem appearance (N : Marks (Fin n) μ) {j : ℕ} {L U : ℝ}
    (h : ∀ i, μ.real (N.hit i) ∈ Icc (L*x^j) (U*x^j)) :
    μ.real (⋃ i, N.hit i) ∈ Icc (1-exp (-(L*((n:ℝ)*x^j)))) (min 1 (U*((n:ℝ)*x^j))) := by
  refine ⟨?_,le_min measureReal_le_one ((measureReal_iUnion_fintype_le _).trans ?_)⟩
  · have hh := N.any Finset.univ (fun i => {i}) N.hit
      (fun i => N.basic (Set.mem_singleton i)) (by intro i _ k _ hi;simp [hi])
    simp only [Finset.mem_univ,Set.iUnion_true] at hh
    rw [hh]
    have he := conditional_product (fun i => μ.real (N.hit i)) (fun _ => L*x^j)
      (fun _ => measureReal_le_one) (fun i => (h i).1)
    simpa [mul_left_comm] using he
  refine (sum_le_sum (s:=Finset.univ) fun i _ => (h i).2).trans_eq ?_
  simp [mul_left_comm]

end RenewableSelfRevision.Hardware.Bearing

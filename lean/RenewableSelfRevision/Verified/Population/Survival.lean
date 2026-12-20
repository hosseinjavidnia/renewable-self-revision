import RenewableSelfRevision.Verified.Population.Tape

/-! A conservative two-step route on the same independent tree. A failed
mark on a successful second jump does not kill the continuing individual. -/
noncomputable section
namespace Population
open ProbabilityTheory MeasureTheory Filter Set Topology Real

def pass (a : ℝ) := {w : Tree | (root w).2 ≤ a}
theorem pass_meas (a : ℝ) : MeasurableSet (pass a) :=
  measurableSet_le root_meas.snd measurable_const

theorem pass_prob {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) : law.real (pass a) = a := by
  have hp : MeasurePreserving (fun w : Tree => (root w).2) law coin :=
    (show MeasurePreserving Prod.snd draw coin from measurePreserving_snd).comp
      (show MeasurePreserving root law draw from at_node [])
  exact (hp.measureReal_preimage (s:=Iic a) measurableSet_Iic.nullMeasurableSet).trans (coin_le ha)

def one (a : ℝ) (A : Set Tree) := pass a ∩ sub false ⁻¹' A
def two (a : ℝ) (A : Set Tree) := pass a ∩ (sub false ⁻¹' Aᶜ ∩ sub true ⁻¹' A)

variable {a b q : ℝ} {A : Set Tree}

theorem one_meas (a : ℝ) (hA : MeasurableSet A) : MeasurableSet (one a A) :=
  (pass_meas a).inter (sub_meas false hA)

theorem two_meas (a : ℝ) (hA : MeasurableSet A) : MeasurableSet (two a A) :=
  (pass_meas a).inter ((sub_meas false hA.compl).inter (sub_meas true hA))

theorem first_split (ha : a ∈ Icc (0:ℝ) 1) {B : Set (Tree × Tree)} (hB : MeasurableSet B) :
    law.real (pass a ∩ kids ⁻¹' B) = a * law.real (kids ⁻¹' B) := by
  have hp := parent.measure_inter_preimage_eq_mul (Prod.snd ⁻¹' Iic a) B
    (measurable_snd measurableSet_Iic) hB
  change law (pass a ∩ kids ⁻¹' B) = law (pass a) * law (kids ⁻¹' B) at hp
  conv_rhs => lhs; rw [←pass_prob ha]
  simp only [measureReal_def,hp,ENNReal.toReal_mul]

theorem one_prob (ha : a ∈ Icc (0:ℝ) 1) (hA : MeasurableSet A) :
    law.real (one a A) = a * law.real A := by
  have h := first_split ha (measurable_fst hA : MeasurableSet ((Prod.fst : Tree × Tree → Tree) ⁻¹' A))
  change law.real (one a A) = a * law.real (sub false ⁻¹' A) at h
  rw [(child false).measureReal_preimage hA.nullMeasurableSet] at h
  exact h

theorem two_prob (ha : a ∈ Icc (0:ℝ) 1) (hA : MeasurableSet A) :
    law.real (two a A) = a * ((1-law.real A)*law.real A) := by
  have h := first_split ha (hA.compl.prod hA)
  change law.real (two a A) = a * law.real (sub false ⁻¹' Aᶜ ∩ sub true ⁻¹' A) at h
  have h' := branches.measure_inter_preimage_eq_mul Aᶜ A hA.compl hA
  have h'' : law.real (sub false ⁻¹' Aᶜ ∩ sub true ⁻¹' A) =
      law.real (sub false ⁻¹' Aᶜ) * law.real (sub true ⁻¹' A) := by
    simp only [measureReal_def,h',ENNReal.toReal_mul]
  rw [h,h'',(child false).measureReal_preimage hA.compl.nullMeasurableSet,
    (child true).measureReal_preimage hA.nullMeasurableSet,measureReal_compl hA,show law.real univ = 1 by simp]

def grow (a b q : ℝ) (A : Set Tree) := one a (one b A ∪ two (b*q) A)

theorem grow_mono (hq : b*q ≤ b) {B : Set Tree} (h : A ⊆ B) :
    grow a b q A ⊆ grow a b q B := by
  rintro w ⟨hw,h'⟩
  refine ⟨hw,?_⟩
  rcases h' with ⟨ht,hl⟩ | ⟨ht,_,hr⟩
  · exact Or.inl ⟨ht,h hl⟩
  by_cases hx : sub false (sub false w) ∈ B
  · exact Or.inl ⟨le_trans ht hq,hx⟩
  · exact Or.inr ⟨ht,hx,h hr⟩

def survive (a b q : ℝ) : ℕ → Set Tree
  | 0 => univ
  | n+1 => grow a b q (survive a b q n)

theorem surv_meas (a b q : ℝ) (n : ℕ) : MeasurableSet (survive a b q n) := by
  induction n with
  | zero => exact MeasurableSet.univ
  | succ n ih => exact one_meas _ ((one_meas _ ih).union (two_meas _ ih))

theorem step_prob (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1)
    (hq : q ∈ Icc (0:ℝ) 1) (hA : MeasurableSet A) :
    law.real (grow a b q A) = a*b*(law.real A+q*(1-law.real A)*law.real A) := by
  have h : b*q ∈ Icc (0:ℝ) 1 :=
    ⟨mul_nonneg hb.1 hq.1,(mul_le_of_le_one_right hb.1 hq.2).trans hb.2⟩
  have hd : Disjoint (one b A) (two (b*q) A) :=
    disjoint_left.mpr fun _ hl hr => hr.2.1 hl.2
  rw [grow,one_prob ha ((one_meas _ hA).union (two_meas _ hA)),
    measureReal_union hd (two_meas _ hA),one_prob hb hA,two_prob h hA]
  ring

def persist (a b q : ℝ) := ⋂ n, survive a b q n

/-- p is any subsolution for the two-jump experiment. -/
theorem persistent (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1)
    (hq : q ∈ Icc (0:ℝ) 1) {p : ℝ} (hp : p ≤ 1) (hs : p ≤ a*b*(p+q*(1-p)*p)) :
    p ≤ law.real (persist a b q) := by
  have hm : Antitone (survive a b q) := by
    apply antitone_nat_of_succ_le
    intro n
    induction n with
    | zero => exact subset_univ _
    | succ n ih => exact grow_mono (mul_le_of_le_one_right hb.1 hq.2) ih
  have ht := tendsto_measure_iInter_atTop
    (fun n => (surv_meas a b q n).nullMeasurableSet (μ:=law)) hm ⟨0,measure_ne_top _ _⟩
  apply ge_of_tendsto' (ENNReal.tendsto_toReal (measure_ne_top _ _) |>.comp ht)
  intro n
  change p ≤ law.real (survive a b q n)
  induction n with
  | zero => simpa [survive] using hp
  | succ n ih =>
    rw [survive,step_prob ha hb hq (surv_meas a b q n)]
    apply hs.trans
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg ha.1 hb.1)
    let x := law.real (survive a b q n)
    have hx : x ≤ 1 := by simpa using measureReal_mono (μ:=law) (subset_univ (survive a b q n))
    have hu : 0 ≤ 1 - q*(x+p-1) := by
      have hh := mul_le_mul_of_nonneg_left (show x+p-1 ≤ 1 by linarith) hq.1
      linarith [hq.2]
    change p ≤ x at ih
    change p+q*(1-p)*p ≤ x+q*(1-x)*x
    nlinarith [mul_nonneg (sub_nonneg.mpr ih) hu]

theorem uncharged {u b D : ℝ} (hu : 0 < u) (hb : 0 < b) (hd : 0 < D)
    (hq : q ∈ Ioc (0:ℝ) 1) (hm : D*(b+u+D) < q*u*b) :
    0 < 1-D*(b+u+D)/(q*u*b) ∧
    1-D*(b+u+D)/(q*u*b) ≤ law.real (persist (u/(u+D)) (b/(b+D)) q) := by
  have hq0 := hq.1
  have hu' : u/(u+D) ∈ Icc (0:ℝ) 1 :=
    ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩
  have hb' : b/(b+D) ∈ Icc (0:ℝ) 1 :=
    ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩
  refine ⟨sub_pos.mpr ((div_lt_one (by positivity)).mpr hm),
    persistent hu' hb' ⟨hq0.le,hq.2⟩ (sub_le_self _ (by positivity)) ?_⟩
  apply le_of_eq
  field_simp
  ring

end Population
